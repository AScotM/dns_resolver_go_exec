package main

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"net"
	"net/netip"
	"os"
	"strconv"
	"strings"
)

// Server arguments are numeric IPv4/IPv6 addresses, optionally with a port.
// Unbracketed IPv6 is interpreted as an address with the default DNS port.
func normalizeServer(input string) (string, error) {
	input = strings.TrimSpace(input)
	host, port := input, "53"
	if addr, err := netip.ParseAddr(input); err == nil {
		return net.JoinHostPort(addr.String(), port), nil
	}
	if strings.HasPrefix(input, "[") && strings.HasSuffix(input, "]") {
		host = input[1:len(input)-1]
	} else {
		var err error
		host, port, err = net.SplitHostPort(input)
		if err != nil {
			return "", fmt.Errorf("invalid DNS server %q; use an IP or IP:port", input)
		}
	}
	addr, err := netip.ParseAddr(host)
	if err != nil {
		return "", fmt.Errorf("invalid DNS server IP %q", host)
	}
	portNumber, err := strconv.Atoi(port)
	if err != nil || portNumber < 1 || portNumber > 65535 {
		return "", fmt.Errorf("invalid DNS server port %q", port)
	}
	return net.JoinHostPort(addr.String(), strconv.Itoa(portNumber)), nil
}

func parseResolvConf(data string) []string {
	servers := make([]string, 0)
	seen := make(map[string]bool)
	for _, line := range strings.Split(data, "\n") {
		if i := strings.IndexAny(line, "#;"); i >= 0 {
			line = line[:i]
		}
		fields := strings.Fields(line)
		if len(fields) < 2 || fields[0] != "nameserver" {
			continue
		}
		server, err := normalizeServer(fields[1])
		if err == nil && !seen[server] {
			servers = append(servers, server)
			seen[server] = true
		}
	}
	return servers
}

func systemServers(path string) ([]string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read resolver configuration: %w", err)
	}
	servers := parseResolvConf(string(data))
	if len(servers) == 0 {
		return nil, errors.New("no usable nameserver in /etc/resolv.conf; use --server")
	}
	return servers, nil
}

func writeAll(writer io.Writer, data []byte) error {
	for len(data) != 0 {
		n, err := writer.Write(data)
		if err != nil {
			return err
		}
		if n == 0 {
			return io.ErrShortWrite
		}
		data = data[n:]
	}
	return nil
}

func exchangeWire(ctx context.Context, server, network string, query []byte, id uint16) ([]byte, error) {
	dialer := net.Dialer{}
	conn, err := dialer.DialContext(ctx, network, server)
	if err != nil {
		return nil, err
	}
	defer conn.Close()
	if deadline, ok := ctx.Deadline(); ok {
		if err := conn.SetDeadline(deadline); err != nil {
			return nil, err
		}
	}
	// Closing the socket interrupts in-flight I/O, not just the caller waiting
	// for a background result. The watcher exits when the exchange completes.
	done := make(chan struct{})
	defer close(done)
	go func() {
		select {
		case <-ctx.Done():
			conn.Close()
		case <-done:
		}
	}()

	var response []byte
	if network == "tcp" {
		if len(query) > 65535 {
			return nil, errors.New("DNS query too large for TCP framing")
		}
		frame := make([]byte, 2, 2+len(query))
		binary.BigEndian.PutUint16(frame, uint16(len(query)))
		frame = append(frame, query...)
		if err = writeAll(conn, frame); err == nil {
			var length [2]byte
			if _, err = io.ReadFull(conn, length[:]); err == nil {
				size := int(binary.BigEndian.Uint16(length[:]))
				if size < 12 {
					return nil, errors.New("invalid DNS TCP frame length")
				}
				response = make([]byte, size)
				_, err = io.ReadFull(conn, response)
			}
		}
	} else {
		var n int
		n, err = conn.Write(query)
		if err == nil && n != len(query) {
			err = io.ErrShortWrite
		}
		if err == nil {
			buffer := make([]byte, 65535)
			for {
				n, err = conn.Read(buffer)
				if err != nil {
					break
				}
				// Connected UDP restricts the remote address and port.
				// Discard datagrams with unrelated transaction IDs.
				if n >= 2 && binary.BigEndian.Uint16(buffer[:2]) == id {
					response = buffer[:n]
					break
				}
			}
		}
	}
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	return response, err
}

// queryTransport attempts UDP first unless TCP is explicitly requested.
// A correctly matched TC response is retried using DNS-over-TCP framing.
func queryTransport(ctx context.Context, server string, q Question, forceTCP, dnssec, edns bool) (Message, string, error) {
	query, id, err := buildQuery(q, dnssec, edns)
	if err != nil {
		return Message{}, "", err
	}
	network := "udp"
	if forceTCP {
		network = "tcp"
	}
	data, err := exchangeWire(ctx, server, network, query, id)
	if err != nil {
		return Message{}, network, err
	}
	msg, err := parseResponse(data, id, q)
	if network == "udp" && errors.Is(err, errTruncated) {
		// Generate a fresh transaction ID for the TCP retry.
		query, id, err = buildQuery(q, dnssec, edns)
		if err != nil {
			return Message{}, "tcp", err
		}
		data, err = exchangeWire(ctx, server, "tcp", query, id)
		if err != nil {
			return Message{}, "tcp", err
		}
		msg, err = parseResponse(data, id, q)
		network = "tcp"
	}
	return msg, network, err
}
