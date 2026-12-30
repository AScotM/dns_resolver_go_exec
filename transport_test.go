package main

import (
	"context"
	"encoding/binary"
	"errors"
	"io"
	"net"
	"testing"
	"time"
)

// Use one loopback port for both protocols. UDP returns a matched TC reply;
// TCP returns a complete answer in several writes, including a split prefix.
func TestUDPToTCPFallback(t *testing.T) {
	tcp, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer tcp.Close()
	udp, err := net.ListenPacket("udp4", tcp.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer udp.Close()
	deadline := time.Now().Add(4*time.Second)
	tcp.(*net.TCPListener).SetDeadline(deadline)
	udp.SetDeadline(deadline)
	done := make(chan error, 2)
	go func() {
		buffer := make([]byte, 65535)
		n, addr, err := udp.ReadFrom(buffer)
		if err == nil {
			var reply []byte
			reply, err = responseHeader(buffer[:n], 0x8380, 0, 0, 0)
			if err == nil {
				_, err = udp.WriteTo(reply, addr)
			}
		}
		done <- err
	}()
	go func() {
		conn, err := tcp.Accept()
		if err != nil {
			done <- err
			return
		}
		defer conn.Close()
		conn.SetDeadline(deadline)
		var length [2]byte
		if _, err = io.ReadFull(conn, length[:]); err != nil {
			done <- err
			return
		}
		query := make([]byte, binary.BigEndian.Uint16(length[:]))
		if _, err = io.ReadFull(conn, query); err != nil {
			done <- err
			return
		}
		response, err := responseHeader(query, 0x8180, 1, 0, 0)
		if err != nil {
			done <- err
			return
		}
		response = appendRR(response, []byte{0xc0, 0x0c}, DNSTypeA, 10, []byte{192, 0, 2, 1})
		binary.BigEndian.PutUint16(length[:], uint16(len(response)))
		for _, chunk := range [][]byte{length[:1], length[1:], response[:7], response[7:]} {
			if err = writeAll(conn, chunk); err != nil {
				done <- err
				return
			}
			time.Sleep(time.Millisecond)
		}
		done <- nil
	}()
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
	defer cancel()
	msg, network, err := queryTransport(ctx, tcp.Addr().String(), testQuestion(), false, false, true)
	if err != nil || network != "tcp" || len(msg.Records) != 1 ||
		msg.Records[0].Data != "192.0.2.1" {
		t.Fatalf("TCP fallback failed: %+v, %s, %v", msg, network, err)
	}
	for i := 0; i < 2; i++ {
		select {
		case err := <-done:
			if err != nil {
				t.Fatal(err)
			}
		case <-time.After(5*time.Second):
			t.Fatal("test server did not finish")
		}
	}
}

func TestCanceledExchange(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	_, _, err := queryTransport(ctx, "127.0.0.1:53", testQuestion(), false, false, true)
	if !errors.Is(err, context.Canceled) {
		t.Fatalf("expected canceled exchange, got %v", err)
	}
}
