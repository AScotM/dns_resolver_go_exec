package main

import (
	"crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	"strconv"
	"strings"
)

type DNSRecordType uint16

const (
	DNSTypeA DNSRecordType = 1
	DNSTypeNS DNSRecordType = 2
	DNSTypeCNAME DNSRecordType = 5
	DNSTypeSOA DNSRecordType = 6
	DNSTypePTR DNSRecordType = 12
	DNSTypeMX DNSRecordType = 15
	DNSTypeTXT DNSRecordType = 16
	DNSTypeAAAA DNSRecordType = 28
	DNSTypeSRV DNSRecordType = 33
	DNSTypeDNAME DNSRecordType = 39
	DNSTypeOPT DNSRecordType = 41
	DNSTypeDS DNSRecordType = 43
	DNSTypeRRSIG DNSRecordType = 46
	DNSTypeNSEC DNSRecordType = 47
	DNSTypeDNSKEY DNSRecordType = 48
	DNSTypeSVCB DNSRecordType = 64
	DNSTypeHTTPS DNSRecordType = 65
	DNSTypeCAA DNSRecordType = 257
	DNSTypeANY DNSRecordType = 255
)

var typeNames = map[DNSRecordType]string{
	DNSTypeA: "A", DNSTypeNS: "NS", DNSTypeCNAME: "CNAME",
	DNSTypeSOA: "SOA", DNSTypePTR: "PTR", DNSTypeMX: "MX",
	DNSTypeTXT: "TXT", DNSTypeAAAA: "AAAA", DNSTypeSRV: "SRV",
	DNSTypeDNAME: "DNAME", DNSTypeOPT: "OPT", DNSTypeDS: "DS",
	DNSTypeRRSIG: "RRSIG", DNSTypeNSEC: "NSEC", DNSTypeDNSKEY: "DNSKEY",
	DNSTypeSVCB: "SVCB", DNSTypeHTTPS: "HTTPS", DNSTypeCAA: "CAA", DNSTypeANY: "ANY",
}

func typeName(typ DNSRecordType) string {
	if name, ok := typeNames[typ]; ok {
		return name
	}
	return fmt.Sprintf("TYPE%d", typ)
}

func parseType(text string) (DNSRecordType, error) {
	text = strings.ToUpper(strings.TrimSpace(text))
	for typ, name := range typeNames {
		if name == text && typ != DNSTypeOPT {
			return typ, nil
		}
	}
	if strings.HasPrefix(text, "TYPE") {
		value, err := strconv.ParseUint(strings.TrimPrefix(text, "TYPE"), 10, 16)
		// OPT is a pseudo-record; transfers require a different transport model.
		if err == nil && value != 0 && value != 41 && value != 251 && value != 252 {
			return DNSRecordType(value), nil
		}
	}
	return 0, fmt.Errorf("unsupported DNS type %q", text)
}

func rcodeName(code uint16) string {
	names := map[uint16]string{
		0: "NOERROR", 1: "FORMERR", 2: "SERVFAIL", 3: "NXDOMAIN", 4: "NOTIMP",
		5: "REFUSED", 6: "YXDOMAIN", 7: "YXRRSET", 8: "NXRRSET", 9: "NOTAUTH",
		10: "NOTZONE", 16: "BADVERS", 23: "BADCOOKIE",
	}
	if name, ok := names[code]; ok {
		return name
	}
	return fmt.Sprintf("RCODE%d", code)
}

type DNSRecord struct {
	Name string `json:"name"`
	Type DNSRecordType `json:"type"`
	TypeName string `json:"type_name"`
	TTL uint32 `json:"ttl"`
	Data interface{} `json:"data"`
	Section string `json:"section"`
	Preference *uint16 `json:"preference,omitempty"`
	Authoritative bool `json:"authoritative,omitempty"`
}

type Question struct {
	Name string
	Type DNSRecordType
	Class uint16
}

type EDNSInfo struct {
	UDPSize uint16 `json:"udp_size"`
	Version uint8 `json:"version"`
	DNSSECOK bool `json:"dnssec_ok"`
}

type Message struct {
	RCode uint16 `json:"rcode"`
	Authoritative bool `json:"authoritative"`
	RecursionAvailable bool `json:"recursion_available"`
	AuthenticatedData bool `json:"authenticated_data"`
	Truncated bool `json:"truncated"`
	EDNS *EDNSInfo `json:"edns,omitempty"`
	Records []DNSRecord `json:"records"`
}

var errTruncated = errors.New("DNS response truncated")

// normalizeName accepts ASCII DNS names (including underscores for service
// labels), absolute names, and the root. Internationalized names must be
// supplied in their ASCII/Punycode representation.
func normalizeName(name string) (string, error) {
	if name == "." {
		return name, nil
	}
	name = strings.TrimSuffix(name, ".")
	if name == "" || len(name) > 253 {
		return "", errors.New("invalid domain length")
	}
	for _, label := range strings.Split(name, ".") {
		if len(label) == 0 || len(label) > 63 {
			return "", fmt.Errorf("invalid DNS label length in %q", name)
		}
		for i := 0; i < len(label); i++ {
			c := label[i]
			if !((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
				(c >= '0' && c <= '9') || c == '-' || c == '_') {
				return "", fmt.Errorf("invalid DNS label %q; use ASCII/Punycode", label)
			}
		}
	}
	return strings.ToLower(name), nil
}

func encodeName(name string) ([]byte, error) {
	name, err := normalizeName(name)
	if err != nil {
		return nil, err
	}
	if name == "." {
		return []byte{0}, nil
	}
	result := make([]byte, 0, len(name)+2)
	for _, label := range strings.Split(name, ".") {
		result = append(result, byte(len(label)))
		result = append(result, label...)
	}
	return append(result, 0), nil
}

func buildQuery(q Question, dnssec bool, edns bool) ([]byte, uint16, error) {
	qname, err := encodeName(q.Name)
	if err != nil {
		return nil, 0, err
	}
	var randomID [2]byte
	if _, err := rand.Read(randomID[:]); err != nil {
		return nil, 0, fmt.Errorf("generate transaction ID: %w", err)
	}
	id := binary.BigEndian.Uint16(randomID[:])
	packet := make([]byte, 12)
	binary.BigEndian.PutUint16(packet[0:2], id)
	binary.BigEndian.PutUint16(packet[2:4], 0x0100) // RD
	binary.BigEndian.PutUint16(packet[4:6], 1)
	if edns {
		binary.BigEndian.PutUint16(packet[10:12], 1)
	}
	packet = append(packet, qname...)
	packet = binary.BigEndian.AppendUint16(packet, uint16(q.Type))
	packet = binary.BigEndian.AppendUint16(packet, q.Class)
	if edns {
		// OPT: root owner, type, UDP payload size, extended RCODE/version/
		// flags, and zero-length option data. DO is bit 15 of the TTL flags.
		opt := make([]byte, 11)
		binary.BigEndian.PutUint16(opt[1:3], uint16(DNSTypeOPT))
		binary.BigEndian.PutUint16(opt[3:5], 1232)
		if dnssec {
			binary.BigEndian.PutUint16(opt[7:9], 0x8000)
		}
		packet = append(packet, opt...)
	}
	return packet, id, nil
}

// decodeName bounds the on-wire bytes by limit, even inside RDATA. Compression
// pointers may reference earlier bytes in the larger DNS message.
func decodeName(packet []byte, start, limit int, allowCompression bool) (string, int, error) {
	if start < 0 || limit > len(packet) || start >= limit {
		return "", start, errors.New("name outside packet or record boundary")
	}
	var labels []string
	seen := make(map[int]bool)
	offset, next := start, -1
	expanded := 1 // root label
	pointerHops := 0
	for {
		bound := limit
		if next >= 0 {
			bound = len(packet)
		}
		if offset < 0 || offset >= bound || seen[offset] {
			return "", start, errors.New("invalid or looping DNS name")
		}
		seen[offset] = true
		n := int(packet[offset])
		switch {
		case n == 0:
			if next < 0 {
				next = offset + 1
			}
			if len(labels) == 0 {
				return ".", next, nil
			}
			return strings.Join(labels, "."), next, nil
		case n&0xc0 == 0xc0:
			pointerHops++
			if pointerHops > 128 {
				return "", start, errors.New("too many DNS compression pointers")
			}
			if !allowCompression || offset+2 > bound {
				return "", start, errors.New("invalid compression pointer")
			}
			target := int(binary.BigEndian.Uint16(packet[offset:offset+2]) & 0x3fff)
			if target >= offset || target >= len(packet) {
				return "", start, errors.New("compression pointer does not reference earlier data")
			}
			if next < 0 {
				next = offset + 2
			}
			offset = target
		case n&0xc0 != 0:
			return "", start, errors.New("unsupported DNS label encoding")
		default:
			if offset+1+n > bound || expanded+1+n > 255 {
				return "", start, errors.New("DNS label exceeds name boundary")
			}
			expanded += 1+n
			var label strings.Builder
			for _, b := range packet[offset+1:offset+1+n] {
				if b >= 33 && b <= 126 && b != '.' && b != '\\' {
					label.WriteByte(b)
				} else {
					fmt.Fprintf(&label, "\\%03d", b)
				}
			}
			labels = append(labels, label.String())
			offset += 1+n
		}
	}
}

func parseResponse(data []byte, id uint16, q Question) (Message, error) {
	msg := Message{Records: make([]DNSRecord, 0)}
	if len(data) < 12 {
		return msg, errors.New("DNS header truncated")
	}
	if binary.BigEndian.Uint16(data[:2]) != id {
		return msg, errors.New("transaction ID mismatch")
	}
	flags := binary.BigEndian.Uint16(data[2:4])
	if flags&0x8000 == 0 || flags&0x7800 != 0 || flags&0x0040 != 0 {
		return msg, errors.New("not a standard DNS response")
	}
	if binary.BigEndian.Uint16(data[4:6]) != 1 {
		return msg, errors.New("response question count is not one")
	}
	name, offset, err := decodeName(data, 12, len(data), true)
	if err != nil {
		return msg, err
	}
	if offset+4 > len(data) {
		return msg, errors.New("question fields truncated")
	}
	if !strings.EqualFold(name, q.Name) ||
		DNSRecordType(binary.BigEndian.Uint16(data[offset:offset+2])) != q.Type ||
		binary.BigEndian.Uint16(data[offset+2:offset+4]) != q.Class {
		return msg, errors.New("response question does not match query")
	}
	offset += 4
	msg.RCode = flags & 0x000f
	msg.Authoritative = flags&0x0400 != 0
	msg.Truncated = flags&0x0200 != 0
	msg.RecursionAvailable = flags&0x0080 != 0
	msg.AuthenticatedData = flags&0x0020 != 0
	if msg.Truncated {
		return msg, errTruncated
	}
	counts := []struct {
		name string
		count int
	}{
		{"answer", int(binary.BigEndian.Uint16(data[6:8]))},
		{"authority", int(binary.BigEndian.Uint16(data[8:10]))},
		{"additional", int(binary.BigEndian.Uint16(data[10:12]))},
	}
	total := counts[0].count + counts[1].count + counts[2].count
	if total > (len(data)-offset)/11 {
		return msg, errors.New("record counts exceed possible packet size")
	}
	for _, section := range counts {
		for i := 0; i < section.count; i++ {
			owner, next, err := decodeName(data, offset, len(data), true)
			if err != nil {
				return msg, err
			}
			offset = next
			if offset+10 > len(data) {
				return msg, errors.New("resource record header truncated")
			}
			typ := DNSRecordType(binary.BigEndian.Uint16(data[offset:offset+2]))
			class := binary.BigEndian.Uint16(data[offset+2:offset+4])
			ttl := binary.BigEndian.Uint32(data[offset+4:offset+8])
			length := int(binary.BigEndian.Uint16(data[offset+8:offset+10]))
			offset += 10
			end := offset+length
			if end > len(data) {
				return msg, errors.New("resource record data truncated")
			}
			if typ == DNSTypeOPT {
				if section.name != "additional" || msg.EDNS != nil || owner != "." {
					return msg, errors.New("invalid OPT pseudo-record")
				}
				if err := validateEDNSOptions(data[offset:end]); err != nil {
					return msg, err
				}
				msg.RCode |= uint16(ttl>>24) << 4
				msg.EDNS = &EDNSInfo{UDPSize: class, Version: uint8(ttl>>16), DNSSECOK: ttl&0x8000 != 0}
			} else if class == q.Class {
				record := DNSRecord{Name: owner, Type: typ, TypeName: typeName(typ),
					TTL: ttl, Section: section.name, Authoritative: msg.Authoritative && section.name == "answer"}
				if err := parseRecordData(&record, data, offset, end); err != nil {
					return msg, fmt.Errorf("%s %s: %w", owner, record.TypeName, err)
				}
				msg.Records = append(msg.Records, record)
			}
			offset = end
		}
	}
	if offset != len(data) {
		return msg, errors.New("trailing bytes after DNS records")
	}
	return msg, nil
}

func validateEDNSOptions(data []byte) error {
	for len(data) != 0 {
		if len(data) < 4 {
			return errors.New("truncated EDNS option header")
		}
		length := int(binary.BigEndian.Uint16(data[2:4]))
		if length > len(data)-4 {
			return errors.New("truncated EDNS option data")
		}
		data = data[4+length:]
	}
	return nil
}
