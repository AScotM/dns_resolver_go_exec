package main

import (
	"encoding/binary"
	"reflect"
	"testing"
)

func testQuestion() Question {
	return Question{Name: "example.org", Type: DNSTypeA, Class: 1}
}

// Construct a synthetic response containing the original question.
func responseHeader(query []byte, flags, answers, authority, additional uint16) ([]byte, error) {
	_, offset, err := decodeName(query, 12, len(query), true)
	if err != nil {
		return nil, err
	}
	if offset+4 > len(query) {
		return nil, errTruncated
	}
	response := append([]byte(nil), query[:offset+4]...)
	binary.BigEndian.PutUint16(response[2:4], flags)
	binary.BigEndian.PutUint16(response[6:8], answers)
	binary.BigEndian.PutUint16(response[8:10], authority)
	binary.BigEndian.PutUint16(response[10:12], additional)
	return response, nil
}

func appendRR(packet, owner []byte, typ DNSRecordType, ttl uint32, data []byte) []byte {
	packet = append(packet, owner...)
	packet = binary.BigEndian.AppendUint16(packet, uint16(typ))
	packet = binary.BigEndian.AppendUint16(packet, 1)
	packet = binary.BigEndian.AppendUint32(packet, ttl)
	packet = binary.BigEndian.AppendUint16(packet, uint16(len(data)))
	return append(packet, data...)
}

func TestEDNSDOFlag(t *testing.T) {
	packet, id, err := buildQuery(testQuestion(), true, true)
	if err != nil {
		t.Fatal(err)
	}
	opt := packet[len(packet)-11:]
	if binary.BigEndian.Uint16(packet[:2]) != id ||
		binary.BigEndian.Uint16(packet[10:12]) != 1 ||
		binary.BigEndian.Uint16(opt[1:3]) != 41 ||
		binary.BigEndian.Uint16(opt[3:5]) != 1232 ||
		binary.BigEndian.Uint32(opt[5:9]) != 0x8000 ||
		binary.BigEndian.Uint16(opt[9:11]) != 0 {
		t.Fatalf("incorrect OPT encoding: %x", opt)
	}
}

func TestNameEncodingAndCompression(t *testing.T) {
	encoded, err := encodeName("Example.ORG.")
	if err != nil {
		t.Fatal(err)
	}
	start := len(encoded)
	packet := append(encoded, 0xc0, 0)
	name, next, err := decodeName(packet, start, len(packet), true)
	if err != nil || name != "example.org" || next != len(packet) {
		t.Fatalf("compressed name: %q, %d, %v", name, next, err)
	}
	for _, data := range [][]byte{{0xc0, 0}, {0x40, 0}, {3, 'a', 0}} {
		if _, _, err := decodeName(data, 0, len(data), true); err == nil {
			t.Errorf("accepted invalid DNS name %x", data)
		}
	}
	if _, _, err := decodeName(packet, start, start+1, true); err == nil {
		t.Fatal("pointer crossed record boundary")
	}
	if _, _, err := decodeName(packet, start, len(packet), false); err == nil {
		t.Fatal("compression policy was not enforced")
	}
}

func TestResponseMatchesQuestion(t *testing.T) {
	q := testQuestion()
	query, id, err := buildQuery(q, false, false)
	if err != nil {
		t.Fatal(err)
	}
	packet, err := responseHeader(query, 0x8180, 1, 0, 0)
	if err != nil {
		t.Fatal(err)
	}
	packet = appendRR(packet, []byte{0xc0, 0x0c}, DNSTypeA, 60, []byte{192, 0, 2, 1})
	msg, err := parseResponse(packet, id, q)
	if err != nil || len(msg.Records) != 1 || msg.Records[0].Data != "192.0.2.1" {
		t.Fatalf("unexpected answer: %+v, %v", msg, err)
	}
	if _, err := parseResponse(packet, id+1, q); err == nil {
		t.Fatal("accepted wrong transaction ID")
	}
	q.Type = DNSTypeAAAA
	if _, err := parseResponse(packet, id, q); err == nil {
		t.Fatal("accepted wrong question type")
	}
}

func TestTruncatedAndNXDOMAIN(t *testing.T) {
	q := testQuestion()
	query, id, err := buildQuery(q, false, false)
	if err != nil {
		t.Fatal(err)
	}
	packet, err := responseHeader(query, 0x8380, 0, 0, 0)
	if err != nil {
		t.Fatal(err)
	}
	if msg, err := parseResponse(packet, id, q); err != errTruncated || !msg.Truncated {
		t.Fatalf("truncation not reported: %+v, %v", msg, err)
	}
	packet, err = responseHeader(query, 0x8183, 0, 0, 0)
	if err != nil {
		t.Fatal(err)
	}
	if msg, err := parseResponse(packet, id, q); err != nil || msg.RCode != 3 {
		t.Fatalf("NXDOMAIN parsing failed: %+v, %v", msg, err)
	}
}

func TestMalformedRecords(t *testing.T) {
	q := testQuestion()
	query, id, err := buildQuery(q, false, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		typ DNSRecordType
		data []byte
	}{
		{DNSTypeA, []byte{1, 2, 3}},
		{DNSTypeTXT, []byte{4, 'x'}},
		{DNSTypeCNAME, []byte{0xc0}},
		{DNSTypeMX, []byte{0, 1, 0xc0}},
		{DNSTypeSOA, []byte{0, 0, 0}},
	} {
		packet, err := responseHeader(query, 0x8180, 2, 0, 0)
		if err != nil {
			t.Fatal(err)
		}
		packet = appendRR(packet, []byte{0xc0, 0x0c}, test.typ, 60, test.data)
		packet = appendRR(packet, []byte{0xc0, 0x0c}, DNSTypeA, 60, []byte{1, 2, 3, 4})
		if _, err := parseResponse(packet, id, q); err == nil {
			t.Errorf("accepted malformed %s RDATA", typeName(test.typ))
		}
	}
}

func TestSVCBParameters(t *testing.T) {
	data := []byte{0, 1, 0} // priority 1, root target
	data = append(data, 0, 1, 0, 3, 2, 'h', '2')
	data = append(data, 0, 3, 0, 2, 1, 187)
	data = append(data, 0, 4, 0, 4, 192, 0, 2, 1)
	record := DNSRecord{Type: DNSTypeHTTPS}
	if err := parseRecordData(&record, data, 0, len(data)); err != nil {
		t.Fatal(err)
	}
	svc, ok := record.Data.(SVCBData)
	if !ok || svc.Priority != 1 || svc.Target != "." ||
		svc.Params["port"] != uint16(443) ||
		!reflect.DeepEqual(svc.Params["alpn"], []string{"h2"}) ||
		!reflect.DeepEqual(svc.Params["ipv4hint"], []string{"192.0.2.1"}) {
		t.Fatalf("unexpected HTTPS data: %+v", record.Data)
	}
	if _, err := parseSVCParams([]byte{0, 3, 0, 2, 1}); err == nil {
		t.Fatal("accepted truncated SVCB parameter")
	}
}

func TestExtendedRCode(t *testing.T) {
	q := testQuestion()
	query, id, err := buildQuery(q, false, false)
	if err != nil {
		t.Fatal(err)
	}
	packet, err := responseHeader(query, 0x8180, 0, 0, 1)
	if err != nil {
		t.Fatal(err)
	}
	opt := []byte{0, 0, 41, 4, 208, 1, 0, 0x80, 0, 0, 0}
	packet = append(packet, opt...)
	msg, err := parseResponse(packet, id, q)
	if err != nil || msg.EDNS == nil || msg.RCode != 16 || !msg.EDNS.DNSSECOK {
		t.Fatalf("unexpected EDNS message: %+v, %v", msg, err)
	}
}

func FuzzParseResponse(f *testing.F) {
	query, _, err := buildQuery(testQuestion(), false, false)
	if err != nil {
		f.Fatal(err)
	}
	binary.BigEndian.PutUint16(query[:2], 0x1234)
	valid, err := responseHeader(query, 0x8180, 1, 0, 0)
	if err != nil {
		f.Fatal(err)
	}
	valid = appendRR(valid, []byte{0xc0, 0x0c}, DNSTypeA, 60, []byte{192, 0, 2, 1})
	f.Add(valid)
	f.Add([]byte{})
	f.Add([]byte{0x12, 0x34, 0x81, 0x80, 0, 1, 0, 0, 0, 0, 0, 0})
	f.Fuzz(func(t *testing.T, data []byte) {
		_, _ = parseResponse(data, 0x1234, testQuestion())
	})
}
