package main

import (
	"encoding/base64"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"net"
	"net/netip"
)

type SOAData struct {
	MName string `json:"mname"`
	RName string `json:"rname"`
	Serial uint32 `json:"serial"`
	Refresh uint32 `json:"refresh"`
	Retry uint32 `json:"retry"`
	Expire uint32 `json:"expire"`
	Minimum uint32 `json:"minimum"`
}

type SRVData struct {
	Priority uint16 `json:"priority"`
	Weight uint16 `json:"weight"`
	Port uint16 `json:"port"`
	Target string `json:"target"`
}

type DSData struct {
	KeyTag uint16 `json:"key_tag"`
	Algorithm uint8 `json:"algorithm"`
	DigestType uint8 `json:"digest_type"`
	Digest string `json:"digest"`
}

type DNSKEYData struct {
	Flags uint16 `json:"flags"`
	Protocol uint8 `json:"protocol"`
	Algorithm uint8 `json:"algorithm"`
	Key string `json:"key"`
}

type RRSIGData struct {
	TypeCovered DNSRecordType `json:"type_covered"`
	Algorithm uint8 `json:"algorithm"`
	Labels uint8 `json:"labels"`
	OriginalTTL uint32 `json:"original_ttl"`
	Expiration uint32 `json:"expiration"`
	Inception uint32 `json:"inception"`
	KeyTag uint16 `json:"key_tag"`
	SignersName string `json:"signers_name"`
	Signature string `json:"signature"`
}

type NSECData struct {
	NextDomain string `json:"next_domain"`
	TypeBitMaps []string `json:"type_bitmaps"`
}

type SVCBData struct {
	Priority uint16 `json:"priority"`
	Target string `json:"target"`
	Params map[string]interface{} `json:"params"`
}

type CAAData struct {
	Flags uint8 `json:"flags"`
	Tag string `json:"tag"`
	Value string `json:"value"`
}

func nameAtEnd(packet []byte, start, end int, compression bool) (string, error) {
	name, next, err := decodeName(packet, start, end, compression)
	if err != nil {
		return "", err
	}
	if next != end {
		return "", errors.New("extra bytes after record name")
	}
	return name, nil
}

func parseRecordData(record *DNSRecord, packet []byte, start, end int) error {
	if start < 0 || start > end || end > len(packet) {
		return errors.New("invalid RDATA boundary")
	}
	data := packet[start:end]
	switch record.Type {
	case DNSTypeA:
		if len(data) != 4 {
			return errors.New("invalid A record length")
		}
		record.Data = net.IP(data).String()
	case DNSTypeAAAA:
		if len(data) != 16 {
			return errors.New("invalid AAAA record length")
		}
		var ip [16]byte
		copy(ip[:], data)
		record.Data = netip.AddrFrom16(ip).String()
	case DNSTypeNS, DNSTypeCNAME, DNSTypePTR, DNSTypeDNAME:
		name, err := nameAtEnd(packet, start, end, record.Type != DNSTypeDNAME)
		if err != nil {
			return err
		}
		record.Data = name
	case DNSTypeMX:
		if len(data) < 3 {
			return errors.New("MX record too short")
		}
		preference := binary.BigEndian.Uint16(data[:2])
		exchange, err := nameAtEnd(packet, start+2, end, true)
		if err != nil {
			return err
		}
		record.Data, record.Preference = exchange, &preference
	case DNSTypeSRV:
		if len(data) < 7 {
			return errors.New("SRV record too short")
		}
		target, err := nameAtEnd(packet, start+6, end, false)
		if err != nil {
			return err
		}
		record.Data = SRVData{binary.BigEndian.Uint16(data[:2]),
			binary.BigEndian.Uint16(data[2:4]), binary.BigEndian.Uint16(data[4:6]), target}
	case DNSTypeTXT:
		parts, err := characterStrings(data)
		if err != nil || len(parts) == 0 {
			return errors.New("invalid TXT character strings")
		}
		record.Data = parts
	case DNSTypeSOA:
		mname, next, err := decodeName(packet, start, end, true)
		if err != nil {
			return err
		}
		rname, next, err := decodeName(packet, next, end, true)
		if err != nil {
			return err
		}
		if end-next != 20 {
			return errors.New("invalid SOA numeric field length")
		}
		n := packet[next:end]
		record.Data = SOAData{mname, rname,
			binary.BigEndian.Uint32(n[:4]), binary.BigEndian.Uint32(n[4:8]),
			binary.BigEndian.Uint32(n[8:12]), binary.BigEndian.Uint32(n[12:16]),
			binary.BigEndian.Uint32(n[16:20])}
	case DNSTypeDS:
		if len(data) < 5 {
			return errors.New("DS record too short")
		}
		record.Data = DSData{binary.BigEndian.Uint16(data[:2]), data[2], data[3], hex.EncodeToString(data[4:])}
	case DNSTypeDNSKEY:
		if len(data) < 5 {
			return errors.New("DNSKEY record too short")
		}
		record.Data = DNSKEYData{binary.BigEndian.Uint16(data[:2]), data[2], data[3], hex.EncodeToString(data[4:])}
	case DNSTypeRRSIG:
		if len(data) < 20 {
			return errors.New("RRSIG record too short")
		}
		signer, next, err := decodeName(packet, start+18, end, false)
		if err != nil {
			return err
		}
		if next >= end {
			return errors.New("RRSIG signature missing")
		}
		record.Data = RRSIGData{
			TypeCovered: DNSRecordType(binary.BigEndian.Uint16(data[:2])),
			Algorithm: data[2], Labels: data[3], OriginalTTL: binary.BigEndian.Uint32(data[4:8]),
			Expiration: binary.BigEndian.Uint32(data[8:12]), Inception: binary.BigEndian.Uint32(data[12:16]),
			KeyTag: binary.BigEndian.Uint16(data[16:18]), SignersName: signer,
			Signature: hex.EncodeToString(packet[next:end]),
		}
	case DNSTypeNSEC:
		domain, next, err := decodeName(packet, start, end, false)
		if err != nil {
			return err
		}
		types, err := parseTypeBitmaps(packet[next:end])
		if err != nil {
			return err
		}
		record.Data = NSECData{domain, types}
	case DNSTypeSVCB, DNSTypeHTTPS:
		if len(data) < 3 {
			return errors.New("SVCB/HTTPS record too short")
		}
		target, next, err := decodeName(packet, start+2, end, false)
		if err != nil {
			return err
		}
		params, err := parseSVCParams(packet[next:end])
		if err != nil {
			return err
		}
		record.Data = SVCBData{binary.BigEndian.Uint16(data[:2]), target, params}
	case DNSTypeCAA:
		if len(data) < 3 || data[1] == 0 || int(data[1])+2 > len(data) {
			return errors.New("invalid CAA record")
		}
		offset := 2+int(data[1])
		record.Data = CAAData{data[0], string(data[2:offset]), string(data[offset:])}
	default:
		record.Data = hex.EncodeToString(data)
	}
	return nil
}

func characterStrings(data []byte) ([]string, error) {
	result := make([]string, 0)
	for len(data) > 0 {
		n := int(data[0])
		if n > len(data)-1 {
			return nil, errors.New("character string truncated")
		}
		result = append(result, string(data[1:1+n]))
		data = data[1+n:]
	}
	return result, nil
}

func parseTypeBitmaps(data []byte) ([]string, error) {
	types := make([]string, 0)
	lastWindow := -1
	if len(data) == 0 {
		return nil, errors.New("missing NSEC type bitmap")
	}
	for len(data) != 0 {
		if len(data) < 2 {
			return nil, errors.New("NSEC bitmap header truncated")
		}
		window, length := int(data[0]), int(data[1])
		if window <= lastWindow || length < 1 || length > 32 || length > len(data)-2 {
			return nil, errors.New("invalid NSEC bitmap window")
		}
		bitmap := data[2:2+length]
		for i, value := range bitmap {
			for bit := 0; bit < 8; bit++ {
				if value&(1<<uint(7-bit)) != 0 {
					types = append(types, typeName(DNSRecordType(window*256+i*8+bit)))
				}
			}
		}
		lastWindow = window
		data = data[2+length:]
	}
	return types, nil
}

var svcParamNames = map[uint16]string{
	0: "mandatory", 1: "alpn", 2: "no-default-alpn", 3: "port",
	4: "ipv4hint", 5: "ech", 6: "ipv6hint", 7: "dohpath",
}

func svcParamName(key uint16) string {
	if name, ok := svcParamNames[key]; ok {
		return name
	}
	return fmt.Sprintf("key%d", key)
}

func parseSVCParams(data []byte) (map[string]interface{}, error) {
	params := make(map[string]interface{})
	lastKey := -1
	for len(data) != 0 {
		if len(data) < 4 {
			return nil, errors.New("truncated SVCB parameter header")
		}
		key := binary.BigEndian.Uint16(data[:2])
		length := int(binary.BigEndian.Uint16(data[2:4]))
		if int(key) <= lastKey || length > len(data)-4 {
			return nil, errors.New("unordered, duplicate or truncated SVCB parameter")
		}
		value := data[4:4+length]
		var decoded interface{}
		switch key {
		case 0:
			if length == 0 || length%2 != 0 {
				return nil, errors.New("invalid mandatory SVCB key list")
			}
			keys := make([]string, 0, length/2)
			previous := uint16(0)
			for i := 0; i < length; i += 2 {
				required := binary.BigEndian.Uint16(value[i:i+2])
				if required <= previous {
					return nil, errors.New("invalid mandatory SVCB key order")
				}
				keys = append(keys, svcParamName(required))
				previous = required
			}
			decoded = keys
		case 1:
			alpns, err := characterStrings(value)
			if err != nil || len(alpns) == 0 {
				return nil, errors.New("invalid SVCB ALPN list")
			}
			for _, alpn := range alpns {
				if alpn == "" {
					return nil, errors.New("empty SVCB ALPN identifier")
				}
			}
			decoded = alpns
		case 2:
			if length != 0 {
				return nil, errors.New("no-default-alpn must be empty")
			}
			decoded = true
		case 3:
			if length != 2 {
				return nil, errors.New("invalid SVCB port length")
			}
			decoded = binary.BigEndian.Uint16(value)
		case 4, 6:
			size := 4
			if key == 6 {
				size = 16
			}
			if length == 0 || length%size != 0 {
				return nil, errors.New("invalid SVCB address hint length")
			}
			addresses := make([]string, 0, length/size)
			for i := 0; i < length; i += size {
				addresses = append(addresses, net.IP(value[i:i+size]).String())
			}
			decoded = addresses
		case 5:
			decoded = base64.StdEncoding.EncodeToString(value)
		case 7:
			decoded = string(value)
		default:
			decoded = hex.EncodeToString(value)
		}
		params[svcParamName(key)] = decoded
		lastKey = int(key)
		data = data[4+length:]
	}
	if mandatory, ok := params["mandatory"].([]string); ok {
		for _, required := range mandatory {
			if _, present := params[required]; !present {
				return nil, fmt.Errorf("mandatory SVCB parameter %s missing", required)
			}
		}
	}
	return params, nil
}
