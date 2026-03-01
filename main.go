package main

import (
	"context"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"math/rand"
	"net"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"
	"unicode"
)

type DNSRecordType uint16

const (
	DNSTypeA      DNSRecordType = 1
	DNSTypeNS     DNSRecordType = 2
	DNSTypeCNAME  DNSRecordType = 5
	DNSTypeSOA    DNSRecordType = 6
	DNSTypePTR    DNSRecordType = 12
	DNSTypeMX     DNSRecordType = 15
	DNSTypeTXT    DNSRecordType = 16
	DNSTypeAAAA   DNSRecordType = 28
	DNSTypeSRV    DNSRecordType = 33
	DNSTypeDNAME  DNSRecordType = 39
	DNSTypeDS     DNSRecordType = 43
	DNSTypeRRSIG  DNSRecordType = 46
	DNSTypeNSEC   DNSRecordType = 47
	DNSTypeDNSKEY DNSRecordType = 48
	DNSTypeHTTPS  DNSRecordType = 65
	DNSTypeANY    DNSRecordType = 255
)

type DNSRecord struct {
	Name          string        `json:"name"`
	Type          DNSRecordType `json:"type"`
	TypeName      string        `json:"type_name"`
	TTL           uint32        `json:"ttl"`
	Data          interface{}   `json:"data"`
	Section       string        `json:"section"`
	Preference    *uint16       `json:"preference,omitempty"`
	Authoritative bool          `json:"authoritative,omitempty"`
}

type SOAData struct {
	MName   string `json:"mname"`
	RName   string `json:"rname"`
	Serial  uint32 `json:"serial"`
	Refresh uint32 `json:"refresh"`
	Retry   uint32 `json:"retry"`
	Expire  uint32 `json:"expire"`
	Minimum uint32 `json:"minimum"`
}

type SRVData struct {
	Priority uint16 `json:"priority"`
	Weight   uint16 `json:"weight"`
	Port     uint16 `json:"port"`
	Target   string `json:"target"`
}

type DSData struct {
	KeyTag     uint16 `json:"key_tag"`
	Algorithm  uint8  `json:"algorithm"`
	DigestType uint8  `json:"digest_type"`
	Digest     string `json:"digest"`
}

type DNSKEYData struct {
	Flags     uint16 `json:"flags"`
	Protocol  uint8  `json:"protocol"`
	Algorithm uint8  `json:"algorithm"`
	Key       string `json:"key"`
}

type RRSIGData struct {
	TypeCovered DNSRecordType `json:"type_covered"`
	Algorithm   uint8         `json:"algorithm"`
	Labels      uint8         `json:"labels"`
	OriginalTTL uint32        `json:"original_ttl"`
	Expiration  uint32        `json:"expiration"`
	Inception   uint32        `json:"inception"`
	KeyTag      uint16        `json:"key_tag"`
	SignersName string        `json:"signers_name"`
	Signature   string        `json:"signature"`
}

type NSECData struct {
	NextDomain  string   `json:"next_domain"`
	TypeBitMaps []string `json:"type_bitmaps"`
}

type HTTPSData struct {
	Priority uint16                 `json:"priority"`
	Target   string                 `json:"target"`
	Params   map[string]interface{} `json:"params,omitempty"`
}

type DNSError struct {
	Op      string
	Server  string
	Domain  string
	Type    DNSRecordType
	Err     error
	RCode   uint16
}

func (e *DNSError) Error() string {
	if e.RCode != 0 {
		return fmt.Sprintf("%s %s %s on %s: rcode %d - %v", 
			e.Op, e.Domain, dnsTypeToString[e.Type], e.Server, e.RCode, e.Err)
	}
	return fmt.Sprintf("%s %s %s on %s: %v", 
		e.Op, e.Domain, dnsTypeToString[e.Type], e.Server, e.Err)
}

func (e *DNSError) Unwrap() error {
	return e.Err
}

type Result struct {
	Records []DNSRecord
	Err     error
}

type DNSResolver struct {
	DefaultServers []string
	Timeout        time.Duration
	Retries        int
	UseTCP         bool
	ValidateDNSSEC bool
	MaxRedirects   int
	queryStats     map[string]int64
	statsMutex     sync.RWMutex
	cache          map[string]cacheEntry
	cacheMutex     sync.RWMutex
	cacheTTL       time.Duration
	connPools      map[string]*connectionPool
	poolMutex      sync.Mutex
}

type cacheEntry struct {
	records   []DNSRecord
	expiresAt time.Time
}

type connectionPool struct {
	mu      sync.Mutex
	conns   []net.Conn
	maxSize int
}

func newConnectionPool(maxSize int) *connectionPool {
	return &connectionPool{
		conns:   make([]net.Conn, 0, maxSize),
		maxSize: maxSize,
	}
}

func (p *connectionPool) Get(server string) (net.Conn, error) {
	p.mu.Lock()
	defer p.mu.Unlock()
	
	if len(p.conns) > 0 {
		conn := p.conns[len(p.conns)-1]
		p.conns = p.conns[:len(p.conns)-1]
		return conn, nil
	}
	
	return net.DialTimeout("tcp", server, 5*time.Second)
}

func (p *connectionPool) Put(conn net.Conn) {
	p.mu.Lock()
	defer p.mu.Unlock()
	
	if len(p.conns) < p.maxSize {
		p.conns = append(p.conns, conn)
	} else {
		conn.Close()
	}
}

func (p *connectionPool) Close() {
	p.mu.Lock()
	defer p.mu.Unlock()
	
	for _, conn := range p.conns {
		conn.Close()
	}
	p.conns = nil
}

var dnsTypeMap = map[string]DNSRecordType{
	"A":      DNSTypeA,
	"NS":     DNSTypeNS,
	"CNAME":  DNSTypeCNAME,
	"SOA":    DNSTypeSOA,
	"PTR":    DNSTypePTR,
	"MX":     DNSTypeMX,
	"TXT":    DNSTypeTXT,
	"AAAA":   DNSTypeAAAA,
	"SRV":    DNSTypeSRV,
	"DNAME":  DNSTypeDNAME,
	"DS":     DNSTypeDS,
	"RRSIG":  DNSTypeRRSIG,
	"NSEC":   DNSTypeNSEC,
	"DNSKEY": DNSTypeDNSKEY,
	"HTTPS":  DNSTypeHTTPS,
	"ANY":    DNSTypeANY,
}

var dnsTypeToString = map[DNSRecordType]string{
	DNSTypeA:      "A",
	DNSTypeNS:     "NS",
	DNSTypeCNAME:  "CNAME",
	DNSTypeSOA:    "SOA",
	DNSTypePTR:    "PTR",
	DNSTypeMX:     "MX",
	DNSTypeTXT:    "TXT",
	DNSTypeAAAA:   "AAAA",
	DNSTypeSRV:    "SRV",
	DNSTypeDNAME:  "DNAME",
	DNSTypeDS:     "DS",
	DNSTypeRRSIG:  "RRSIG",
	DNSTypeNSEC:   "NSEC",
	DNSTypeDNSKEY: "DNSKEY",
	DNSTypeHTTPS:  "HTTPS",
	DNSTypeANY:    "ANY",
}

func NewDNSResolver() *DNSResolver {
	return &DNSResolver{
		DefaultServers: []string{"8.8.8.8:53", "1.1.1.1:53", "9.9.9.9:53", "208.67.222.222:53"},
		Timeout:        5 * time.Second,
		Retries:        3,
		UseTCP:         false,
		ValidateDNSSEC: false,
		MaxRedirects:   15,
		queryStats:     make(map[string]int64),
		cache:          make(map[string]cacheEntry),
		cacheTTL:       5 * time.Minute,
		connPools:      make(map[string]*connectionPool),
	}
}

func isValidLabel(label string) bool {
	if len(label) == 0 || len(label) > 63 {
		return false
	}

	for i, r := range label {
		if !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '-' && r != '_' {
			return false
		}
		if i == 0 && r == '-' {
			return false
		}
		if i == len(label)-1 && r == '-' {
			return false
		}
	}
	return true
}

func (r *DNSResolver) IsValidDomain(domain string) bool {
	if domain == "" || len(domain) > 253 {
		return false
	}

	labels := strings.Split(domain, ".")
	if len(labels) < 1 {
		return false
	}

	for _, label := range labels {
		if !isValidLabel(label) {
			return false
		}
	}
	return true
}

func (r *DNSResolver) BuildQuery(domain string, queryType DNSRecordType) ([]byte, uint16) {
	if !r.IsValidDomain(domain) {
		panic("Invalid domain name: " + domain)
	}

	tid := uint16(rand.Intn(65536))
	flags := uint16(0x0100)

	header := make([]byte, 12)
	binary.BigEndian.PutUint16(header[0:2], tid)
	binary.BigEndian.PutUint16(header[2:4], flags)
	binary.BigEndian.PutUint16(header[4:6], 1)
	binary.BigEndian.PutUint16(header[6:8], 0)
	binary.BigEndian.PutUint16(header[8:10], 0)
	binary.BigEndian.PutUint16(header[10:12], 1)

	var qname []byte
	for _, label := range strings.Split(domain, ".") {
		qname = append(qname, byte(len(label)))
		qname = append(qname, []byte(label)...)
	}
	qname = append(qname, 0)

	question := make([]byte, 4)
	binary.BigEndian.PutUint16(question[0:2], uint16(queryType))
	binary.BigEndian.PutUint16(question[2:4], 1)

	edns := make([]byte, 11)
	edns[0] = 0
	binary.BigEndian.PutUint16(edns[1:3], 41)
	binary.BigEndian.PutUint16(edns[3:5], 1232)
	var ednsFlags uint16 = 0
	if r.ValidateDNSSEC {
		ednsFlags |= 0x8000
	}
	binary.BigEndian.PutUint16(edns[5:7], ednsFlags)
	binary.BigEndian.PutUint32(edns[7:11], 0)

	query := append(header, qname...)
	query = append(query, question...)
	query = append(query, edns...)

	return query, tid
}

func (r *DNSResolver) ParseName(data []byte, offset int) (string, int, error) {
	if offset >= len(data) {
		return "", offset, fmt.Errorf("offset beyond packet length")
	}

	var labels []string
	jumped := false
	originalOffset := offset
	maxJumps := 20
	jumpCount := 0
	seenPointers := make(map[int]bool)
	maxPointers := 100

	for {
		if len(seenPointers) > maxPointers {
			return "", offset, fmt.Errorf("too many DNS pointers")
		}

		if seenPointers[offset] {
			return "", offset, fmt.Errorf("DNS compression loop detected")
		}
		seenPointers[offset] = true

		if offset >= len(data) {
			return "", offset, fmt.Errorf("DNS packet parsing overflow")
		}

		length := int(data[offset])
		if length == 0 {
			offset++
			break
		}

		if (length & 0xC0) == 0xC0 {
			if offset+1 >= len(data) {
				return "", offset, fmt.Errorf("invalid DNS pointer offset")
			}
			pointer := int(binary.BigEndian.Uint16(data[offset:offset+2])) & 0x3FFF
			if pointer >= len(data) {
				return "", offset, fmt.Errorf("DNS pointer out of bounds")
			}
			if !jumped {
				originalOffset = offset + 2
			}
			offset = pointer
			jumped = true
			jumpCount++
			if jumpCount > maxJumps {
				return "", offset, fmt.Errorf("too many DNS pointer jumps")
			}
			continue
		}

		offset++
		if offset+length > len(data) {
			return "", offset, fmt.Errorf("DNS label length exceeds packet size")
		}
		labels = append(labels, string(data[offset:offset+length]))
		offset += length
	}

	if jumped {
		return strings.Join(labels, "."), originalOffset, nil
	}
	return strings.Join(labels, "."), offset, nil
}

func (r *DNSResolver) ParseRecordData(rtype DNSRecordType, rdata []byte, packet []byte, rdataStart int) (result interface{}, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic in ParseRecordData: %v", r)
		}
	}()

	switch rtype {
	case DNSTypeA:
		if len(rdata) != 4 {
			return hex.EncodeToString(rdata), nil
		}
		return net.IP(rdata).String(), nil

	case DNSTypeAAAA:
		if len(rdata) != 16 {
			return hex.EncodeToString(rdata), nil
		}
		return net.IP(rdata).String(), nil

	case DNSTypeMX:
		if len(rdata) < 3 {
			return nil, fmt.Errorf("MX record too short")
		}
		preference := binary.BigEndian.Uint16(rdata[:2])
		exchange, _, err := r.ParseName(packet, rdataStart+2)
		if err != nil {
			return nil, err
		}
		return map[string]interface{}{
			"exchange":   exchange,
			"preference": preference,
		}, nil

	case DNSTypeSRV:
		if len(rdata) < 7 {
			return nil, fmt.Errorf("SRV record too short")
		}
		priority := binary.BigEndian.Uint16(rdata[:2])
		weight := binary.BigEndian.Uint16(rdata[2:4])
		port := binary.BigEndian.Uint16(rdata[4:6])
		target, _, err := r.ParseName(packet, rdataStart+6)
		if err != nil {
			return nil, err
		}
		return SRVData{
			Priority: priority,
			Weight:   weight,
			Port:     port,
			Target:   target,
		}, nil

	case DNSTypeCNAME, DNSTypeNS, DNSTypePTR, DNSTypeDNAME:
		name, _, err := r.ParseName(packet, rdataStart)
		if err != nil {
			return nil, err
		}
		return name, nil

	case DNSTypeTXT:
		var parts []string
		pos := 0
		for pos < len(rdata) {
			if pos >= len(rdata) {
				break
			}
			txtLen := int(rdata[pos])
			pos++
			if pos+txtLen > len(rdata) {
				break
			}
			parts = append(parts, string(rdata[pos:pos+txtLen]))
			pos += txtLen
		}
		return parts, nil

	case DNSTypeSOA:
		offset := rdataStart
		mname, newOffset, err := r.ParseName(packet, offset)
		if err != nil {
			return nil, err
		}
		offset = newOffset
		rname, newOffset, err := r.ParseName(packet, offset)
		if err != nil {
			return nil, err
		}
		offset = newOffset
		if offset+20 > len(packet) {
			return nil, fmt.Errorf("SOA numeric fields truncated")
		}
		serial := binary.BigEndian.Uint32(packet[offset : offset+4])
		refresh := binary.BigEndian.Uint32(packet[offset+4 : offset+8])
		retry := binary.BigEndian.Uint32(packet[offset+8 : offset+12])
		expire := binary.BigEndian.Uint32(packet[offset+12 : offset+16])
		minimum := binary.BigEndian.Uint32(packet[offset+16 : offset+20])
		return SOAData{
			MName:   mname,
			RName:   rname,
			Serial:  serial,
			Refresh: refresh,
			Retry:   retry,
			Expire:  expire,
			Minimum: minimum,
		}, nil

	case DNSTypeDS:
		if len(rdata) < 4 {
			return nil, fmt.Errorf("DS record too short")
		}
		keyTag := binary.BigEndian.Uint16(rdata[:2])
		algorithm := rdata[2]
		digestType := rdata[3]
		digest := hex.EncodeToString(rdata[4:])
		return DSData{
			KeyTag:     keyTag,
			Algorithm:  algorithm,
			DigestType: digestType,
			Digest:     digest,
		}, nil

	case DNSTypeDNSKEY:
		if len(rdata) < 4 {
			return nil, fmt.Errorf("DNSKEY record too short")
		}
		flags := binary.BigEndian.Uint16(rdata[:2])
		protocol := rdata[2]
		algorithm := rdata[3]
		key := hex.EncodeToString(rdata[4:])
		return DNSKEYData{
			Flags:     flags,
			Protocol:  protocol,
			Algorithm: algorithm,
			Key:       key,
		}, nil

	case DNSTypeRRSIG:
		if len(rdata) < 18 {
			return nil, fmt.Errorf("RRSIG record too short")
		}
		typeCovered := DNSRecordType(binary.BigEndian.Uint16(rdata[:2]))
		algorithm := rdata[2]
		labels := rdata[3]
		originalTTL := binary.BigEndian.Uint32(rdata[4:8])
		expiration := binary.BigEndian.Uint32(rdata[8:12])
		inception := binary.BigEndian.Uint32(rdata[12:16])
		keyTag := binary.BigEndian.Uint16(rdata[16:18])
		signersName, _, err := r.ParseName(packet, rdataStart+18)
		if err != nil {
			return nil, err
		}
		nameLength := 0
		tempOffset := rdataStart + 18
		for {
			if tempOffset >= len(packet) {
				break
			}
			length := int(packet[tempOffset])
			if length == 0 {
				nameLength = tempOffset - (rdataStart + 18) + 1
				break
			}
			if (length & 0xC0) == 0xC0 {
				nameLength = tempOffset - (rdataStart + 18) + 2
				break
			}
			tempOffset += 1 + length
		}
		signature := hex.EncodeToString(rdata[18+nameLength:])
		return RRSIGData{
			TypeCovered: typeCovered,
			Algorithm:   algorithm,
			Labels:      labels,
			OriginalTTL: originalTTL,
			Expiration:  expiration,
			Inception:   inception,
			KeyTag:      keyTag,
			SignersName: signersName,
			Signature:   signature,
		}, nil

	case DNSTypeNSEC:
		if len(rdata) < 2 {
			return nil, fmt.Errorf("NSEC record too short")
		}
		nextDomain, newOffset, err := r.ParseName(packet, rdataStart)
		if err != nil {
			return nil, err
		}
		nextDomainLen := newOffset - rdataStart
		bitmapPos := rdataStart + nextDomainLen
		bitmapLen := len(rdata) - nextDomainLen
		types, err := r.parseNSECTypeBitMaps(packet, bitmapPos, bitmapLen)
		if err != nil {
			return nil, err
		}
		return NSECData{
			NextDomain:  nextDomain,
			TypeBitMaps: types,
		}, nil

	case DNSTypeHTTPS:
		if len(rdata) < 4 {
			return nil, fmt.Errorf("HTTPS record too short")
		}
		priority := binary.BigEndian.Uint16(rdata[:2])
		target, _, err := r.ParseName(packet, rdataStart+2)
		if err != nil {
			return nil, err
		}
		return HTTPSData{
			Priority: priority,
			Target:   target,
			Params:   make(map[string]interface{}),
		}, nil

	default:
		return hex.EncodeToString(rdata), nil
	}
}

func (r *DNSResolver) parseNSECTypeBitMaps(data []byte, offset int, length int) ([]string, error) {
	var types []string
	end := offset + length
	
	for pos := offset; pos < end; {
		if pos+2 > end {
			break
		}
		window := data[pos]
		bitmapLen := data[pos+1]
		pos += 2
		
		if pos+int(bitmapLen) > end {
			break
		}
		
		for i := 0; i < int(bitmapLen); i++ {
			bitmap := data[pos+i]
			for bit := 0; bit < 8; bit++ {
				if bitmap&(1<<uint(7-bit)) != 0 {
					typeNum := int(window)*256 + i*8 + bit
					if typeName := dnsTypeToString[DNSRecordType(typeNum)]; typeName != "" {
						types = append(types, typeName)
					} else {
						types = append(types, fmt.Sprintf("TYPE%d", typeNum))
					}
				}
			}
		}
		pos += int(bitmapLen)
	}
	
	return types, nil
}

func (r *DNSResolver) ParseResponse(data []byte, tid uint16) ([]DNSRecord, error) {
	if len(data) < 12 {
		return nil, fmt.Errorf("DNS response too short")
	}

	respTid := binary.BigEndian.Uint16(data[0:2])
	flags := binary.BigEndian.Uint16(data[2:4])
	qdcount := binary.BigEndian.Uint16(data[4:6])
	ancount := binary.BigEndian.Uint16(data[6:8])
	nscount := binary.BigEndian.Uint16(data[8:10])
	arcount := binary.BigEndian.Uint16(data[10:12])
	aa := (flags >> 10) & 1
	rcode := flags & 0xF

	if respTid != tid {
		return nil, fmt.Errorf("transaction ID mismatch")
	}
	if (flags>>15)&1 != 1 {
		return nil, fmt.Errorf("not a DNS response")
	}

	totalRRs := int(qdcount) + int(ancount) + int(nscount) + int(arcount)
	if totalRRs > 1000 {
		return nil, fmt.Errorf("excessive RR count: %d", totalRRs)
	}

	if rcode != 0 {
		errorCodes := map[uint16]string{
			0: "NOERROR", 1: "FORMERR", 2: "SERVFAIL", 3: "NXDOMAIN",
			4: "NOTIMP", 5: "REFUSED", 6: "YXDOMAIN", 7: "YXRRSET",
			8: "NXRRSET", 9: "NOTAUTH", 10: "NOTZONE",
		}
		return nil, &DNSError{
			Op:     "parse",
			RCode:  rcode,
			Err:    fmt.Errorf("DNS error: %s", errorCodes[rcode]),
		}
	}

	truncated := (flags>>9)&1 == 1
	if truncated && !r.UseTCP {
		fmt.Fprintf(os.Stderr, "Warning: Response truncated, consider using TCP\n")
	}

	var records []DNSRecord
	offset := 12

	for i := 0; i < int(qdcount); i++ {
		var err error
		_, offset, err = r.ParseName(data, offset)
		if err != nil {
			return nil, err
		}
		if offset+4 > len(data) {
			return nil, fmt.Errorf("question section truncated")
		}
		offset += 4
	}

	sections := []struct {
		name  string
		count uint16
	}{
		{"answer", ancount},
		{"authority", nscount},
		{"additional", arcount},
	}

	for _, section := range sections {
		for i := 0; i < int(section.count); i++ {
			if i > 100 {
				return nil, fmt.Errorf("too many records in section %s", section.name)
			}
			
			name, newOffset, err := r.ParseName(data, offset)
			if err != nil {
				return nil, err
			}
			offset = newOffset

			if offset+10 > len(data) {
				return nil, fmt.Errorf("RR header exceeds packet size")
			}

			rtype := DNSRecordType(binary.BigEndian.Uint16(data[offset : offset+2]))
			rclass := binary.BigEndian.Uint16(data[offset+2 : offset+4])
			ttl := binary.BigEndian.Uint32(data[offset+4 : offset+8])
			rdlength := binary.BigEndian.Uint16(data[offset+8 : offset+10])
			offset += 10

			if offset+int(rdlength) > len(data) {
				return nil, fmt.Errorf("RR data exceeds packet size")
			}

			rdata := data[offset : offset+int(rdlength)]
			rdataStart := offset
			offset += int(rdlength)

			if rclass != 1 {
				continue
			}

			parsedData, err := r.ParseRecordData(rtype, rdata, data, rdataStart)
			if err != nil {
				return nil, err
			}

			typeName := dnsTypeToString[rtype]
			if typeName == "" {
				typeName = fmt.Sprintf("TYPE%d", rtype)
			}

			record := DNSRecord{
				Name:          name,
				Type:          rtype,
				TypeName:      typeName,
				TTL:           ttl,
				Data:          parsedData,
				Section:       section.name,
				Authoritative: aa == 1,
			}

			if rtype == DNSTypeMX {
				if mxData, ok := parsedData.(map[string]interface{}); ok {
					if pref, ok := mxData["preference"].(uint16); ok {
						record.Preference = &pref
						record.Data = mxData["exchange"]
					}
				}
			}

			records = append(records, record)
		}
	}

	return records, nil
}

func (r *DNSResolver) SendQuery(query []byte, server string) ([]byte, error) {
	if r.UseTCP {
		r.poolMutex.Lock()
		pool, exists := r.connPools[server]
		if !exists {
			pool = newConnectionPool(10)
			r.connPools[server] = pool
		}
		r.poolMutex.Unlock()

		conn, err := pool.Get(server)
		if err != nil {
			return nil, err
		}
		defer pool.Put(conn)
		
		conn.SetDeadline(time.Now().Add(r.Timeout))

		lengthBuf := make([]byte, 2)
		binary.BigEndian.PutUint16(lengthBuf, uint16(len(query)))
		if _, err := conn.Write(append(lengthBuf, query...)); err != nil {
			return nil, err
		}

		responseLengthBuf := make([]byte, 2)
		if _, err := conn.Read(responseLengthBuf); err != nil {
			return nil, err
		}
		responseLength := binary.BigEndian.Uint16(responseLengthBuf)
		
		if responseLength > 4096 {
			return nil, fmt.Errorf("response too large: %d bytes", responseLength)
		}

		response := make([]byte, responseLength)
		if _, err := conn.Read(response); err != nil {
			return nil, err
		}
		return response, nil
	} else {
		conn, err := net.DialTimeout("udp", server, r.Timeout)
		if err != nil {
			return nil, err
		}
		defer conn.Close()
		conn.SetDeadline(time.Now().Add(r.Timeout))

		if _, err := conn.Write(query); err != nil {
			return nil, err
		}

		response := make([]byte, 4096)
		n, err := conn.Read(response)
		if err != nil {
			return nil, err
		}
		return response[:n], nil
	}
}

func (r *DNSResolver) SendQueryWithContext(ctx context.Context, query []byte, server string) ([]byte, error) {
	done := make(chan struct{})
	var response []byte
	var err error
	
	go func() {
		response, err = r.SendQuery(query, server)
		close(done)
	}()
	
	select {
	case <-done:
		return response, err
	case <-ctx.Done():
		return nil, ctx.Err()
	}
}

func (r *DNSResolver) ProcessRecords(records []DNSRecord, domain string, queryType DNSRecordType, server string, followCnames bool, redirectCount int) ([]DNSRecord, error) {
	if queryType == DNSTypeANY {
		return records, nil
	}

	if redirectCount > r.MaxRedirects {
		return nil, fmt.Errorf("maximum CNAME redirects exceeded (%d)", r.MaxRedirects)
	}

	var targetRecords, cnameRecords []DNSRecord
	for _, rec := range records {
		if rec.Type == queryType && rec.Section == "answer" {
			targetRecords = append(targetRecords, rec)
		}
		if rec.Type == DNSTypeCNAME && rec.Section == "answer" {
			cnameRecords = append(cnameRecords, rec)
		}
	}

	if len(targetRecords) > 0 {
		return targetRecords, nil
	} else if followCnames && len(cnameRecords) > 0 {
		cnameTarget, ok := cnameRecords[0].Data.(string)
		if !ok {
			return nil, fmt.Errorf("invalid CNAME data type")
		}
		fmt.Fprintf(os.Stderr, "Following CNAME %s -> %s\n", domain, cnameTarget)
		return r.Resolve(cnameTarget, queryType, server, true, redirectCount+1)
	}

	return nil, nil
}

func (r *DNSResolver) ValidateDNSSECRecords(records []DNSRecord, domain string) (bool, error) {
	if !r.ValidateDNSSEC {
		return true, nil
	}
	
	var rrsigRecords []RRSIGData
	var signedRecords []DNSRecord
	
	for _, rec := range records {
		if rec.Type == DNSTypeRRSIG {
			if data, ok := rec.Data.(RRSIGData); ok {
				rrsigRecords = append(rrsigRecords, data)
			}
		} else {
			signedRecords = append(signedRecords, rec)
		}
	}
	
	if len(rrsigRecords) == 0 && len(signedRecords) > 0 {
		return false, fmt.Errorf("no RRSIG records found for signed data")
	}
	
	return true, nil
}

func (r *DNSResolver) Resolve(domain string, queryType interface{}, server string, followCnames bool, redirectCount int) ([]DNSRecord, error) {
	ctx := context.Background()
	return r.ResolveWithContext(ctx, domain, queryType, server, followCnames, redirectCount)
}

func (r *DNSResolver) ResolveWithContext(ctx context.Context, domain string, queryType interface{}, server string, followCnames bool, redirectCount int) ([]DNSRecord, error) {
	if !r.IsValidDomain(domain) {
		return nil, fmt.Errorf("invalid domain format: %s", domain)
	}

	var qType DNSRecordType
	switch v := queryType.(type) {
	case string:
		var ok bool
		qType, ok = dnsTypeMap[strings.ToUpper(v)]
		if !ok {
			return nil, fmt.Errorf("unsupported query type: %s", v)
		}
	case DNSRecordType:
		qType = v
	case []string:
		var results []DNSRecord
		for _, qt := range v {
			recs, err := r.ResolveWithContext(ctx, domain, qt, server, followCnames, redirectCount)
			if err != nil {
				return nil, err
			}
			results = append(results, recs...)
		}
		return results, nil
	case []DNSRecordType:
		var results []DNSRecord
		for _, qt := range v {
			recs, err := r.ResolveWithContext(ctx, domain, qt, server, followCnames, redirectCount)
			if err != nil {
				return nil, err
			}
			results = append(results, recs...)
		}
		return results, nil
	default:
		return nil, fmt.Errorf("invalid query type")
	}

	cacheKey := fmt.Sprintf("%s:%d:%s:%v", domain, qType, server, followCnames)
	
	r.cacheMutex.RLock()
	if entry, found := r.cache[cacheKey]; found && time.Now().Before(entry.expiresAt) {
		r.cacheMutex.RUnlock()
		return entry.records, nil
	}
	r.cacheMutex.RUnlock()

	servers := r.DefaultServers
	if server != "" {
		servers = []string{server}
	}

	var lastErrors []string

	for attempt := 0; attempt < r.Retries; attempt++ {
		for _, currentServer := range servers {
			r.statsMutex.Lock()
			r.queryStats[currentServer]++
			r.statsMutex.Unlock()

			select {
			case <-ctx.Done():
				return nil, ctx.Err()
			default:
			}

			query, tid := r.BuildQuery(domain, qType)
			startTime := time.Now()

			data, err := r.SendQueryWithContext(ctx, query, currentServer)
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				continue
			}

			if len(data) == 0 {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: Empty response", currentServer))
				continue
			}

			records, err := r.ParseResponse(data, tid)
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				continue
			}

			if len(records) == 0 {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: No records in response", currentServer))
				continue
			}

			valid, err := r.ValidateDNSSECRecords(records, domain)
			if err != nil || !valid {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: DNSSEC validation failed: %v", currentServer, err))
				if r.ValidateDNSSEC {
					continue
				}
			}

			finalRecords, err := r.ProcessRecords(records, domain, qType, currentServer, followCnames, redirectCount)
			if err != nil {
				lastErrors = append(lastErrors, fmt.Sprintf("%s: %v", currentServer, err))
				continue
			}

			if finalRecords != nil {
				fmt.Fprintf(os.Stderr, "Resolved %s (%v) via %s in %v\n",
					domain, qType, currentServer, time.Since(startTime))
				
				r.cacheMutex.Lock()
				r.cache[cacheKey] = cacheEntry{
					records:   finalRecords,
					expiresAt: time.Now().Add(r.cacheTTL),
				}
				r.cacheMutex.Unlock()
				
				return finalRecords, nil
			}

			lastErrors = append(lastErrors, fmt.Sprintf("%s: No matching records", currentServer))
		}

		if attempt < r.Retries-1 {
			backoff := time.Duration(1<<uint(attempt)) * time.Second
			if backoff > 10*time.Second {
				backoff = 10 * time.Second
			}
			
			select {
			case <-ctx.Done():
				return nil, ctx.Err()
			case <-time.After(backoff):
			}
		}
	}

	return nil, fmt.Errorf("all attempts failed. Errors: %s", strings.Join(lastErrors, ", "))
}

func (r *DNSResolver) ResolveAsync(ctx context.Context, domain string, queryType interface{}, server string) <-chan Result {
	resultChan := make(chan Result, 1)
	
	go func() {
		records, err := r.ResolveWithContext(ctx, domain, queryType, server, true, 0)
		select {
		case resultChan <- Result{Records: records, Err: err}:
		case <-ctx.Done():
		}
		close(resultChan)
	}()
	
	return resultChan
}

func (r *DNSResolver) Query(domain string, queryType interface{}, server string, verbose bool, jsonOutput bool, followCnames bool) error {
	records, err := r.Resolve(domain, queryType, server, followCnames, 0)
	if err != nil {
		return err
	}

	if jsonOutput {
		var qtypeStr interface{}
		switch v := queryType.(type) {
		case string:
			qtypeStr = v
		case DNSRecordType:
			qtypeStr = dnsTypeToString[v]
		case []string:
			qtypeStr = v
		case []DNSRecordType:
			var types []string
			for _, qt := range v {
				types = append(types, dnsTypeToString[qt])
			}
			qtypeStr = types
		}

		result := map[string]interface{}{
			"domain":     domain,
			"query_type": qtypeStr,
			"records":    records,
		}
		jsonData, _ := json.MarshalIndent(result, "", "  ")
		fmt.Println(string(jsonData))
		return nil
	}

	var typeStr string
	switch v := queryType.(type) {
	case string:
		typeStr = v
	case DNSRecordType:
		typeStr = dnsTypeToString[v]
	case []string:
		typeStr = strings.Join(v, ",")
	case []DNSRecordType:
		var types []string
		for _, qt := range v {
			types = append(types, dnsTypeToString[qt])
		}
		typeStr = strings.Join(types, ",")
	}

	fmt.Printf("\nDNS %s records for %s:\n", typeStr, domain)

	sections := map[string][]DNSRecord{
		"answer":     {},
		"authority":  {},
		"additional": {},
	}

	for _, rec := range records {
		sections[rec.Section] = append(sections[rec.Section], rec)
	}

	for _, secName := range []string{"answer", "authority", "additional"} {
		if len(sections[secName]) > 0 {
			fmt.Printf("\n;; %s Section:\n", strings.Title(secName))
			for _, rec := range sections[secName] {
				if verbose {
					auth := ""
					if rec.Authoritative {
						auth = " [AA]"
					}
					fmt.Printf("%s\t%d\tIN\t%s%s\t%v\n", rec.Name, rec.TTL, rec.TypeName, auth, rec.Data)
				} else {
					fmt.Printf("%v\n", rec.Data)
				}
			}
		}
	}
	fmt.Println()

	return nil
}

func (r *DNSResolver) GetStats() map[string]int64 {
	r.statsMutex.RLock()
	defer r.statsMutex.RUnlock()
	stats := make(map[string]int64)
	for k, v := range r.queryStats {
		stats[k] = v
	}
	return stats
}

func (r *DNSResolver) Close() {
	r.poolMutex.Lock()
	defer r.poolMutex.Unlock()
	
	for _, pool := range r.connPools {
		pool.Close()
	}
	r.connPools = nil
	
	r.cacheMutex.Lock()
	r.cache = make(map[string]cacheEntry)
	r.cacheMutex.Unlock()
}

func validateServerString(serverStr string) (string, error) {
	parts := strings.Split(serverStr, ":")
	if len(parts) == 0 || len(parts) > 2 {
		return "", fmt.Errorf("invalid server format: %s", serverStr)
	}

	ip := parts[0]
	port := "53"
	if len(parts) > 1 {
		port = parts[1]
	}

	if net.ParseIP(ip) == nil {
		return "", fmt.Errorf("invalid IP address: %s", ip)
	}

	if p, err := strconv.Atoi(port); err != nil || p <= 0 || p > 65535 {
		return "", fmt.Errorf("invalid port number: %s", port)
	}

	return ip + ":" + port, nil
}

func main() {
	rand.Seed(time.Now().UnixNano())

	var (
		domain         string
		queryType      string
		server         string
		useTCP         bool
		validateDNSSEC bool
		noFollowCnames bool
		verbose        bool
		jsonOutput     bool
		debug          bool
		timeoutSec     int
	)

	flag.StringVar(&domain, "domain", "", "Domain name to query")
	flag.StringVar(&queryType, "type", "A", "DNS record type or comma-separated list")
	flag.StringVar(&server, "server", "", "Specific DNS server (ip:port)")
	flag.BoolVar(&useTCP, "tcp", false, "Use TCP instead of UDP")
	flag.BoolVar(&validateDNSSEC, "dnssec", false, "Set DO bit")
	flag.BoolVar(&noFollowCnames, "no-follow-cnames", false, "Disable following CNAME records")
	flag.BoolVar(&verbose, "verbose", false, "Verbose output")
	flag.BoolVar(&jsonOutput, "json", false, "Output in JSON format")
	flag.BoolVar(&debug, "debug", false, "Enable debug output")
	flag.IntVar(&timeoutSec, "timeout", 5, "Timeout in seconds")

	flag.Parse()

	if domain == "" {
		if len(flag.Args()) > 0 {
			domain = flag.Args()[0]
		} else {
			fmt.Fprintln(os.Stderr, "Error: Domain name is required")
			os.Exit(1)
		}
	}

	var validatedServer string
	var err error
	if server != "" {
		validatedServer, err = validateServerString(server)
		if err != nil {
			fmt.Fprintf(os.Stderr, "Error: %v\n", err)
			os.Exit(1)
		}
	}

	var queryTypes interface{}
	if strings.Contains(queryType, ",") {
		queryTypes = strings.Split(queryType, ",")
	} else {
		queryTypes = queryType
	}

	resolver := NewDNSResolver()
	resolver.UseTCP = useTCP
	resolver.ValidateDNSSEC = validateDNSSEC
	resolver.Timeout = time.Duration(timeoutSec) * time.Second
	defer resolver.Close()

	if debug {
		fmt.Fprintf(os.Stderr, "Debug: Resolving %s type %s via %s\n",
			domain, queryType, validatedServer)
	}

	ctx, cancel := context.WithTimeout(context.Background(), resolver.Timeout)
	defer cancel()

	records, err := resolver.ResolveWithContext(ctx, domain, queryTypes, validatedServer, !noFollowCnames, 0)
	if err != nil {
		fmt.Fprintf(os.Stderr, "Error: %v\n", err)
		os.Exit(1)
	}

	if jsonOutput {
		result := map[string]interface{}{
			"domain":     domain,
			"query_type": queryType,
			"records":    records,
		}
		jsonData, _ := json.MarshalIndent(result, "", "  ")
		fmt.Println(string(jsonData))
	} else {
		fmt.Printf("\nDNS %s records for %s:\n", queryType, domain)
		for _, rec := range records {
			if verbose {
				fmt.Printf("%s\t%d\tIN\t%s\t%v\n", rec.Name, rec.TTL, rec.TypeName, rec.Data)
			} else {
				fmt.Printf("%v\n", rec.Data)
			}
		}
		fmt.Println()
	}

	if debug {
		stats := resolver.GetStats()
		fmt.Fprintf(os.Stderr, "Debug: Query stats: %v\n", stats)
	}
}
