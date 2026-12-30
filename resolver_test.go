package main

import (
	"context"
	"errors"
	"io"
	"reflect"
	"testing"
	"time"
)

func testConfig() Config {
	return Config{Servers: []string{"127.0.0.1:53"}, Timeout: time.Second,
		Deadline: 3*time.Second, FollowCNAME: true}
}

func answer(owner string, typ DNSRecordType, value interface{}, ttl uint32) DNSRecord {
	return DNSRecord{Name: owner, Type: typ, TypeName: typeName(typ),
		Data: value, TTL: ttl, Section: "answer"}
}

func TestTTLCache(t *testing.T) {
	r := newResolver(testConfig(), io.Discard)
	key := cacheKey{server: "127.0.0.1:53", name: "example.org", typ: DNSTypeA}
	now := time.Now()
	msg := Message{Records: []DNSRecord{
		answer("example.org", DNSTypeA, "192.0.2.1", 60),
		{Name: "example.org", Type: DNSTypeNS, TTL: 20, Section: "authority", Data: "ns.example.org"},
	}}
	r.store(key, msg, "udp", now)
	got, network, ok := r.cached(key, now.Add(5*time.Second))
	if !ok || network != "udp" || got.Records[0].TTL != 55 || got.Records[1].TTL != 15 {
		t.Fatalf("unexpected cache result: %+v", got)
	}
	if msg.Records[0].TTL != 60 {
		t.Fatal("cache mutated the original TTL")
	}
	if _, _, ok := r.cached(key, now.Add(20*time.Second)); ok {
		t.Fatal("expired cache entry was returned")
	}
	msg.Records[0].TTL = 0
	r.store(key, msg, "udp", now)
	if _, _, ok := r.cached(key, now); ok {
		t.Fatal("zero-TTL response was cached")
	}
}

func TestCNAMEOwnerSelection(t *testing.T) {
	r := newResolver(testConfig(), io.Discard)
	calls := 0
	r.exchange = func(ctx context.Context, server string, q Question, tcp, dnssec, edns bool) (Message, string, error) {
		calls++
		return Message{Records: []DNSRecord{
			answer("unrelated.example", DNSTypeA, "192.0.2.99", 60),
			answer("example.org", DNSTypeCNAME, "target.example.org", 60),
			answer("target.example.org", DNSTypeA, "192.0.2.1", 60),
		}}, "udp", nil
	}
	result := r.resolve(context.Background(), "example.org", DNSTypeA)
	if result.Status != "NOERROR" || calls != 1 || len(result.Records) != 1 ||
		len(result.Aliases) != 1 || result.Records[0].Data != "192.0.2.1" {
		t.Fatalf("unexpected CNAME result: %+v", result)
	}
}

func TestCNAMEFollowAcrossQueries(t *testing.T) {
	r := newResolver(testConfig(), io.Discard)
	var questions []string
	r.exchange = func(ctx context.Context, server string, q Question, tcp, dnssec, edns bool) (Message, string, error) {
		questions = append(questions, q.Name)
		if q.Name == "example.org" {
			return Message{Records: []DNSRecord{answer(q.Name, DNSTypeCNAME, "target.example.org", 60)}}, "udp", nil
		}
		return Message{Records: []DNSRecord{answer(q.Name, DNSTypeA, "192.0.2.1", 60)}}, "udp", nil
	}
	result := r.resolve(context.Background(), "example.org", DNSTypeA)
	if result.Status != "NOERROR" ||
		!reflect.DeepEqual(questions, []string{"example.org", "target.example.org"}) {
		t.Fatalf("unexpected follow-up: %+v, %v", result, questions)
	}
}

func TestCNAMELoop(t *testing.T) {
	r := newResolver(testConfig(), io.Discard)
	r.exchange = func(ctx context.Context, server string, q Question, tcp, dnssec, edns bool) (Message, string, error) {
		return Message{Records: []DNSRecord{
			answer("example.org", DNSTypeCNAME, "target.example.org", 60),
			answer("target.example.org", DNSTypeCNAME, "example.org", 60),
		}}, "udp", nil
	}
	result := r.resolve(context.Background(), "example.org", DNSTypeA)
	if result.Status != "ERROR" || result.Error == "" {
		t.Fatalf("CNAME loop not detected: %+v", result)
	}
}

func TestNoFollow(t *testing.T) {
	cfg := testConfig()
	cfg.FollowCNAME = false
	r := newResolver(cfg, io.Discard)
	r.exchange = func(ctx context.Context, server string, q Question, tcp, dnssec, edns bool) (Message, string, error) {
		return Message{Records: []DNSRecord{answer(q.Name, DNSTypeCNAME, "target.example.org", 60)}}, "udp", nil
	}
	result := r.resolve(context.Background(), "example.org", DNSTypeA)
	if result.Status != "CNAME" || len(result.Records) != 1 ||
		result.Records[0].Type != DNSTypeCNAME {
		t.Fatalf("unexpected no-follow result: %+v", result)
	}
}

func TestNegativeAnswersAreNotRetried(t *testing.T) {
	for _, test := range []struct {
		rcode uint16
		want string
	}{{0, "NODATA"}, {3, "NXDOMAIN"}} {
		cfg := testConfig()
		cfg.Retries = 2
		cfg.Servers = append(cfg.Servers, "127.0.0.2:53")
		r := newResolver(cfg, io.Discard)
		calls := 0
		r.exchange = func(ctx context.Context, server string, q Question, tcp, dnssec, edns bool) (Message, string, error) {
			calls++
			return Message{RCode: test.rcode}, "udp", nil
		}
		result := r.resolve(context.Background(), "example.org", DNSTypeA)
		if result.Status != test.want || calls != 1 {
			t.Fatalf("unexpected negative response: %+v, calls=%d", result, calls)
		}
	}
}

func TestRetriesAndEDNSFallback(t *testing.T) {
	cfg := testConfig()
	cfg.Servers = []string{"127.0.0.1:53", "127.0.0.2:53"}
	r := newResolver(cfg, io.Discard)
	var calls []bool
	r.exchange = func(ctx context.Context, server string, q Question, tcp, dnssec, edns bool) (Message, string, error) {
		calls = append(calls, edns)
		if server == cfg.Servers[0] {
			return Message{}, "udp", errors.New("unavailable")
		}
		if edns {
			return Message{RCode: 1}, "udp", nil
		}
		return Message{Records: []DNSRecord{answer(q.Name, DNSTypeA, "192.0.2.1", 60)}}, "udp", nil
	}
	result := r.resolve(context.Background(), "example.org", DNSTypeA)
	if result.Status != "NOERROR" || !reflect.DeepEqual(calls, []bool{true, true, false}) {
		t.Fatalf("unexpected retry sequence: %+v, %v", result, calls)
	}
}

func TestExitCodes(t *testing.T) {
	for _, test := range []struct {
		status string
		code int
	}{{"NOERROR", 0}, {"CNAME", 0}, {"NODATA", 2}, {"NXDOMAIN", 2}, {"SERVFAIL", 1}, {"ERROR", 1}} {
		if got := resultExitCode([]QueryResult{{Status: test.status}}); got != test.code {
			t.Errorf("%s exit = %d, want %d", test.status, got, test.code)
		}
	}
}

func TestOptionsAndServers(t *testing.T) {
	opts, err := parseOptions([]string{"--type", "A, AAAA", "--server", "[2001:db8::1]:5353", "Example.ORG."}, io.Discard)
	if err != nil || opts.Domain != "example.org" ||
		!reflect.DeepEqual(opts.Types, []DNSRecordType{DNSTypeA, DNSTypeAAAA}) ||
		!reflect.DeepEqual(opts.Config.Servers, []string{"[2001:db8::1]:5353"}) {
		t.Fatalf("invalid options: %+v, %v", opts, err)
	}
	opts, err = parseOptions([]string{"--type", "PTR", "192.0.2.1"}, io.Discard)
	if err != nil || opts.Domain != "1.2.0.192.in-addr.arpa" {
		t.Fatalf("incorrect PTR name: %s, %v", opts.Domain, err)
	}
	for _, input := range []string{"example.org", "127.0.0.1:0", "[::1]:65536"} {
		if _, err := normalizeServer(input); err == nil {
			t.Errorf("accepted invalid server %s", input)
		}
	}
	got := parseResolvConf("nameserver 127.0.0.53\nnameserver 2001:db8::1 # comment\nnameserver 127.0.0.53\n")
	if !reflect.DeepEqual(got, []string{"127.0.0.53:53", "[2001:db8::1]:53"}) {
		t.Fatalf("unexpected resolv.conf parsing: %v", got)
	}
}
