package main

import (
	"context"
	"fmt"
	"io"
	"strings"
	"time"
)

type Config struct {
	Servers []string
	Timeout time.Duration
	Deadline time.Duration
	Retries int
	UseTCP bool
	DNSSEC bool
	FollowCNAME bool
	AllSections bool
	Debug bool
}

type ExchangeInfo struct {
	Name string `json:"name"`
	QueryType string `json:"query_type"`
	Server string `json:"server"`
	Transport string `json:"transport"`
	DurationMS float64 `json:"duration_ms"`
	Cached bool `json:"cached"`
	RCode uint16 `json:"rcode"`
	RCodeName string `json:"rcode_name"`
	Authoritative bool `json:"authoritative"`
	RecursionAvailable bool `json:"recursion_available"`
	AuthenticatedData bool `json:"authenticated_data"`
	EDNS *EDNSInfo `json:"edns,omitempty"`
}

type QueryResult struct {
	QueryType string `json:"query_type"`
	Status string `json:"status"`
	Records []DNSRecord `json:"records"`
	Aliases []DNSRecord `json:"aliases"`
	Exchanges []ExchangeInfo `json:"exchanges"`
	Error string `json:"error,omitempty"`
}

type cacheKey struct {
	server string
	name string
	typ DNSRecordType
	dnssec bool
	tcp bool
}

type cacheEntry struct {
	message Message
	network string
	stored time.Time
	expires time.Time
}

type exchangeFunc func(context.Context, string, Question, bool, bool, bool) (Message, string, error)

type Resolver struct {
	config Config
	cache map[cacheKey]cacheEntry
	exchange exchangeFunc
	diagnostics io.Writer
}

func newResolver(config Config, diagnostics io.Writer) *Resolver {
	return &Resolver{config: config, cache: make(map[cacheKey]cacheEntry),
		exchange: queryTransport, diagnostics: diagnostics}
}

func (r *Resolver) debug(format string, args ...interface{}) {
	if r.config.Debug {
		fmt.Fprintf(r.diagnostics, "dns_resolver: "+format+"\n", args...)
	}
}

func (r *Resolver) cached(key cacheKey, now time.Time) (Message, string, bool) {
	entry, found := r.cache[key]
	if !found || !now.Before(entry.expires) {
		delete(r.cache, key)
		return Message{}, "", false
	}
	msg := entry.message
	msg.Records = append([]DNSRecord(nil), entry.message.Records...)
	elapsed := uint32(now.Sub(entry.stored)/time.Second)
	for i := range msg.Records {
		if elapsed >= msg.Records[i].TTL {
			msg.Records[i].TTL = 0
		} else {
			msg.Records[i].TTL -= elapsed
		}
	}
	return msg, entry.network, true
}

// Only cache successful responses containing answer records. Use the smallest
// TTL of every retained record; do not cache TTL-zero or negative responses.
func (r *Resolver) store(key cacheKey, msg Message, network string, now time.Time) {
	if msg.RCode != 0 || len(msg.Records) == 0 {
		return
	}
	minTTL := ^uint32(0)
	hasAnswer := false
	for _, record := range msg.Records {
		if record.Section == "answer" {
			hasAnswer = true
		}
		if record.TTL < minTTL {
			minTTL = record.TTL
		}
	}
	if !hasAnswer || minTTL == 0 {
		return
	}
	if len(r.cache) >= 256 {
		for k, entry := range r.cache {
			if !now.Before(entry.expires) {
				delete(r.cache, k)
			}
		}
		if len(r.cache) >= 256 {
			for k := range r.cache {
				delete(r.cache, k)
				break
			}
		}
	}
	msg.Records = append([]DNSRecord(nil), msg.Records...)
	r.cache[key] = cacheEntry{msg, network, now, now.Add(time.Duration(minTTL)*time.Second)}
}

func infoFor(q Question, server, network string, msg Message, duration time.Duration, cached bool) ExchangeInfo {
	return ExchangeInfo{
		Name: q.Name, QueryType: typeName(q.Type), Server: server, Transport: network,
		DurationMS: float64(duration)/float64(time.Millisecond), Cached: cached,
		RCode: msg.RCode, RCodeName: rcodeName(msg.RCode),
		Authoritative: msg.Authoritative, RecursionAvailable: msg.RecursionAvailable,
		AuthenticatedData: msg.AuthenticatedData, EDNS: msg.EDNS,
	}
}

func (r *Resolver) lookup(ctx context.Context, q Question) (Message, ExchangeInfo, error) {
	var lastMsg Message
	var lastInfo ExchangeInfo
	haveResponse := false
	failures := make([]string, 0)
	for attempt := 0; attempt <= r.config.Retries; attempt++ {
		for _, server := range r.config.Servers {
			if err := ctx.Err(); err != nil {
				return Message{}, ExchangeInfo{}, err
			}
			key := cacheKey{server, q.Name, q.Type, r.config.DNSSEC, r.config.UseTCP}
			if msg, network, ok := r.cached(key, time.Now()); ok {
				return msg, infoFor(q, server, network, msg, 0, true), nil
			}
			start := time.Now()
			attemptCtx, cancel := context.WithTimeout(ctx, r.config.Timeout)
			msg, network, err := r.exchange(attemptCtx, server, q, r.config.UseTCP, r.config.DNSSEC, true)
			// Some old resolvers reject EDNS. Retry without an OPT record only
			// when DNSSEC data was not requested.
			if err == nil && !r.config.DNSSEC &&
				(msg.RCode == 1 || msg.RCode == 4 || msg.RCode == 16) {
				r.debug("retrying without EDNS via %s", server)
				msg, network, err = r.exchange(attemptCtx, server, q, r.config.UseTCP, false, false)
			}
			cancel()
			if err != nil {
				failures = append(failures, fmt.Sprintf("%s: %v", server, err))
				r.debug("%s %s via %s: %v", q.Name, typeName(q.Type), server, err)
				continue
			}
			info := infoFor(q, server, network, msg, time.Since(start), false)
			r.debug("%s %s via %s/%s: %s (%.2f ms)", q.Name, typeName(q.Type),
				server, network, info.RCodeName, info.DurationMS)
			// NXDOMAIN and NOERROR (including NODATA) are actual DNS results,
			// not transport failures to hide by switching resolvers.
			if msg.RCode == 0 || msg.RCode == 3 {
				r.store(key, msg, network, time.Now())
				return msg, info, nil
			}
			lastMsg, lastInfo, haveResponse = msg, info, true
		}
	}
	if haveResponse {
		return lastMsg, lastInfo, nil
	}
	if err := ctx.Err(); err != nil {
		return Message{}, ExchangeInfo{}, err
	}
	return Message{}, ExchangeInfo{}, fmt.Errorf("all DNS attempts failed: %s", strings.Join(failures, "; "))
}

func selectAnswers(records []DNSRecord, owner string, typ DNSRecordType) []DNSRecord {
	selected := make([]DNSRecord, 0)
	for _, record := range records {
		if record.Section == "answer" && strings.EqualFold(record.Name, owner) &&
			(typ == DNSTypeANY || record.Type == typ) {
			selected = append(selected, record)
		}
	}
	return selected
}

func isReferral(records []DNSRecord) bool {
	hasNS := false
	for _, record := range records {
		if record.Section == "authority" {
			if record.Type == DNSTypeSOA {
				return false
			}
			if record.Type == DNSTypeNS {
				hasNS = true
			}
		}
	}
	return hasNS
}

func (r *Resolver) resolve(ctx context.Context, name string, typ DNSRecordType) QueryResult {
	result := QueryResult{QueryType: typeName(typ), Records: make([]DNSRecord, 0),
		Aliases: make([]DNSRecord, 0), Exchanges: make([]ExchangeInfo, 0)}
	current := name
	visited := map[string]bool{strings.ToLower(name): true}
	hops := 0
	const maxCNAMEHops = 15
	for {
		q := Question{Name: current, Type: typ, Class: 1}
		msg, info, err := r.lookup(ctx, q)
		if err != nil {
			result.Status, result.Error = "ERROR", err.Error()
			return result
		}
		result.Exchanges = append(result.Exchanges, info)
		if r.config.AllSections {
			result.Records = append(result.Records, msg.Records...)
		}
		if msg.RCode != 0 {
			result.Status = rcodeName(msg.RCode)
			return result
		}
		owner := current
		for {
			answers := selectAnswers(msg.Records, owner, typ)
			if len(answers) > 0 {
				result.Status = "NOERROR"
				if !r.config.AllSections {
					result.Records = answers
				}
				return result
			}
			aliases := selectAnswers(msg.Records, owner, DNSTypeCNAME)
			if len(aliases) == 0 {
				if owner != current {
					// The message supplied an alias but no target RRset.
					// Continue the same bounded lookup for the final owner.
					current = owner
					break
				}
				if isReferral(msg.Records) {
					result.Status = "REFERRAL"
				} else {
					result.Status = "NODATA"
				}
				return result
			}
			result.Aliases = append(result.Aliases, aliases...)
			if !r.config.FollowCNAME {
				result.Status = "CNAME"
				if !r.config.AllSections {
					result.Records = aliases
				}
				return result
			}
			target, ok := aliases[0].Data.(string)
			if !ok {
				result.Status, result.Error = "ERROR", "invalid CNAME data"
				return result
			}
			for _, alias := range aliases[1:] {
				other, ok := alias.Data.(string)
				if !ok || !strings.EqualFold(other, target) {
					result.Status, result.Error = "ERROR", "conflicting CNAME targets"
					return result
				}
			}
			target, err = normalizeName(target)
			if err != nil {
				result.Status, result.Error = "ERROR", err.Error()
				return result
			}
			hops++
			if visited[target] || hops > maxCNAMEHops {
				result.Status, result.Error = "ERROR", "CNAME loop or maximum alias depth exceeded"
				return result
			}
			visited[target] = true
			r.debug("following CNAME %s -> %s", owner, target)
			owner = target
		}
	}
}
