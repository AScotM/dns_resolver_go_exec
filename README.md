# dns_resolver_go_exec

**Version:** 2.0.0  
**License:** GNU General Public License v3.0

A native, standard-library-only Go DNS client. It constructs and parses DNS
wire messages directly, supports UDP and TCP, and provides terminal and JSON
reports suitable for DNS diagnostics, scripting, and Linux infrastructure.

## Build and test

Requires Go 1.20 or newer. The client works with numeric DNS server addresses
and uses Linux's `/etc/resolv.conf` when no server is specified.

```bash
go build -o dns_resolver_go_exec .
go test ./...
go vet ./...
```

The project is split into readable source files:

- `main.go`: CLI, report rendering, and exit codes.
- `wire.go`: query construction, response validation, names and EDNS.
- `records.go`: resource-record decoders.
- `transport.go`: server configuration, UDP and framed TCP exchanges.
- `resolver.go`: retries, TTL cache, matching answer selection and CNAME traversal.

Run the whole package when using the Go runner:

```bash
go run . --domain example.org --type A
```

Use the compiled binary for automation so monitoring exit codes are preserved
directly.

## Examples

```bash
# Use the system-configured recursive DNS resolver
./dns_resolver_go_exec --domain example.org

# IPv4 and IPv6 records in one invocation
./dns_resolver_go_exec --domain example.org --type A,AAAA

# Explicit DNS server
./dns_resolver_go_exec --domain example.org --type MX --server 1.1.1.1

# IPv6 DNS server (brackets required when specifying a port)
./dns_resolver_go_exec --domain example.org --server '[2606:4700:4700::1111]:53'

# Detailed records and response metadata
./dns_resolver_go_exec --domain example.org --type SOA --verbose

# Force TCP
./dns_resolver_go_exec --domain example.org --type TXT --tcp

# Request DNSSEC data and inspect all message sections
./dns_resolver_go_exec --domain example.org --type A --dnssec --all-sections --verbose

# Inspect HTTPS service parameters
./dns_resolver_go_exec --domain example.org --type HTTPS --json

# Reverse lookup (IPv4 or IPv6)
./dns_resolver_go_exec --domain 192.0.2.1 --type PTR

# Specify a local DNS service on a nonstandard port
./dns_resolver_go_exec --domain example.org --server 127.0.0.1:5353 --debug

# Bound the total diagnostic run
./dns_resolver_go_exec --domain example.org --timeout 3 --deadline 10 --retries 1
```

A positional domain is also supported if flags precede it:

```bash
./dns_resolver_go_exec --type AAAA example.org
```

## Options

| Option | Purpose |
| --- | --- |
| `--domain NAME` | DNS name to query, including absolute names with trailing dot |
| `--type TYPES` | Record type or comma-separated types; default A |
| `--server SERVERS` | Numeric IPv4/IPv6 resolver addresses, optionally with ports, comma-separated |
| `--tcp` | Force TCP instead of initial UDP |
| `--dnssec` | Request DNSSEC records using EDNS DO; no local validation |
| `--no-follow-cnames` | Return CNAME aliases without querying their targets |
| `--all-sections` | Include answer, authority, and additional records from successful exchanges |
| `--verbose` | Show owner, TTL, type, section, alias and exchange metadata |
| `--json` | Write one structured JSON report to stdout |
| `--debug` | Write diagnostic exchange/retry information to stderr |
| `--timeout SECONDS` | Per-server attempt timeout; default 5 |
| `--deadline SECONDS` | Overall deadline across all queries and CNAME lookups; default 15 |
| `--retries N` | Additional rounds of attempts over configured servers; default 1 |
| `--version` | Print version |
| `--help` | Show options |

## DNS protocol behavior

- Uses the configured nameservers in `/etc/resolv.conf` by default, rather than
  silently sending queries to public DNS resolvers. Specify `--server` to
  override this configuration. Search-suffix expansion and NSS hosts-file
  lookup are not performed; this is a DNS wire client.
- Generates unpredictable transaction IDs using `crypto/rand`, verifies the
  responding transaction, response flags, question name, type, and class,
  and checks compression pointers and record boundaries.
- Advertises a 1232-byte EDNS UDP payload size. A matching truncated UDP
  response is retried using TCP, with a new transaction ID and complete
  two-byte length-prefixed message reads.
- DNSSEC requests set the DO flag in the OPT pseudo-record. Non-DNSSEC queries
  can retry without EDNS when a resolver explicitly reports EDNS rejection
  with a matching question.
- Timeouts and cancellation close in-flight sockets. Retries are bounded by
  the overall deadline; no response is assumed successful on transport error.
- Recognizes NXDOMAIN and NOERROR with no matching RRset without retrying them
  as transport failures. Recognizes referrals as distinct from NODATA.
- Follows CNAME chains up to 15 aliases, detects loops/conflicting targets,
  and selects answer records only for the queried or alias-target owner.
  DNAME is decoded, but the client does not implement iterative DNAME
  synthesis; recursive resolvers may include a synthesized CNAME.
- Caches positive responses only, for the smallest TTL among all records in
  the response. Cached TTLs age, and zero-TTL and negative responses are not
  cached. The cache exists only within a single invocation.

## Record types

A, AAAA, NS, CNAME, DNAME, SOA, PTR, MX, TXT, SRV, CAA, DS, DNSKEY, RRSIG, NSEC,
SVCB, HTTPS, and ANY are recognized. Other queryable types may be supplied as
`TYPE<number>`; records without a dedicated decoder are returned as
hexadecimal RDATA.

HTTPS/SVCB parameters include mandatory keys, ALPN, no-default-alpn, port,
IPv4/IPv6 hints, ECH, and DoH path; unknown parameter values remain hexadecimal.
The program reports these records as data and does not establish a service
connection or implement SVCB/HTTPS connection-selection semantics.
DNSKEY and RRSIG binary fields remain hexadecimal for compatibility.

## JSON and diagnostics

The JSON report retains the original top-level fields `domain`, `query_type`
and `records`. It also includes per-type statuses, alias chains, and response
metadata, including responding server, transport, duration, upstream AD flag,
EDNS information, and whether a cached response was used.

Normal results return matching answer records; `--all-sections` includes all
parsed IN-class records from the exchanges used by the lookup, including
authority and additional data (possibly repeated across CNAME exchanges).
OPT is reported as EDNS metadata, not a regular resource record.

Diagnostic messages are written to stderr. JSON is emitted even for DNS
negative responses and query failures, with the appropriate result status
and error text. Invalid command-line arguments and missing resolver
configuration are diagnosed before a DNS report can be produced.

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | All requested types answered, or CNAME returned with following disabled |
| 1 | At least one query failed (transport/protocol error, server error, CNAME failure), resolver configuration failed, or output failed |
| 2 | At least one NXDOMAIN, NODATA or REFERRAL result, with no code-1 failure |
| 3 | Invalid command-line arguments |
| 130 | Interrupted with Ctrl+C |

## DNSSEC and security scope

`--dnssec` requests DNSSEC data; it does not validate DNSSEC signatures or build
a chain of trust locally. The AD (Authenticated Data) bit is an assertion
from the responding upstream resolver, not proof independently verified by
this program. Plain UDP/TCP DNS is not encrypted or authenticated transport.

This is a diagnostic stub client, not a full iterative resolver,
DNSSEC validator, recursive server, or DoH/DoT client. It requires names
expressed as ASCII/Punycode and does not perform Unicode domain conversion.
Arbitrary non-UTF-8 character-string data may be represented lossily by JSON's
UTF-8 encoding; terminal text escapes control characters. Unknown binary
record types are retained as hex.

## Regression tests

```bash
go test -v ./...
go test -fuzz=FuzzParseResponse -fuzztime=15s .
```

Tests include synthetic DNS messages, malformed RDATA, EDNS flags and extended
response codes, name compression, SVCB parameters, TTL expiration, CNAME loops,
negative answers, retry behavior, IPv6 server parsing, and a loopback
UDP-to-TCP fallback using split TCP writes. The tests do not require access to
external DNS services.

## Changes in 2.0.0

- Decomposed the native DNS implementation into maintainable Go files.
- Corrected EDNS DO encoding, full TCP reads and automatic truncation fallback.
- Added strict response and RDATA validation and cryptographic randomness.
- Corrected CNAME traversal and cache expiration.
- Added IPv6 server parsing, reverse lookups, CAA and SVCB/HTTPS parameters.
- Returned distinct result statuses and automation exit codes.
- Added Go module metadata, Makefile, documentation and tests.

The original GPLv3 license is retained in LICENSE.
