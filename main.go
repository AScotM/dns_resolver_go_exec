package main

import (
	"context"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"net"
	"os"
	"os/signal"
	"strconv"
	"strings"
	"time"
)

const version = "2.0.0"

type Options struct {
	Config Config
	Domain string
	Types []DNSRecordType
	JSON bool
	Verbose bool
	Version bool
}

type Report struct {
	Domain string `json:"domain"`
	QueryType string `json:"query_type"`
	DNSSECRequested bool `json:"dnssec_requested"`
	DNSSECLocallyValidated bool `json:"dnssec_locally_validated"`
	Records []DNSRecord `json:"records"`
	Results []QueryResult `json:"results"`
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func parseOptions(args []string, stderr io.Writer) (Options, error) {
	var opts Options
	flags := flag.NewFlagSet("dns_resolver_go_exec", flag.ContinueOnError)
	flags.SetOutput(stderr)
	var types, servers string
	var timeoutSeconds, deadlineSeconds int
	var noFollow bool
	flags.StringVar(&opts.Domain, "domain", "", "domain name to query (or positional argument)")
	flags.StringVar(&types, "type", "A", "record type or comma-separated types")
	flags.StringVar(&servers, "server", "", "DNS server IP[:port], or comma-separated servers")
	flags.BoolVar(&opts.Config.UseTCP, "tcp", false, "force DNS over TCP")
	flags.BoolVar(&opts.Config.DNSSEC, "dnssec", false, "request DNSSEC data (DO bit; no local validation)")
	flags.BoolVar(&noFollow, "no-follow-cnames", false, "do not follow CNAME aliases")
	flags.BoolVar(&opts.Config.AllSections, "all-sections", false, "include answer, authority, and additional records")
	flags.BoolVar(&opts.Verbose, "verbose", false, "show record details and response metadata")
	flags.BoolVar(&opts.JSON, "json", false, "output a JSON report")
	flags.BoolVar(&opts.Config.Debug, "debug", false, "show exchange diagnostics on stderr")
	flags.IntVar(&timeoutSeconds, "timeout", 5, "timeout per server attempt in seconds")
	flags.IntVar(&deadlineSeconds, "deadline", 15, "overall deadline in seconds")
	flags.IntVar(&opts.Config.Retries, "retries", 1, "additional attempts per resolver")
	flags.BoolVar(&opts.Version, "version", false, "print version")
	if err := flags.Parse(args); err != nil {
		return opts, err
	}
	if opts.Version {
		return opts, nil
	}
	if opts.Domain == "" && flags.NArg() == 1 {
		opts.Domain = flags.Arg(0)
	} else if flags.NArg() != 0 {
		return opts, errors.New("provide one domain; place flags before a positional domain")
	}
	if opts.Domain == "" {
		return opts, errors.New("domain name is required")
	}
	if timeoutSeconds < 1 || timeoutSeconds > 3600 || deadlineSeconds < 1 ||
		deadlineSeconds > 3600 || opts.Config.Retries < 0 || opts.Config.Retries > 10 {
		return opts, errors.New("timeouts must be 1–3600 seconds; retries must be 0–10")
	}
	opts.Config.Timeout = time.Duration(timeoutSeconds)*time.Second
	opts.Config.Deadline = time.Duration(deadlineSeconds)*time.Second
	opts.Config.FollowCNAME = !noFollow

	seen := make(map[DNSRecordType]bool)
	for _, entry := range strings.Split(types, ",") {
		typ, err := parseType(entry)
		if err != nil {
			return opts, err
		}
		if !seen[typ] {
			opts.Types = append(opts.Types, typ)
			seen[typ] = true
		}
	}
	if len(opts.Types) > 32 {
		return opts, errors.New("at most 32 distinct record types per invocation")
	}
	if len(opts.Types) == 1 && opts.Types[0] == DNSTypePTR {
		if ip := net.ParseIP(opts.Domain); ip != nil {
			opts.Domain = reverseName(ip)
		}
	}
	var err error
	opts.Domain, err = normalizeName(opts.Domain)
	if err != nil {
		return opts, err
	}
	if servers != "" {
		seenServers := make(map[string]bool)
		for _, raw := range strings.Split(servers, ",") {
			server, err := normalizeServer(raw)
			if err != nil {
				return opts, err
			}
			if !seenServers[server] {
				opts.Config.Servers = append(opts.Config.Servers, server)
				seenServers[server] = true
			}
		}
	}
	return opts, nil
}

func reverseName(ip net.IP) string {
	if v4 := ip.To4(); v4 != nil {
		return fmt.Sprintf("%d.%d.%d.%d.in-addr.arpa", v4[3], v4[2], v4[1], v4[0])
	}
	digits := hex.EncodeToString(ip.To16())
	parts := make([]string, 0, len(digits))
	for i := len(digits)-1; i >= 0; i-- {
		parts = append(parts, digits[i:i+1])
	}
	return strings.Join(parts, ".")+".ip6.arpa"
}

func safeText(value string) string {
	quoted := strconv.QuoteToGraphic(value)
	return quoted[1:len(quoted)-1]
}

func formatData(record DNSRecord) string {
	if record.Preference != nil {
		return fmt.Sprintf("%d %s", *record.Preference, safeText(fmt.Sprint(record.Data)))
	}
	switch data := record.Data.(type) {
	case string:
		return safeText(data)
	case []string:
		parts := make([]string, 0, len(data))
		for _, part := range data {
			parts = append(parts, strconv.QuoteToGraphic(part))
		}
		return strings.Join(parts, " ")
	default:
		encoded, err := json.Marshal(data)
		if err != nil {
			return "<unprintable record data>"
		}
		return string(encoded)
	}
}

func renderText(report Report, opts Options, output io.Writer) error {
	var text strings.Builder
	fmt.Fprintf(&text, "DNS %s records for %s\n", report.QueryType, safeText(report.Domain))
	for _, result := range report.Results {
		fmt.Fprintf(&text, "\n;; %s: %s\n", result.QueryType, result.Status)
		if result.Error != "" {
			fmt.Fprintf(&text, "Error: %s\n", safeText(result.Error))
		}
		if opts.Verbose || opts.Config.DNSSEC {
			for _, exchange := range result.Exchanges {
				fmt.Fprintf(&text, ";; %s %s via %s/%s: %s, AA=%t RA=%t AD=%t, %.2f ms",
					safeText(exchange.Name), exchange.QueryType, exchange.Server,
					exchange.Transport, exchange.RCodeName, exchange.Authoritative,
					exchange.RecursionAvailable, exchange.AuthenticatedData, exchange.DurationMS)
				if exchange.Cached {
					text.WriteString(" (cached)")
				}
				text.WriteByte('\n')
			}
		}
		if opts.Verbose && !opts.Config.AllSections {
			for _, alias := range result.Aliases {
				fmt.Fprintf(&text, ";; alias: %s -> %s\n", safeText(alias.Name), formatData(alias))
			}
		}
		for _, record := range result.Records {
			if opts.Verbose || opts.Config.AllSections {
				fmt.Fprintf(&text, "[%s] %s\t%d\tIN\t%s\t%s\n",
					record.Section, safeText(record.Name), record.TTL, record.TypeName, formatData(record))
			} else {
				fmt.Fprintln(&text, formatData(record))
			}
		}
	}
	if report.DNSSECRequested {
		text.WriteString("\n;; DNSSEC data requested; AD is the upstream resolver's assertion, not local validation.\n")
	}
	_, err := io.WriteString(output, text.String())
	return err
}

func resultExitCode(results []QueryResult) int {
	code := 0
	for _, result := range results {
		switch result.Status {
		case "NOERROR", "CNAME":
		case "NXDOMAIN", "NODATA", "REFERRAL":
			code = 2
		default:
			return 1
		}
	}
	return code
}

func run(args []string, stdout, stderr io.Writer) int {
	opts, err := parseOptions(args, stderr)
	if errors.Is(err, flag.ErrHelp) {
		return 0
	}
	if err != nil {
		fmt.Fprintf(stderr, "dns_resolver: %s\n", err)
		return 3
	}
	if opts.Version {
		if _, err := fmt.Fprintln(stdout, version); err != nil {
			return 1
		}
		return 0
	}
	if len(opts.Config.Servers) == 0 {
		opts.Config.Servers, err = systemServers("/etc/resolv.conf")
		if err != nil {
			fmt.Fprintf(stderr, "dns_resolver: %s\n", err)
			return 1
		}
	}
	signalCtx, stop := signal.NotifyContext(context.Background(), os.Interrupt)
	defer stop()
	ctx, cancel := context.WithTimeout(signalCtx, opts.Config.Deadline)
	defer cancel()
	resolver := newResolver(opts.Config, stderr)
	report := Report{Domain: opts.Domain, DNSSECRequested: opts.Config.DNSSEC,
		Records: make([]DNSRecord, 0), Results: make([]QueryResult, 0)}
	typeLabels := make([]string, 0, len(opts.Types))
	for _, typ := range opts.Types {
		typeLabels = append(typeLabels, typeName(typ))
		result := resolver.resolve(ctx, opts.Domain, typ)
		report.Results = append(report.Results, result)
		report.Records = append(report.Records, result.Records...)
	}
	report.QueryType = strings.Join(typeLabels, ",")
	if opts.JSON {
		encoder := json.NewEncoder(stdout)
		encoder.SetIndent("", "  ")
		err = encoder.Encode(report)
	} else {
		err = renderText(report, opts, stdout)
	}
	if err != nil {
		fmt.Fprintf(stderr, "dns_resolver: cannot write report: %v\n", err)
		return 1
	}
	if signalCtx.Err() != nil {
		return 130
	}
	return resultExitCode(report.Results)
}
