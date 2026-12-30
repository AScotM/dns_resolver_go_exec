.PHONY: build test vet clean

build:
	go build -o dns_resolver_go_exec .

test:
	go test -v ./...

vet:
	go vet ./...

clean:
	rm -f dns_resolver_go_exec
