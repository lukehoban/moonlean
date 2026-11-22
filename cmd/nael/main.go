// Command nael type checks a Lean 4 export file (lean4export NDJSON format).
//
//	nael [-v] [-k] file.ndjson
//
// With -k, declarations that fail to check are reported and skipped, and
// checking continues (declarations depending on them then fail too).
package main

import (
	"flag"
	"fmt"
	"os"

	"github.com/lukehoban/nael/export"
	"github.com/lukehoban/nael/kernel"
)

func main() {
	verbose := flag.Bool("v", false, "print each declaration as it is checked")
	keepGoing := flag.Bool("k", false, "report failing declarations and keep going")
	flag.Parse()
	if flag.NArg() != 1 {
		fmt.Fprintln(os.Stderr, "usage: nael [-v] [-k] file.ndjson")
		os.Exit(2)
	}
	f, err := os.Open(flag.Arg(0))
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	defer f.Close()
	decls, err := export.Parse(f)
	if err != nil {
		fmt.Fprintln(os.Stderr, "parse error:", err)
		os.Exit(1)
	}
	env := kernel.NewEnvironment()
	failed := 0
	for _, d := range decls {
		if err := env.Add(d); err != nil {
			fmt.Fprintln(os.Stderr, "error:", err)
			if !*keepGoing {
				os.Exit(1)
			}
			failed++
			continue
		}
		if *verbose {
			fmt.Println("✓", d.DeclName())
		}
	}
	if failed > 0 {
		fmt.Printf("checked %d declarations, %d failed\n", len(decls)-failed, failed)
		os.Exit(1)
	}
	fmt.Printf("checked %d declarations\n", len(decls))
}
