// Command nael type checks a Lean 4 export file (lean4export NDJSON format).
//
//	nael [-v] file.ndjson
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
	flag.Parse()
	if flag.NArg() != 1 {
		fmt.Fprintln(os.Stderr, "usage: nael [-v] file.ndjson")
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
	for _, d := range decls {
		if err := env.Add(d); err != nil {
			fmt.Fprintln(os.Stderr, "error:", err)
			os.Exit(1)
		}
		if *verbose {
			fmt.Println("✓", d.DeclName())
		}
	}
	fmt.Printf("checked %d declarations\n", len(decls))
}
