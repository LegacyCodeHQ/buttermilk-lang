// check-match checks parsed Go declarations against IR-derived references.
package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"os"
	"path/filepath"
)

type reference struct {
	File     string
	Name     string
	Receiver string
	Source   string
}

type lexeme struct {
	kind token.Token
	text string
}

func lexemes(source []byte) []lexeme {
	var scan scanner.Scanner
	file := token.NewFileSet().AddFile("declaration.go", -1, len(source))
	scan.Init(file, source, nil, 0)
	var tokens []lexeme
	for {
		_, kind, text := scan.Scan()
		if kind == token.EOF {
			break
		}
		if kind == token.SEMICOLON {
			text = ";"
		}
		if kind == token.RBRACE && len(tokens) != 0 && tokens[len(tokens)-1].kind == token.SEMICOLON {
			// The last semicolon in a block may be omitted or inserted by a newline.
			tokens = tokens[:len(tokens)-1]
		}
		tokens = append(tokens, lexeme{kind, text})
	}
	return tokens
}

func formatToken(t lexeme) string {
	if t.text != "" {
		return t.text
	}
	return t.kind.String()
}

func compareDeclaration(actual, wanted []byte) error {
	got, expected := lexemes(actual), lexemes(wanted)
	for i, t := range expected {
		if i == len(got) {
			return fmt.Errorf("declaration ends before %q", formatToken(t))
		}
		if got[i] != t {
			return fmt.Errorf("token %d is %q, expected %q from IR", i+1, formatToken(got[i]), formatToken(t))
		}
	}
	if len(got) > len(expected) {
		return fmt.Errorf("unexpected token %q", formatToken(got[len(expected)]))
	}
	return nil
}

func check(directory string, refs []reference) error {
	for _, ref := range refs {
		path := filepath.Join(directory, ref.File)
		source, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		files := token.NewFileSet()
		file, err := parser.ParseFile(files, path, source, parser.SkipObjectResolution)
		if err != nil {
			return err
		}
		var match *ast.FuncDecl
		for _, statement := range file.Decls {
			f, ok := statement.(*ast.FuncDecl)
			if !ok || f.Name.Name != ref.Name {
				continue
			}
			if f.Recv == nil {
				if ref.Receiver != "" {
					continue
				}
			} else {
				if len(f.Recv.List) != 1 {
					continue
				}
				receiver, ok := f.Recv.List[0].Type.(*ast.Ident)
				if !ok || receiver.Name != ref.Receiver {
					continue
				}
			}
			if match != nil {
				return fmt.Errorf("%s:%s has multiple declarations", ref.File, ref.Name)
			}
			match = f
		}
		if match == nil || match.Body == nil {
			return fmt.Errorf("%s:%s is missing a function body", ref.File, ref.Name)
		}
		start, end := files.Position(match.Pos()).Offset, files.Position(match.End()).Offset
		if err := compareDeclaration(source[start:end], []byte(ref.Source)); err != nil {
			return fmt.Errorf("%s:%s: %w", ref.File, ref.Name, err)
		}
	}
	return nil
}

func run(args []string) error {
	if len(args) != 2 {
		return fmt.Errorf("usage: check-match <generated directory> <references.json>")
	}
	data, err := os.ReadFile(args[1])
	if err != nil {
		return err
	}
	var refs []reference
	if err := json.Unmarshal(data, &refs); err != nil {
		return err
	}
	if err := check(args[0], refs); err != nil {
		return err
	}
	if len(refs) != 0 {
		fmt.Printf("checked %d emitted Go declarations against IR\n", len(refs))
	}
	return nil
}

func main() {
	if err := run(os.Args[1:]); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
