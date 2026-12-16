// buttermilk-go: the Go target (notebook: targets/go).
//
// Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes a Go
// program that runs `main`, gives it a console, and exits with its exit code.
// Each Buttermilk type keeps its name, every operation is a method, and values
// come in the IR's order, each after what it uses.
//
// Usage: go run ./targets/go [--test] <file.json>     (or the IR on standard input)
//
// With --test, the program's console prints each value in the reference's format,
// (x = 0, y = 0), so a check can compare it with the reference; without it, Go's
// own, {0 0}. Only the console differs: everything before consoleMarker is the same.
package main

import (
	"encoding/json"
	"fmt"
	"go/format"
	"io"
	"os"
	"strings"
)

// The IR version this target reads.
const version = "0.0.0"

// The line after which the two modes differ.
const consoleMarker = "// The console main is given."

type partType struct {
	Name string `json:"name"`
	Type string `json:"type"`
}

type choice struct {
	Tag   string     `json:"tag"`
	Parts []partType `json:"parts"`
}

type typeDecl struct {
	Name    string     `json:"name"`
	Builtin bool       `json:"builtin"`
	Stored  *string    `json:"stored"`
	Parts   []partType `json:"parts"`
	Choices []choice   `json:"choices"`
}

type field struct {
	Name  string `json:"name"`
	Value expr   `json:"value"`
}

// A value: exactly one of number, tag (with parts), parts, ref, part or call.
type expr struct {
	Number *int64   `json:"number"`
	Tag    *string  `json:"tag"`
	Parts  *[]field `json:"parts"`
	Ref    *string  `json:"ref"`
	Kind   string   `json:"kind"`
	Part   *string  `json:"part"`
	Of     *expr    `json:"of"`
	Call   *string  `json:"call"`
	Left   *expr    `json:"left"`
	Right  *expr    `json:"right"`
	Type   string   `json:"type"`
}

type operation struct {
	Type      string `json:"type"`
	Op        string `json:"op"`
	Primitive bool   `json:"primitive"`
	Left      string `json:"left"`
	Right     string `json:"right"`
	Body      *expr  `json:"body"`
}

type step struct {
	Let       *string `json:"let"`
	Type      string  `json:"type"`
	Value     *expr   `json:"value"`
	Service   string  `json:"service"`
	Operation string  `json:"operation"`
	Argument  *expr   `json:"argument"`
}

type mainDecl struct {
	Needs    []string `json:"needs"`
	Steps    []step   `json:"steps"`
	ExitCode expr     `json:"exitCode"`
}

type valueDecl struct {
	Name  string `json:"name"`
	Type  string `json:"type"`
	Value expr   `json:"value"`
}

// Program is the IR.
type Program struct {
	Version    string      `json:"version"`
	Source     string      `json:"source"`
	Types      []typeDecl  `json:"types"`
	Operations []operation `json:"operations"`
	Values     []valueDecl `json:"values"`
	Main       *mainDecl   `json:"main"`
}

// Names Go does not take for a value, and names the program needs itself.
var reserved = map[string]bool{}

func init() {
	for _, w := range strings.Fields(`break case chan const continue default defer else fallthrough
		for func go goto if import interface map package range return select struct switch type var
		any append bool byte cap clear close complex complex64 complex128 copy delete error false
		float32 float64 imag int int8 int16 int32 int64 iota len make max min new nil panic print
		println real recover rune string true uint uint8 uint16 uint32 uint64 uintptr comparable
		main main_ init console fmt os show stdout testConsole`) {
		reserved[w] = true
	}
}

// goName is a value's or parameter's name in Go: `_` after a reserved one, until it
// is free. Buttermilk names have no `_`, so this clashes with nothing.
func goName(name string) string {
	for reserved[name] {
		name += "_"
	}
	return name
}

// exported is a part's or tag's name as Go exports it: `x` becomes `X`.
func exported(name string) string {
	return strings.ToUpper(name[:1]) + name[1:]
}

// fieldName is a part's field: `x` becomes `X`. `plus` and `minus` become `Plus_`
// and `Minus_`, since Go allows no field named like a method, `Plus` or `Minus`.
func fieldName(part string) string {
	if part == "plus" || part == "minus" {
		return exported(part) + "_"
	}
	return exported(part)
}

// method is an operation's method: `Plus` or `Minus`.
func method(op string) string {
	if op == "+" {
		return "Plus"
	}
	return "Minus"
}

type writer struct {
	types map[string]typeDecl
}

// choiceStruct is the struct for a choice: `Shape_Circle`. A Buttermilk type name
// has no `_`, so it never clashes with a declared type.
func choiceStruct(typ, tag string) string { return typ + "_" + exported(tag) }

func (w writer) fields(typ string, fs []field) string {
	parts := make([]string, len(fs))
	for i, f := range fs {
		parts[i] = fieldName(f.Name) + ": " + w.expr(f.Value)
	}
	return typ + "{" + strings.Join(parts, ", ") + "}"
}

// expr is a value as a Go expression. A number takes its type from where it is,
// except before a method, which needs the conversion: Meters(3).Plus(a).
func (w writer) expr(e expr) string {
	switch {
	case e.Number != nil:
		return fmt.Sprint(*e.Number)
	case e.Tag != nil:
		var fs []field
		if e.Parts != nil {
			fs = *e.Parts
		}
		return w.fields(choiceStruct(e.Type, *e.Tag), fs)
	case e.Parts != nil:
		return w.fields(e.Type, *e.Parts)
	case e.Ref != nil:
		return goName(*e.Ref)
	case e.Part != nil:
		return w.expr(*e.Of) + "." + fieldName(*e.Part)
	default:
		left := w.expr(*e.Left)
		if e.Left.Number != nil {
			left = e.Left.Type + "(" + left + ")"
		}
		return left + "." + method(*e.Call) + "(" + w.expr(*e.Right) + ")"
	}
}

func structOf(parts []partType) string {
	fs := make([]string, len(parts))
	for i, p := range parts {
		fs[i] = fieldName(p.Name) + " " + p.Type
	}
	return "struct{ " + strings.Join(fs, "; ") + " }"
}

func (w writer) typeDecl(t typeDecl) string {
	switch {
	case t.Stored != nil:
		return "type " + t.Name + " int32"
	case t.Choices != nil:
		marker := "is" + t.Name
		lines := []string{"type " + t.Name + " interface{ " + marker + "() }"}
		for _, c := range t.Choices {
			s := choiceStruct(t.Name, c.Tag)
			lines = append(lines, "type "+s+" "+structOf(c.Parts), "func ("+s+") "+marker+"() {}")
		}
		return strings.Join(lines, "\n")
	default:
		return "type " + t.Name + " " + structOf(t.Parts)
	}
}

// param is an operation's parameter: `_` stays `_`, which Go allows twice.
func param(name string) string {
	if name == "_" {
		return "_"
	}
	return goName(name)
}

func (w writer) operation(o operation) string {
	if o.Primitive {
		return fmt.Sprintf("func (a %s) %s(b %s) %s { return a %s b }", o.Type, method(o.Op), o.Type, o.Type, o.Op)
	}
	return fmt.Sprintf("func (%s %s) %s(%s %s) %s {\n\treturn %s\n}",
		param(o.Left), o.Type, method(o.Op), param(o.Right), o.Type, o.Type, w.expr(*o.Body))
}

// show writes, for test mode, each value as the reference prints it: 3,
// (x = 0, y = 0), circle(radius = 5), dot.
func (w writer) show(types []typeDecl) string {
	lines := []string{"func show(value any) string {", "\tswitch v := value.(type) {"}
	parts := func(prefix string, ps []partType) string {
		if len(ps) == 0 {
			return `"` + prefix + `"`
		}
		text := `"` + prefix + `(`
		for i, p := range ps {
			if i > 0 {
				text += `", `
			}
			text += p.Name + ` = " + show(v.` + fieldName(p.Name) + `) + `
		}
		return text + `")"`
	}
	for _, t := range types {
		switch {
		case t.Stored != nil:
			lines = append(lines, "\tcase "+t.Name+":", "\t\treturn fmt.Sprint(int32(v))")
		case t.Choices != nil:
			for _, c := range t.Choices {
				lines = append(lines, "\tcase "+choiceStruct(t.Name, c.Tag)+":", "\t\treturn "+parts(c.Tag, c.Parts))
			}
		default:
			lines = append(lines, "\tcase "+t.Name+":", "\t\treturn "+parts("", t.Parts))
		}
	}
	lines = append(lines, "\t}", `	panic(fmt.Sprintf("no way to show %T", value))`, "}")
	return strings.Join(lines, "\n")
}

// Generate writes the Go program for the IR: test selects the test console.
func Generate(p Program, test bool) (string, error) {
	if p.Version != version {
		return "", fmt.Errorf("IR version %q is not one buttermilk-go reads: it reads %q", p.Version, version)
	}
	if p.Main == nil {
		return "", fmt.Errorf("no `main` to run: add `fn main(): ExitCode { return 0 }`")
	}
	w := writer{types: map[string]typeDecl{}}
	for _, t := range p.Types {
		w.types[t.Name] = t
	}
	var b strings.Builder
	b.WriteString("// Generated by buttermilk-go from " + p.Source + ".\n\npackage main\n\nimport (\n\t\"fmt\"\n\t\"os\"\n)\n\n")
	for _, t := range p.Types {
		b.WriteString(w.typeDecl(t) + "\n\n")
	}
	for _, o := range p.Operations {
		b.WriteString(w.operation(o) + "\n\n")
	}
	for _, v := range p.Values {
		b.WriteString("var " + goName(v.Name) + " " + v.Type + " = " + w.expr(v.Value) + "\n")
	}
	b.WriteString("\ntype Console interface{ Print(value any) }\n\n")
	needs := make([]string, len(p.Main.Needs))
	args := make([]string, len(p.Main.Needs))
	for i, n := range p.Main.Needs {
		needs[i] = strings.ToLower(n) + " " + n
	}
	b.WriteString("func main_(" + strings.Join(needs, ", ") + ") ExitCode {\n")
	for _, s := range p.Main.Steps {
		if s.Let != nil {
			b.WriteString("\tvar " + goName(*s.Let) + " " + s.Type + " = " + w.expr(*s.Value) + "\n")
		} else {
			b.WriteString("\t" + strings.ToLower(s.Service) + "." + exported(s.Operation) + "(" + w.expr(*s.Argument) + ")\n")
		}
	}
	b.WriteString("\treturn " + w.expr(p.Main.ExitCode) + "\n}\n\n" + consoleMarker + "\n\n")
	console := "stdout{}"
	if test {
		console = "testConsole{}"
		b.WriteString("type testConsole struct{}\n\nfunc (testConsole) Print(value any) { fmt.Println(show(value)) }\n\n")
		b.WriteString(w.show(p.Types) + "\n\n")
	} else {
		b.WriteString("type stdout struct{}\n\nfunc (stdout) Print(value any) { fmt.Println(value) }\n\n")
	}
	for i := range args {
		args[i] = console
	}
	b.WriteString("func main() { os.Exit(int(main_(" + strings.Join(args, ", ") + "))) }\n")
	src, err := format.Source([]byte(b.String()))
	if err != nil {
		return "", fmt.Errorf("the Go written does not parse, a bug in buttermilk-go: %v\n%s", err, b.String())
	}
	return string(src), nil
}

func main() {
	test := false
	var paths []string
	for _, a := range os.Args[1:] {
		if a == "--test" {
			test = true
		} else {
			paths = append(paths, a)
		}
	}
	if err := run(test, paths); err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
}

func run(test bool, paths []string) error {
	var data []byte
	var err error
	switch len(paths) {
	case 0:
		data, err = io.ReadAll(os.Stdin)
	case 1:
		data, err = os.ReadFile(paths[0])
	default:
		return fmt.Errorf("usage: buttermilk-go [--test] <file.json>")
	}
	if err != nil {
		return err
	}
	var p Program
	if err := json.Unmarshal(data, &p); err != nil {
		return fmt.Errorf("not an IR file: %v", err)
	}
	src, err := Generate(p, test)
	if err != nil {
		return err
	}
	_, err = os.Stdout.WriteString(src)
	return err
}
