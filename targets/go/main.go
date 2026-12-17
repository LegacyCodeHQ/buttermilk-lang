// buttermilk-go: the Go target (notebook: targets/go).
//
// Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes
// buttermilk.go, a Go program that runs `main`, gives it each contract's
// implementation, ConsoleImpl, and exits with its exit code. An agent writes each
// implementation in a file of its own, which the generator never touches (notebook:
// reference/contracts). Each Buttermilk type keeps its name, every operation is a
// method, and values come in the IR's order, each after what it uses.
//
// Usage: go run ./targets/go <file.json>     (or the IR on standard input)
package main

import (
	"encoding/json"
	"fmt"
	"go/format"
	"io"
	"os"
	"strconv"
	"strings"
)

// The IR version this target reads.
const version = "0.0.0"

type partType struct {
	Name string `json:"name"`
	Type string `json:"type"`
}

type choice struct {
	Tag   string     `json:"tag"`
	Parts []partType `json:"parts"`
}

type typeDecl struct {
	Name     string     `json:"name"`
	Platform *string    `json:"platform"`
	Builtin  bool       `json:"builtin"`
	Stored   *string    `json:"stored"`
	Parts    []partType `json:"parts"`
	Choices  []choice   `json:"choices"`
}

type field struct {
	Name  string `json:"name"`
	Value expr   `json:"value"`
}

// A value: exactly one of number, tag (with parts), parts, ref, part or call.
type expr struct {
	Number *int64   `json:"number"`
	Text   *string  `json:"text"`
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
	Apply  *string  `json:"apply"`
	Args   []expr   `json:"arguments"`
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
	Contract  string  `json:"contract"`
	Operation string  `json:"operation"`
	Arguments []expr  `json:"arguments"`
}

type param struct {
	Name string `json:"name"`
	Type string `json:"type"`
}

type contractOp struct {
	Name    string  `json:"name"`
	Params  []param `json:"params"`
	Returns string  `json:"returns"`
}

type contract struct {
	Name       string       `json:"name"`
	Operations []contractOp `json:"operations"`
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

// function is a function: an entry point, or one with parameters and a body.
type function struct {
	Name        string     `json:"name"`
	Entry       bool       `json:"entry"`
	Params      []partType `json:"params"`
	Result      string     `json:"result"`
	Needs       []string   `json:"needs"`
	Steps       []step     `json:"steps"`
	ReturnValue expr       `json:"returnValue"`
}

// Program is the IR.
type Program struct {
	Version    string      `json:"version"`
	Source     string      `json:"source"`
	Types      []typeDecl  `json:"types"`
	Operations []operation `json:"operations"`
	Contracts  []contract  `json:"contracts"`
	Values     []valueDecl `json:"values"`
	Functions  []function  `json:"functions"`
	// Main is the function `main`, from Functions when it is not given.
	Main *mainDecl `json:"-"`
}

// Names Go does not take for a value, and names the program needs itself.
var reserved = map[string]bool{}

func init() {
	for _, w := range strings.Fields(`break case chan const continue default defer else fallthrough
		for func go goto if import interface map package range return select struct switch type var
		any append bool byte cap clear close complex complex64 complex128 copy delete error false
		float32 float64 imag int int8 int16 int32 int64 iota len make max min new nil panic print
		println real recover rune string true uint uint8 uint16 uint32 uint64 uintptr comparable
		main main_ init fmt os show`) {
		reserved[w] = true
	}
}

// goName is a value's or parameter's name in Go: `_` after a reserved one, or one
// of main_'s parameters, until it is free. Buttermilk names have no `_`, so this
// clashes with nothing.
func (w writer) goName(name string) string {
	for reserved[name] || w.needNames[name] {
		name += "_"
	}
	return name
}

// typ is a type's or contract's name in Go: `_` after one named like an
// implementation, ConsoleImpl, until it is free.
func (w writer) typ(name string) string {
	for w.impls[name] {
		name += "_"
	}
	return name
}

// needName is main_'s parameter for a contract: Console is console.
func needName(contract string) string {
	return strings.ToLower(contract[:1]) + contract[1:]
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
	types     map[string]typeDecl
	needNames map[string]bool
	impls     map[string]bool
}

// choiceStruct is the struct for a choice: `Shape_Circle`. A Buttermilk type name
// has no `_`, so it never clashes with a declared type.
func (w writer) choiceStruct(typ, tag string) string { return w.typ(typ) + "_" + exported(tag) }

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
	case e.Text != nil:
		return strconv.Quote(*e.Text)
	case e.Tag != nil:
		var fs []field
		if e.Parts != nil {
			fs = *e.Parts
		}
		return w.fields(w.choiceStruct(e.Type, *e.Tag), fs)
	case e.Parts != nil:
		return w.fields(w.typ(e.Type), *e.Parts)
	case e.Ref != nil:
		return w.goName(*e.Ref)
	case e.Apply != nil:
		args := make([]string, len(e.Args))
		for i, a := range e.Args {
			args[i] = w.expr(a)
		}
		return w.goName(*e.Apply) + "(" + strings.Join(args, ", ") + ")"
	case e.Part != nil:
		return w.expr(*e.Of) + "." + fieldName(*e.Part)
	default:
		left := w.expr(*e.Left)
		if e.Left.Number != nil {
			left = w.typ(e.Left.Type) + "(" + left + ")"
		}
		return left + "." + method(*e.Call) + "(" + w.expr(*e.Right) + ")"
	}
}

func (w writer) structOf(parts []partType) string {
	fs := make([]string, len(parts))
	for i, p := range parts {
		fs[i] = fieldName(p.Name) + " " + w.typ(p.Type)
	}
	return "struct{ " + strings.Join(fs, "; ") + " }"
}

func (w writer) typeDecl(t typeDecl) string {
	switch {
	case t.Stored != nil && *t.Stored == "string":
		return "type " + w.typ(t.Name) + " string"
	case t.Stored != nil:
		return "type " + w.typ(t.Name) + " int32"
	case t.Choices != nil:
		marker := "is" + w.typ(t.Name)
		lines := []string{"type " + w.typ(t.Name) + " interface{ " + marker + "() }"}
		for _, c := range t.Choices {
			s := w.choiceStruct(t.Name, c.Tag)
			lines = append(lines, "type "+s+" "+w.structOf(c.Parts), "func ("+s+") "+marker+"() {}")
		}
		return strings.Join(lines, "\n")
	default:
		return "type " + w.typ(t.Name) + " " + w.structOf(t.Parts)
	}
}

// param is an operation's parameter: `_` stays `_`, which Go allows twice.
func (w writer) param(name string) string {
	if name == "_" {
		return "_"
	}
	return w.goName(name)
}

// fn is a function that is no entry point: its values, then what it returns.
func (w writer) fn(f function) string {
	params := make([]string, len(f.Params))
	for i, p := range f.Params {
		params[i] = w.goName(p.Name) + " " + w.typ(p.Type)
	}
	lines := []string{"func " + w.goName(f.Name) + "(" + strings.Join(params, ", ") + ") " + w.typ(f.Result) + " {"}
	for _, s := range f.Steps {
		if s.Let != nil {
			lines = append(lines, "\tvar "+w.goName(*s.Let)+" "+w.typ(s.Type)+" = "+w.expr(*s.Value))
		}
	}
	return strings.Join(append(lines, "\treturn "+w.expr(f.ReturnValue), "}"), "\n")
}

func (w writer) operation(o operation) string {
	t := w.typ(o.Type)
	if o.Primitive {
		return fmt.Sprintf("func (a %s) %s(b %s) %s { return a %s b }", t, method(o.Op), t, t, o.Op)
	}
	return fmt.Sprintf("func (%s %s) %s(%s %s) %s {\n\treturn %s\n}",
		w.param(o.Left), t, method(o.Op), w.param(o.Right), t, t, w.expr(*o.Body))
}

// contract is a contract as an interface, its operations exported: `any` is any.
func (w writer) contract(c contract) string {
	lines := []string{"type " + w.typ(c.Name) + " interface {"}
	for _, o := range c.Operations {
		ps := make([]string, len(o.Params))
		for i, p := range o.Params {
			t := "any"
			if p.Type != "any" {
				t = w.typ(p.Type)
			}
			ps[i] = w.goName(p.Name) + " " + t
		}
		lines = append(lines, "\t"+exported(o.Name)+"("+strings.Join(ps, ", ")+")")
	}
	return strings.Join(append(lines, "}"), "\n")
}

// show writes each value as Buttermilk does: 3, (x = 0, y = 0),
// circle(radius = 5), dot. An implementation may use it.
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
		case t.Stored != nil && *t.Stored == "string":
			lines = append(lines, "\tcase "+w.typ(t.Name)+":", "\t\treturn showText(string(v))")
		case t.Stored != nil:
			lines = append(lines, "\tcase "+w.typ(t.Name)+":", "\t\treturn fmt.Sprint(int32(v))")
		case t.Choices != nil:
			for _, c := range t.Choices {
				lines = append(lines, "\tcase "+w.choiceStruct(t.Name, c.Tag)+":", "\t\treturn "+parts(c.Tag, c.Parts))
			}
		default:
			lines = append(lines, "\tcase "+w.typ(t.Name)+":", "\t\treturn "+parts("", t.Parts))
		}
	}
	lines = append(lines, "\t}", `	panic(fmt.Sprintf("no way to show %T", value))`, "}", "",
		"// showText writes text as a literal: a quote, a backslash, a line break and a tab escaped.",
		"func showText(s string) string {",
		`	return "\"" + strings.NewReplacer("\\", "\\\\", "\"", "\\\"", "\n", "\\n", "\t", "\\t").Replace(s) + "\""`,
		"}")
	return strings.Join(lines, "\n")
}

// Generate writes the Go program for the IR.
func Generate(p Program) (string, error) {
	if p.Version != version {
		return "", fmt.Errorf("IR version %q is not one buttermilk-go reads: it reads %q", p.Version, version)
	}
	if p.Main == nil {
		for _, f := range p.Functions {
			if f.Name == "main" && f.Entry {
				p.Main = &mainDecl{Needs: f.Needs, Steps: f.Steps, ExitCode: f.ReturnValue}
			}
		}
	}
	if p.Main == nil {
		return "", fmt.Errorf("no `main` to run: add `entry fn main(): ExitCode { return 0 }`")
	}
	for _, t := range p.Types {
		if t.Platform != nil {
			return "", fmt.Errorf("`%s` is a platform type, which buttermilk-go does not write yet", t.Name)
		}
	}
	for _, f := range p.Functions {
		if f.Entry && f.Name != "main" {
			return "", fmt.Errorf("`%s` is an entry point other than `main`, which buttermilk-go does not write yet", f.Name)
		}
	}
	w := writer{types: map[string]typeDecl{}, needNames: map[string]bool{}, impls: map[string]bool{}}
	for _, t := range p.Types {
		w.types[t.Name] = t
	}
	for _, c := range p.Contracts {
		w.needNames[needName(c.Name)] = true
		w.impls[c.Name+"Impl"] = true
	}
	var b strings.Builder
	b.WriteString("// Generated by buttermilk-go from " + p.Source + ".\n\npackage main\n\nimport (\n\t\"fmt\"\n\t\"os\"\n\t\"strings\"\n)\n\n")
	for _, t := range p.Types {
		b.WriteString(w.typeDecl(t) + "\n\n")
	}
	for _, o := range p.Operations {
		b.WriteString(w.operation(o) + "\n\n")
	}
	for _, c := range p.Contracts {
		b.WriteString(w.contract(c) + "\n\n")
	}
	for _, f := range p.Functions {
		if !f.Entry {
			b.WriteString(w.fn(f) + "\n\n")
		}
	}
	for _, v := range p.Values {
		b.WriteString("var " + w.goName(v.Name) + " " + w.typ(v.Type) + " = " + w.expr(v.Value) + "\n")
	}
	needs := make([]string, len(p.Main.Needs))
	impls := make([]string, len(p.Main.Needs))
	for i, n := range p.Main.Needs {
		needs[i] = needName(n) + " " + w.typ(n)
		impls[i] = w.typ(n) + "Impl{}"
	}
	b.WriteString("\nfunc main_(" + strings.Join(needs, ", ") + ") ExitCode {\n")
	for _, s := range p.Main.Steps {
		if s.Let != nil {
			b.WriteString("\tvar " + w.goName(*s.Let) + " " + w.typ(s.Type) + " = " + w.expr(*s.Value) + "\n")
		} else {
			args := make([]string, len(s.Arguments))
			for i, a := range s.Arguments {
				args[i] = w.expr(a)
			}
			b.WriteString("\t" + needName(s.Contract) + "." + exported(s.Operation) + "(" + strings.Join(args, ", ") + ")\n")
		}
	}
	b.WriteString("\treturn " + w.expr(p.Main.ExitCode) + "\n}\n\n")
	b.WriteString("func main() { os.Exit(int(main_(" + strings.Join(impls, ", ") + "))) }\n\n")
	b.WriteString(w.show(p.Types) + "\n")
	src, err := format.Source([]byte(b.String()))
	if err != nil {
		return "", fmt.Errorf("the Go written does not parse, a bug in buttermilk-go: %v\n%s", err, b.String())
	}
	return string(src), nil
}

func main() {
	if err := run(os.Args[1:]); err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
}

func run(paths []string) error {
	var data []byte
	var err error
	switch len(paths) {
	case 0:
		data, err = io.ReadAll(os.Stdin)
	case 1:
		data, err = os.ReadFile(paths[0])
	default:
		return fmt.Errorf("usage: buttermilk-go <file.json>")
	}
	if err != nil {
		return err
	}
	var p Program
	if err := json.Unmarshal(data, &p); err != nil {
		return fmt.Errorf("not an IR file: %v", err)
	}
	src, err := Generate(p)
	if err != nil {
		return err
	}
	_, err = os.Stdout.WriteString(src)
	return err
}
