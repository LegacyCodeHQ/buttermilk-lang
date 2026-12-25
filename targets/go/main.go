// buttermilk-go: the Go target (notebook: targets/go).
//
// Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes a
// program into two folders (notebook: targets, Generated and agent code):
// generated/buttermilk.go, package generated, everything written in Buttermilk,
// rewritten on every run; tests/, package main, a recorder for each contract and
// a runner for each test, rewritten on every run; and agent/, package
// main, a placeholder for each
// contract's implementation and each entry point's wiring, written only when
// missing. Each Buttermilk type keeps its name, every operation is a method, and
// values come in the IR's order, each after what it uses.
//
// Usage: go run ./targets/go <file.json> <directory>
package main

import (
	"encoding/json"
	"fmt"
	"go/format"
	"maps"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"regexp"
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
	File     string     `json:"file"`
	Platform *string    `json:"platform"`
	Builtin  bool       `json:"builtin"`
	Range    *string    `json:"range"`
	Stored   *string    `json:"stored"`
	Parts    []partType `json:"parts"`
	Choices  []choice   `json:"choices"`
	// List is a list type's item type (notebook: reference/lists).
	List     *string `json:"list"`
	Set      bool    `json:"set"`
	Map      bool    `json:"map"`
	NonEmpty bool    `json:"nonEmpty"`
	// Limits is a type's range: its first value and the value after its last.
	Limits *limits `json:"limits"`
}

type limits struct {
	From  string `json:"from"`
	Until string `json:"until"`
}

type field struct {
	Name  string `json:"name"`
	Value expr   `json:"value"`
}

// A value: exactly one of number, tag (with parts), parts, ref, part or call.
type expr struct {
	Number *int64   `json:"number"`
	Double *uint64  `json:"double,string"`
	Long   *int64   `json:"long,string"`
	Text   *string  `json:"text"`
	Tag    *string  `json:"tag"`
	Parts  *[]field `json:"parts"`
	Ref    *string  `json:"ref"`
	Kind   string   `json:"kind"`
	Part   *string  `json:"part"`
	Of     *expr    `json:"of"`
	Call   *string  `json:"call"`
	Range  *string  `json:"range"`
	Start  *expr    `json:"start"`
	End    *expr    `json:"end"`
	At     struct {
		Line   int
		Column int
	} `json:"at"`
	Compare *string `json:"compare"`
	Left    *expr   `json:"left"`
	Right   *expr   `json:"right"`
	Type    string  `json:"type"`
	Apply   *string `json:"apply"`
	List    *[]expr `json:"list"`
	Append  *expr   `json:"append"`
	Item    *expr   `json:"item"`
	Args    []expr  `json:"arguments"`
	Convert *expr   `json:"convert"`
}

type operation struct {
	Type      string `json:"type"`
	File      string `json:"file"`
	Op        string `json:"op"`
	Primitive bool   `json:"primitive"`
	Left      string `json:"left"`
	Right     string `json:"right"`
	Body      *expr  `json:"body"`
}

type stepPosition struct {
	Line int `json:"line"`
}

type step struct {
	Let         *string `json:"let"`
	Type        string  `json:"type"`
	Value       *expr   `json:"value"`
	Contract    string  `json:"contract"`
	Operation   string  `json:"operation"`
	Arguments   []expr  `json:"arguments"`
	Match       *expr   `json:"match"`
	Arms        []arm   `json:"arms"`
	For         *expr   `json:"for"`
	Item        string  `json:"item"`
	Accumulator string  `json:"accumulator"`
	Initial     *expr   `json:"initial"`
	Steps       []step  `json:"steps"`
	Result      *expr   `json:"result"`
	// Returns is what a test's answer gives its call.
	Returns *expr `json:"returns"`

	At *stepPosition `json:"at"`
}

type arm struct {
	Tag    string `json:"tag"`
	Steps  []step `json:"steps"`
	Result expr   `json:"result"`
}

type param struct {
	Name string `json:"name"`
	Type string `json:"type"`
}

type contractOp struct {
	Name    string  `json:"name"`
	Params  []param `json:"params"`
	Returns string  `json:"returns"`
	// Promises is what the operation promises once it has run, read through its
	// platform's queries (notebook: reference/promises), as the IR writes it.
	Promises []promise `json:"promises"`
	// Assumes is what it assumes of the world, which a reviewer verifies.
	Assumes []string `json:"assumes"`
}

// promise is what a promise says: a comparison of two terms, or two promises
// joined by `and` or `or`.
type promise struct {
	Compare string       `json:"compare,omitempty"`
	Left    *promiseTerm `json:"left,omitempty"`
	Right   *promiseTerm `json:"right,omitempty"`
	And     []promise    `json:"and,omitempty"`
	Or      []promise    `json:"or,omitempty"`
}

// promiseTerm is a value a promise reads: a parameter and its parts, a query and
// its arguments, a tag of a type with its parts, a number or text.
type promiseTerm struct {
	Param     *string         `json:"param,omitempty"`
	Query     *string         `json:"query,omitempty"`
	Arguments []promiseTerm   `json:"arguments,omitempty"`
	Tag       *string         `json:"tag,omitempty"`
	Type      string          `json:"type,omitempty"`
	Parts     json.RawMessage `json:"parts,omitempty"`
	Number    *string         `json:"number,omitempty"`
	Text      *string         `json:"text,omitempty"`
}

// termText writes a term as Buttermilk does.
func termText(t promiseTerm) string {
	switch {
	case t.Param != nil:
		var parts []string
		_ = json.Unmarshal(t.Parts, &parts)
		return strings.Join(append([]string{*t.Param}, parts...), ".")
	case t.Query != nil:
		args := make([]string, len(t.Arguments))
		for i, a := range t.Arguments {
			args[i] = termText(a)
		}
		return *t.Query + "(" + strings.Join(args, ", ") + ")"
	case t.Tag != nil:
		var parts []struct {
			Name  string      `json:"name"`
			Value promiseTerm `json:"value"`
		}
		_ = json.Unmarshal(t.Parts, &parts)
		if len(parts) == 0 {
			return *t.Tag
		}
		ps := make([]string, len(parts))
		for i, p := range parts {
			ps[i] = p.Name + " = " + termText(p.Value)
		}
		return *t.Tag + "(" + strings.Join(ps, ", ") + ")"
	case t.Number != nil:
		return *t.Number
	case t.Text != nil:
		return strconv.Quote(*t.Text)
	}
	return ""
}

// promiseText writes a promise as Buttermilk does.
func promiseText(p promise) string {
	switch {
	case len(p.And) == 2:
		return promiseText(p.And[0]) + " and " + promiseText(p.And[1])
	case len(p.Or) == 2:
		return promiseText(p.Or[0]) + " or " + promiseText(p.Or[1])
	case p.Left != nil && p.Right != nil:
		return termText(*p.Left) + " " + p.Compare + " " + termText(*p.Right)
	}
	return ""
}

// promisesComment is what an operation promises and assumes, as comment lines for
// its implementation.
func promisesComment(o contractOp, indent string) string {
	var lines []string
	for _, p := range o.Promises {
		lines = append(lines, indent+"// Promises: once it has run, "+promiseText(p)+". Its tests check this.")
	}
	for _, a := range o.Assumes {
		lines = append(lines, indent+"// Assumes: "+a+". Nothing can check this; a reviewer reads the implementation for it.")
	}
	if len(lines) == 0 {
		return ""
	}
	return strings.Join(lines, "\n") + "\n"
}

// promiseDepth is how long a sequence of earlier calls the promises' tests try, and
// promiseTrials how many trials each promise gets at most.
const (
	promiseDepth  = 2
	promiseTrials = 20000
)

// samples is sample values of a type, as Go expressions: each choice, a few of each
// other type.
func (w writer) samples(p Program, typ string, depth int) []string {
	if depth > 3 {
		return nil
	}
	var t *typeDecl
	for i := range p.Types {
		if p.Types[i].Name == typ {
			t = &p.Types[i]
		}
	}
	combos := func(parts []partType) [][]string {
		acc := [][]string{{}}
		for _, part := range parts {
			values := w.samples(p, part.Type, depth+1)
			if len(values) > 2 {
				values = values[:2]
			}
			var next [][]string
			for _, a := range acc {
				for _, v := range values {
					next = append(next, append(append([]string{}, a...), fieldName(part.Name)+": "+v))
				}
			}
			if len(next) > 4 {
				next = next[:4]
			}
			acc = next
		}
		return acc
	}
	if t == nil {
		switch typ {
		case "string":
			return []string{`"a"`, `"b"`}
		case "int", "long":
			return []string{"0", "1"}
		}
		return nil
	}
	name := w.pkg + w.typ(typ)
	var out []string
	switch {
	case len(t.Choices) > 0:
		for _, c := range t.Choices {
			for _, fs := range combos(c.Parts) {
				out = append(out, w.choiceStruct(typ, c.Tag)+"{"+strings.Join(fs, ", ")+"}")
			}
		}
	case t.Parts != nil:
		for _, fs := range combos(t.Parts) {
			out = append(out, name+"{"+strings.Join(fs, ", ")+"}")
		}
	case t.List != nil:
		out = append(out, name+"{}")
		if items := w.samples(p, *t.List, depth+1); len(items) > 0 {
			out = append(out, name+"{"+items[0]+"}")
		}
	case t.Stored != nil:
		if t.Limits != nil {
			from, _ := new(big.Int).SetString(t.Limits.From, 10)
			until, _ := new(big.Int).SetString(t.Limits.Until, 10)
			out = append(out, name+"("+from.String()+")")
			if next := new(big.Int).Add(from, big.NewInt(1)); next.Cmp(until) < 0 {
				out = append(out, name+"("+next.String()+")")
			}
		} else {
			for _, v := range w.samples(p, *t.Stored, depth+1) {
				out = append(out, name+"("+v+")")
			}
		}
	}
	return out
}

// argumentSets is every combination of sample arguments for an operation's
// parameters, at most eight.
func (w writer) argumentSets(p Program, params []param) [][]string {
	acc := [][]string{{}}
	for _, q := range params {
		values := []string{"0"}
		if q.Type != "any" {
			values = w.samples(p, q.Type, 0)
		}
		var next [][]string
		for _, a := range acc {
			for _, v := range values {
				next = append(next, append(append([]string{}, a...), v))
			}
		}
		if len(next) > 8 {
			next = next[:8]
		}
		acc = next
	}
	return acc
}

// termCode is a term of a promise as Go, reading the operation's arguments and
// asking the implementation's queries.
func (w writer) termCode(t promiseTerm) string {
	switch {
	case t.Param != nil:
		var parts []string
		_ = json.Unmarshal(t.Parts, &parts)
		code := w.goName(*t.Param)
		for _, part := range parts {
			code += "." + fieldName(part)
		}
		return code
	case t.Query != nil:
		args := make([]string, len(t.Arguments))
		for i, a := range t.Arguments {
			args[i] = w.termCode(a)
		}
		return "ask(&seen, \"" + *t.Query + "\", []any{" + strings.Join(args, ", ") + "}, func() any { return impl." +
			exported(*t.Query) + "(" + strings.Join(args, ", ") + ") })"
	case t.Tag != nil:
		var parts []struct {
			Name  string      `json:"name"`
			Value promiseTerm `json:"value"`
		}
		_ = json.Unmarshal(t.Parts, &parts)
		fs := make([]string, len(parts))
		for i, part := range parts {
			fs[i] = fieldName(part.Name) + ": " + w.termCode(part.Value)
		}
		return w.choiceStruct(t.Type, *t.Tag) + "{" + strings.Join(fs, ", ") + "}"
	case t.Number != nil:
		return *t.Number
	case t.Text != nil:
		return strconv.Quote(*t.Text)
	}
	return "nil"
}

// conditionCode is a promise as a Go condition.
func (w writer) conditionCode(c promise) string {
	switch {
	case len(c.And) == 2:
		return "(" + w.conditionCode(c.And[0]) + " && " + w.conditionCode(c.And[1]) + ")"
	case len(c.Or) == 2:
		return "(" + w.conditionCode(c.Or[0]) + " || " + w.conditionCode(c.Or[1]) + ")"
	}
	l, r := w.termCode(*c.Left), w.termCode(*c.Right)
	switch c.Compare {
	case "==":
		return "same(" + l + ", " + r + ")"
	case "!=":
		return "!same(" + l + ", " + r + ")"
	}
	return "(num(" + l + ") " + c.Compare + " num(" + r + "))"
}

// PromiseTests is agent/promises_test.go: each promise of each platform's
// operation, checked against the agent's implementation (notebook:
// reference/promises), rewritten on every run. For each promise it tries every
// sequence of earlier calls to the platform, shortest first, then the operation with
// each sample of its arguments, and reads the promise through the queries; the first
// sequence that breaks it is the shortest, and is reported, blaming the
// implementation. "" when nothing promises anything.
func PromiseTests(p Program, module string) string {
	w := writer{types: map[string]typeDecl{}, needNames: map[string]bool{}, impls: map[string]bool{},
		pkg: "generated.", contracts: map[string]bool{}}
	for _, t := range p.Types {
		w.types[t.Name] = t
	}
	for _, c := range p.Contracts {
		w.impls[c.Name+"Impl"] = true
		w.contracts[c.Name] = true
	}
	w.impls["Show"] = true
	var blocks []string
	for _, c := range p.Contracts {
		var promised []string
		var steps []string
		iface := "generated." + w.typ(c.Name)
		for _, o := range c.Operations {
			for _, args := range w.argumentSets(p, o.Params) {
				shown := make([]string, len(args))
				for i, a := range args {
					shown[i] = "generated.Show(" + a + ")"
				}
				steps = append(steps, "\t\t{text: \""+o.Name+"(\" + strings.Join([]string{"+strings.Join(shown, ", ")+"}, \", \") + \")\", "+
					"run: func(impl "+iface+") { impl."+exported(o.Name)+"("+strings.Join(args, ", ")+") }},")
			}
			for _, pr := range o.Promises {
				var targets []string
				for _, args := range w.argumentSets(p, o.Params) {
					shown := make([]string, len(args))
					binds := ""
					for i, a := range args {
						shown[i] = "generated.Show(" + a + ")"
						binds += w.goName(o.Params[i].Name) + " := " + a + "; _ = " + w.goName(o.Params[i].Name) + "; "
					}
					targets = append(targets, "\t\t\t\t{text: \""+o.Name+"(\" + strings.Join([]string{"+strings.Join(shown, ", ")+"}, \", \") + \")\", "+
						"run: func(impl "+iface+") { impl."+exported(o.Name)+"("+strings.Join(args, ", ")+") }, "+
						"holds: func(impl "+iface+", seen *[]string) bool { "+binds+"return "+strings.ReplaceAll(w.conditionCode(pr), "&seen", "seen")+" }},")
				}
				if len(targets) == 0 {
					continue
				}
				promised = append(promised, "\t\t{operation: \""+o.Name+"\", method: \""+exported(o.Name)+"\", promise: "+strconv.Quote(promiseText(pr))+", targets: []target["+iface+"]{\n"+
					strings.Join(targets, "\n")+"\n\t\t\t}},")
			}
		}
		if len(promised) == 0 {
			continue
		}
		blocks = append(blocks, "\tbroken += check(\""+c.Name+"\", \"agent/"+implFile(c.Name)+"\", \""+w.typ(c.Name)+"Impl\", "+
			"func() "+iface+" { return new"+w.typ(c.Name)+"Impl() }, []step["+iface+"]{\n"+strings.Join(steps, "\n")+"\n\t}, []promised["+iface+"]{\n"+
			strings.Join(promised, "\n")+"\n\t}, &checked)")
	}
	if len(blocks) == 0 {
		return ""
	}
	return "// Generated by buttermilk-go from " + p.Source + ". Rewritten on every run: do not edit.\n" +
		"// Checks what each platform's operation promises against the implementation in\n" +
		"// this folder (notebook: reference/promises): go test ./agent. It runs the\n" +
		"// implementation itself.\n\npackage main\n\nimport (\n\t\"fmt\"\n\t\"strconv\"\n\t\"strings\"\n\t\"testing\"\n\n\t\"" + module + "/generated\"\n)\n\n" +
		`type step[I any] struct {
	text string
	run  func(impl I)
}

type target[I any] struct {
	text  string
	run   func(impl I)
	holds func(impl I, seen *[]string) bool
}

type promised[I any] struct {
	operation, method, promise string
	targets                    []target[I]
}

func same(a, b any) bool { return generated.Show(a) == generated.Show(b) }

func num(v any) float64 {
	f, _ := strconv.ParseFloat(generated.Show(v), 64)
	return f
}

// ask asks a query, noting what it answered.
func ask(seen *[]string, query string, args []any, answer func() any) any {
	value := answer()
	shown := make([]string, len(args))
	for i, a := range args {
		shown[i] = generated.Show(a)
	}
	*seen = append(*seen, query+"("+strings.Join(shown, ", ")+") -> "+generated.Show(value))
	return value
}

// sequences is every sequence of steps of each length up to depth, shortest first.
func sequences[T any](steps []T, depth int) [][]T {
	all := [][]T{}
	level := [][]T{{}}
	for length := 0; length <= depth; length++ {
		all = append(all, level...)
		var next [][]T
		for _, s := range level {
			for _, st := range steps {
				next = append(next, append(append([]T{}, s...), st))
			}
		}
		level = next
	}
	return all
}

// attempt runs one sequence and the operation, then reads the promise: "" when it
// holds, else what went wrong.
func attempt[I any](make func() I, before []step[I], t target[I], seen *[]string) (failure string) {
	defer func() {
		if r := recover(); r != nil {
			failure = fmt.Sprint("the implementation panicked: ", r)
		}
	}()
	impl := make()
	for _, s := range before {
		s.run(impl)
	}
	t.run(impl)
	if !t.holds(impl, seen) {
		return "it does not hold"
	}
	return ""
}

func check[I any](platform, file, impl string, make func() I, steps []step[I], promises []promised[I], checked *int) int {
	broken := 0
	for _, p := range promises {
		trials := 0
	search:
		for _, before := range sequences(steps, ` + strconv.Itoa(promiseDepth) + `) {
			for _, t := range p.targets {
				if trials >= ` + strconv.Itoa(promiseTrials) + ` {
					break search
				}
				trials++
				seen := []string{}
				if failure := attempt(make, before, t, &seen); failure != "" {
					broken++
					lines := []string{
						"PromiseBroken: " + platform + "." + p.operation + " broke its promise",
						"  promise: once it has run, " + p.promise,
						"  blaming: the implementation, " + file + " (" + impl + "." + p.method + ")",
						"  calls:",
					}
					for i, s := range before {
						lines = append(lines, fmt.Sprintf("    %d. %s", i+1, s.text))
					}
					lines = append(lines, fmt.Sprintf("    %d. %s", len(before)+1, t.text))
					if len(seen) > 0 {
						lines = append(lines, "  then:")
						for _, s := range seen {
							lines = append(lines, "    "+s)
						}
					}
					lines = append(lines, "  so: "+failure, "  (assuming the promise is right; if it cannot be kept, tell whoever wrote it)")
					fmt.Println(strings.Join(lines, "\n"))
					break search
				}
			}
		}
		*checked++
	}
	return broken
}

func TestPromises(t *testing.T) {
	broken, checked := 0, 0
` + strings.Join(blocks, "\n") + `
	if broken > 0 {
		t.FailNow()
	}
	fmt.Printf("every promise holds: %d checked\n", checked)
}
`
}

// ReviewFile is review.md: each operation's assumptions, which nothing can check,
// with the file and method of the agent's implementation a reviewer reads; "" when
// no operation assumes anything.
func ReviewFile(p Program) string {
	var items []string
	for _, c := range p.Contracts {
		for _, o := range c.Operations {
			for _, a := range o.Assumes {
				items = append(items, "## "+c.Name+"."+o.Name+"\n\n- read: `agent/"+implFile(c.Name)+"`, method `"+
					exported(o.Name)+"` of `"+c.Name+"Impl`\n- check that it holds: "+a+"\n")
			}
		}
	}
	if len(items) == 0 {
		return ""
	}
	return "# Review\n\nWritten by buttermilk-go from " + p.Source + " on every run. Each item is an assumption of a " +
		"platform's operation that nothing can check: read the implementation it names and confirm it holds. " +
		"Everything else is checked by the verifier, the promises' tests or the tests' snapshots.\n\n" + strings.Join(items, "\n")
}

type contract struct {
	Name       string       `json:"name"`
	File       string       `json:"file"`
	Operations []contractOp `json:"operations"`
}

type valueDecl struct {
	Name  string `json:"name"`
	File  string `json:"file"`
	Type  string `json:"type"`
	Value expr   `json:"value"`
}

// function is a function: an entry point, or one with parameters and a body.
type function struct {
	Name  string `json:"name"`
	Entry bool   `json:"entry"`
	At    struct {
		Line int `json:"line"`
	} `json:"at"`
	Params      []partType `json:"params"`
	Result      string     `json:"result"`
	Needs       []string   `json:"needs"`
	Steps       []step     `json:"steps"`
	ReturnValue expr       `json:"returnValue"`
	Method      bool       `json:"method"`
	File        string     `json:"file"`
}

// methodName is a type's function, `Money.doubled`, as a Go method of its type:
// `Doubled`. One named like an operation's method, `Plus` or `Minus`, gets `_`.
func methodName(name string) string {
	m := exported(name[strings.Index(name, ".")+1:])
	if m == "Plus" || m == "Minus" || m == "Divide" {
		return m + "_"
	}
	return m
}

// test is a test: its values, then its call to an entry point.
type test struct {
	Name  string `json:"name"`
	Steps []step `json:"steps"`
	Call  expr   `json:"call"`
}

// Program is the IR.
type Program struct {
	Version string `json:"version"`
	Source  string `json:"source"`
	Files   []struct {
		Name string `json:"name"`
	} `json:"files"`
	Types      []typeDecl  `json:"types"`
	Operations []operation `json:"operations"`
	Contracts  []contract  `json:"contracts"`
	Values     []valueDecl `json:"values"`
	Functions  []function  `json:"functions"`
	Tests      []test      `json:"tests"`
}

// Names Go does not take for a value, and names the program needs itself.
var reserved = map[string]bool{}

func init() {
	for _, w := range strings.Fields(`break case chan const continue default defer else fallthrough
		for func go goto if import interface map package range return select struct switch type var
		any append bool byte cap clear close complex complex64 complex128 copy delete error false
		float32 float64 imag int int8 int16 int32 int64 iota len make max min new nil panic print
		println real recover rune string true uint uint8 uint16 uint32 uint64 uintptr comparable
		main init fmt strings show os generated record tests answers`) {
		reserved[w] = true
	}
}

// goName is a value's or parameter's name in Go: `_` after a reserved one, or one
// of an entry point's contracts, until it is free. Buttermilk names have no `_`, so this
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
	switch name {
	case "int":
		return "int32"
	case "long":
		return "int64"
	}
	for w.impls[name] {
		name += "_"
	}
	return name
}

// exportName is a top-level value's or function's name, exported so that tests/
// and agent/ can use it: `one` is `One`. One that a type, contract, entry point,
// implementation or Show already takes gets `_` after it, until it is free.
func (w writer) exportName(name string) string {
	n := exported(name)
	for {
		_, isType := w.types[n]
		if !isType && !w.impls[n] && !w.contracts[n] {
			return n
		}
		n += "_"
	}
}

// needName is an entry point's parameter for a contract: Console is console.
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
	switch op {
	case "+":
		return "Plus"
	case "/":
		return "Divide"
	case "*":
		return "Times"
	default:
		return "Minus"
	}
}

type writer struct {
	types     map[string]typeDecl
	needNames map[string]bool
	impls     map[string]bool
	// pkg is what names from generated/ start with: empty inside it, `generated.` in tests/.
	pkg string
	// contracts are the contracts' names, which an exported value or function must not take.
	contracts   map[string]bool
	refinements map[reference]string
	// guarded are the types whose values hold, at any depth, a value of a type with a range.
	guarded map[string]bool
}

type reference struct {
	kind string
	name string
}

// choiceStruct is the struct for a choice: `Shape_Circle`. A Buttermilk type name
// has no `_`, so it never clashes with a declared type.
func (w writer) choiceStruct(typ, tag string) string { return w.pkg + w.typ(typ) + "_" + exported(tag) }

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
	case e.Double != nil:
		return w.pkg + w.typ(e.Type) + "(math.Float64frombits(" + fmt.Sprint(*e.Double) + "))"
	case e.Long != nil:
		return fmt.Sprint(*e.Long)
	case e.Text != nil:
		return strconv.Quote(*e.Text)
	case e.Tag != nil:
		var fs []field
		if e.Parts != nil {
			fs = *e.Parts
		}
		return w.fields(w.choiceStruct(e.Type, *e.Tag), fs)
	case e.Parts != nil:
		return w.fields(w.pkg+w.typ(e.Type), *e.Parts)
	case e.Ref != nil:
		if refined, ok := w.refinements[reference{e.Kind, *e.Ref}]; ok {
			return refined
		}
		if e.Kind == "value" {
			return w.pkg + w.exportName(*e.Ref)
		}
		return w.goName(*e.Ref)
	case e.Apply != nil:
		args := make([]string, len(e.Args))
		for i, a := range e.Args {
			args[i] = w.expr(a)
		}
		if strings.Contains(*e.Apply, ".") {
			return args[0] + "." + methodName(*e.Apply) + "(" + strings.Join(args[1:], ", ") + ")"
		}
		return w.pkg + w.exportName(*e.Apply) + "(" + strings.Join(args, ", ") + ")"
	case e.Part != nil:
		if *e.Part == "#list length" {
			return w.pkg + w.typ(e.Type) + "(len(" + w.expr(*e.Of) + "))"
		}
		if t, ok := w.types[e.Of.Type]; ok && t.List != nil {
			return w.expr(*e.Of) + "[0]"
		}
		return w.expr(*e.Of) + "." + fieldName(*e.Part)
	case e.List != nil:
		items := make([]string, len(*e.List))
		for i, item := range *e.List {
			items[i] = w.expr(item)
		}
		return w.pkg + w.typ(e.Type) + "{" + strings.Join(items, ", ") + "}"
	case e.Append != nil:
		return fmt.Sprintf("%sBmAppend_(%s, %s)", w.pkg, w.expr(*e.Append), w.expr(*e.Item))
	case e.Range != nil:
		item := w.pkg + w.typ(e.Start.Type)
		typeName := w.pkg + w.typ(e.Type)
		return fmt.Sprintf("%sBmRange_(%s, %s, %d, %d, func(start, end %s) %s { return %s{Start: start, End: end} })",
			w.pkg, w.expr(*e.Start), w.expr(*e.End), e.At.Line, e.At.Column, item, typeName, typeName)
	case e.Compare != nil:
		typeName := w.pkg + w.typ(e.Type)
		test := w.expr(*e.Left) + " " + *e.Compare + " " + w.expr(*e.Right)
		if t, ok := w.types[e.Left.Type]; ok && t.List != nil {
			test = "len(" + w.expr(*e.Left) + ") == 0 && len(" + w.expr(*e.Right) + ") == 0"
		}
		return "func() " + typeName + " { if " + test + " { return " + w.choiceStruct(e.Type, "holds") +
			"{} }; return " + w.choiceStruct(e.Type, "fails") + "{} }()"
	case e.Convert != nil:
		if t, ok := w.types[e.Type]; ok && t.List != nil {
			return w.pkg + w.typ(e.Type) + "(" + w.expr(*e.Convert) + ")"
		}
		primitive := "int"
		if t, ok := w.types[e.Type]; ok && t.Stored != nil && *t.Stored == "long" {
			primitive = "long"
		}
		return w.pkg + w.typ(e.Type) + "(" + w.number(*e.Convert, primitive) + ")"
	case isPrimitive(e.Type):
		// Arithmetic on the primitive itself, inside a conversion: Go's int32 and
		// int64 wrap and truncate as Buttermilk's int and long do.
		return "(" + w.number(*e.Left, e.Type) + " " + *e.Call + " " + w.number(*e.Right, e.Type) + ")"
	default:
		left := w.expr(*e.Left)
		if e.Left.Number != nil || e.Left.Long != nil {
			left = w.pkg + w.typ(e.Left.Type) + "(" + left + ")"
		}
		return left + "." + method(*e.Call) + "(" + w.expr(*e.Right) + ")"
	}
}

// isPrimitive is whether a type is a primitive itself, `int` or `long`, as values
// inside a conversion are (notebook: reference/conversions).
func isPrimitive(name string) bool { return name == "int" || name == "long" }

// number is a value as the primitive it is stored as: a value of a named type is
// unwrapped where the primitive is expected.
func (w writer) number(e expr, primitive string) string {
	if isPrimitive(e.Type) {
		return w.expr(e)
	}
	return w.typ(primitive) + "(" + w.expr(e) + ")"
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
	case t.Range != nil:
		return "type " + w.typ(t.Name) + " " + w.structOf(rangeParts(*t.Range))
	case t.List != nil:
		return "type " + w.typ(t.Name) + " []" + w.typ(*t.List)
	case t.Stored != nil && *t.Stored == "string":
		return "type " + w.typ(t.Name) + " string"
	case t.Stored != nil && *t.Stored == "double":
		return "type " + w.typ(t.Name) + " float64"
	case t.Stored != nil && *t.Stored == "long":
		return "type " + w.typ(t.Name) + " int64"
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
	head := "func " + w.exportName(f.Name) + "(" + strings.Join(params, ", ") + ") "
	if f.Method {
		head = "func (" + params[0] + ") " + methodName(f.Name) + "(" + strings.Join(params[1:], ", ") + ") "
	}
	lines := []string{head + w.typ(f.Result) + " {"}
	for _, s := range f.Steps {
		lines = append(lines, w.stepLines(s, "\t")...)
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
		result := ""
		if o.Returns != "unit" {
			result = " " + w.typ(o.Returns)
		}
		lines = append(lines, promisesComment(o, "\t")+"\t"+exported(o.Name)+"("+strings.Join(ps, ", ")+")"+result)
	}
	return strings.Join(append(lines, "}"), "\n")
}

// show writes each value as Buttermilk does: 3, (x = 0, y = 0),
// circle(radius = 5), dot. An implementation may use it.
func rangeParts(item string) []partType {
	return []partType{{Name: "start", Type: item}, {Name: "end", Type: item}}
}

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
		case t.Stored != nil && *t.Stored == "double":
			lines = append(lines, "\tcase "+w.typ(t.Name)+":", "\t\treturn fmt.Sprintf(\"double(\\\"%d\\\")\", math.Float64bits(float64(v)))")
		case t.Stored != nil:
			lines = append(lines, "\tcase "+w.typ(t.Name)+":", "\t\treturn fmt.Sprint(int64(v))")
		case t.Choices != nil:
			for _, c := range t.Choices {
				lines = append(lines, "\tcase "+w.choiceStruct(t.Name, c.Tag)+":", "\t\treturn "+parts(c.Tag, c.Parts))
			}
		case t.Range != nil:
			lines = append(lines, "\tcase "+w.typ(t.Name)+":", "\t\treturn "+parts("", rangeParts(*t.Range)))
		case t.List != nil:
			lines = append(lines, "\tcase "+w.typ(t.Name)+":", "\t\titems := make([]string, len(v))",
				"\t\tfor i, item := range v {", "\t\t\titems[i] = show(item)", "\t\t}",
				`		return "[" + strings.Join(items, ", ") + "]"`)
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
// newWriter is a writer for the IR's program, knowing every type, contract and
// entry point, so that names are told apart across all its files.
func newWriter(p Program) writer {
	w := writer{types: map[string]typeDecl{}, needNames: map[string]bool{}, impls: map[string]bool{}}
	for _, t := range p.Types {
		w.types[t.Name] = t
	}
	w.contracts = map[string]bool{}
	for _, c := range p.Contracts {
		w.needNames[needName(c.Name)] = true
		w.impls[c.Name+"Impl"] = true
		w.contracts[c.Name] = true
	}
	// An entry point, Main, Show and BoundaryError are exported: a type named like one gets `_`.
	w.impls["Show"] = true
	w.impls["BoundaryError"] = true
	w.guarded = findGuarded(p.Types)
	for _, f := range p.Functions {
		if f.Entry {
			w.impls[exported(f.Name)] = true
		}
	}
	return w
}

// section is what the program declares in the files `in` takes: types,
// operations, contracts, functions, values, then entry points.
func (w writer) section(p Program, in func(file string) bool) string {
	var b strings.Builder
	for _, t := range p.Types {
		if in(t.File) {
			b.WriteString(w.typeDecl(t) + "\n\n")
		}
	}
	for _, t := range p.Types {
		if in(t.File) && w.guarded[t.Name] {
			b.WriteString(w.checkDecl(t) + "\n\n")
		}
	}
	for _, o := range p.Operations {
		if in(o.File) && (o.Op == "+" || o.Op == "-" || o.Op == "/" || o.Op == "*") {
			b.WriteString(w.operation(o) + "\n\n")
		}
	}
	for _, c := range p.Contracts {
		if in(c.File) {
			b.WriteString(w.contract(c) + "\n\n")
		}
	}
	for _, f := range p.Functions {
		if in(f.File) && !f.Entry {
			b.WriteString(w.fn(f) + "\n\n")
		}
	}
	for _, v := range p.Values {
		if in(v.File) {
			b.WriteString("var " + w.exportName(v.Name) + " " + w.typ(v.Type) + " = " + w.expr(v.Value) + "\n")
		}
	}
	for _, f := range p.Functions {
		if in(f.File) && f.Entry {
			b.WriteString("\n" + w.entry(f) + "\n")
		}
	}
	return b.String()
}

// rangeHelper checks endpoint order before constructing a range.
func rangeHelper(types []typeDecl) string {
	for _, t := range types {
		if t.Range != nil {
			return `func BmRange_[T ~int32 | ~int64, R any](start, end T, line, column int, makeRange func(T, T) R) R {
	if start > end {
		panic(fmt.Sprintf("line %d, column %d: cannot create range: start %d is greater than end %d", line, column, start, end))
	}
	return makeRange(start, end)
}

`
		}
	}
	return ""
}

// findGuarded finds the types whose values hold, at any depth, a value of a type with a range.
func findGuarded(types []typeDecl) map[string]bool {
	guarded := map[string]bool{}
	declared := map[string]bool{}
	for _, t := range types {
		declared[t.Name] = true
		if t.Limits != nil || t.Set || t.Map {
			guarded[t.Name] = true
		}
	}
	inside := func(t typeDecl) []string {
		var names []string
		for _, q := range t.Parts {
			names = append(names, q.Type)
		}
		for _, c := range t.Choices {
			for _, q := range c.Parts {
				names = append(names, q.Type)
			}
		}
		if t.List != nil {
			names = append(names, *t.List)
		}
		if t.Range != nil {
			names = append(names, *t.Range)
		}
		return names
	}
	for changed := true; changed; {
		changed = false
		for _, t := range types {
			if guarded[t.Name] {
				continue
			}
			for _, n := range inside(t) {
				if guarded[n] && declared[n] {
					guarded[t.Name] = true
					changed = true
					break
				}
			}
		}
	}
	return guarded
}

// checkName is the function that checks a value of a type at the boundary:
// `bmCheck_Minute`. A Buttermilk name has no `_`.
func checkName(typ string) string { return "bmCheck_" + typ }

// boundaryError is the error a value outside its type's range panics with.
const boundaryError = `// BoundaryError is what a value the platform handed in panics with when it is
// outside its type's range: the message says where it came in.
type BoundaryError struct{ Message string }

func (e BoundaryError) Error() string { return e.Message }

`

// checkDecl is a guarded type's check: each value with a range inside it, by the
// path it is at.
func (w writer) checkDecl(t typeDecl) string {
	sub := func(typ, value, where string) []string {
		if w.guarded[typ] {
			return []string{checkName(typ) + "(" + value + ", " + where + ")"}
		}
		return nil
	}
	var body []string
	switch {
	case t.Stored != nil && t.Limits != nil:
		from, _ := new(big.Int).SetString(t.Limits.From, 10)
		until, _ := new(big.Int).SetString(t.Limits.Until, 10)
		lowest, highest := big.NewInt(math.MinInt32), big.NewInt(math.MaxInt32)
		if *t.Stored == "long" {
			lowest, highest = big.NewInt(math.MinInt64), big.NewInt(math.MaxInt64)
		}
		// A comparison that can never fail is left out: its constant may not fit the type.
		var outside []string
		if from.Cmp(lowest) > 0 {
			outside = append(outside, "v < "+t.Limits.From)
		}
		if until.Cmp(highest) <= 0 {
			outside = append(outside, "v >= "+t.Limits.Until)
		}
		if len(outside) > 0 {
			body = []string{"if " + strings.Join(outside, " || ") + " {",
				"	panic(BoundaryError{fmt.Sprintf(\"%s: %d is outside " + t.Name + "'s range " + t.Limits.From + "..<" + t.Limits.Until + "\", where, v)})",
				"}"}
		}
	case t.Parts != nil:
		for _, q := range t.Parts {
			body = append(body, sub(q.Type, "v."+fieldName(q.Name), "where+\"."+q.Name+"\"")...)
		}
	case t.Choices != nil:
		var arms []string
		for _, c := range t.Choices {
			var checks []string
			for _, q := range c.Parts {
				checks = append(checks, sub(q.Type, "c."+fieldName(q.Name), "where+\"."+q.Name+"\"")...)
			}
			if len(checks) > 0 {
				arms = append(arms, "case "+w.choiceStruct(t.Name, c.Tag)+":")
				for _, l := range checks {
					arms = append(arms, "\t"+l)
				}
			}
		}
		if len(arms) > 0 {
			body = append([]string{"switch c := v.(type) {"}, append(arms, "}")...)
		}
	case t.List != nil:
		if t.Map {
			entry := w.types[*t.List]
			keyType := entry.Parts[0].Type
			body = append(body, "seen := make(map["+w.typ(keyType)+"]bool, len(v))", "for _, entry := range v {",
				`if seen[entry.Key] { panic(BoundaryError{where + ": duplicate map key"}) }`, "seen[entry.Key] = true", "}")
		}
		if t.Set {
			if t.NonEmpty {
				body = append(body, `if len(v) == 0 { panic(BoundaryError{where + ": expected a nonempty set"}) }`)
			}
			body = append(body, "seen := make(map["+w.typ(*t.List)+"]bool, len(v))", "for _, item := range v {",
				`if seen[item] { panic(BoundaryError{where + ": duplicate set member"}) }`, "seen[item] = true", "}")
		}
		if t.Limits != nil {
			body = append(body, "length := uint64(len(v))",
				"if length < uint64("+t.Limits.From+") || length >= uint64("+t.Limits.Until+") {",
				"\tpanic(BoundaryError{fmt.Sprintf(\"%s: length %d is outside "+t.Name+"'s range "+t.Limits.From+"..<"+t.Limits.Until+"\", where, length)})", "}")
		}
		if w.guarded[*t.List] {
			body = append(body, "for i, item := range v {",
				"\t"+checkName(*t.List)+"(item, fmt.Sprintf(\"%s[%d]\", where, i))", "}")
		}
	case t.Range != nil:
		body = append(sub(*t.Range, "v.Start", "where+\".start\""), sub(*t.Range, "v.End", "where+\".end\"")...)
	}
	if len(body) == 0 {
		body = []string{"_, _ = v, where"}
	}
	for i, l := range body {
		body[i] = "\t" + l
	}
	return "func " + checkName(t.Name) + "(v " + w.typ(t.Name) + ", where string) {\n" + strings.Join(body, "\n") + "\n}"
}

// appendHelper builds a fresh slice so that no caller can observe changes to the original list.
func appendHelper(operations []operation) string {
	for _, operation := range operations {
		if operation.Op == "append" {
			return `func BmAppend_[L ~[]E, E any](items L, item E) L {
	out := make(L, len(items)+1)
	copy(out, items)
	out[len(items)] = item
	return out
}

`
		}
	}
	return ""
}

// showSection is Show and the range constructor, written from the program's types.
func (w writer) showSection(p Program) string {
	boundary := ""
	if len(w.guarded) > 0 {
		boundary = boundaryError
	}
	return boundary + rangeHelper(p.Types) + appendHelper(p.Operations) + "\n" + w.show(p.Types) + "\n\n" +
		"// Show writes a value as Buttermilk does: (x = 3, y = 7).\nfunc Show(value any) string { return show(value) }\n"
}

// goFile is a file of package generated: its header, the imports its text uses,
// and its text, formatted.
func goFile(from, body string) (string, error) {
	var imports []string
	for _, pkg := range []string{"fmt", "strings", "math"} {
		if strings.Contains(body, pkg+".") {
			imports = append(imports, "\t\""+pkg+"\"")
		}
	}
	head := "// Generated by buttermilk-go from " + from + ". Rewritten on every run: do not edit.\n\npackage generated\n\n"
	if len(imports) > 0 {
		head += "import (\n" + strings.Join(imports, "\n") + "\n)\n\n"
	}
	src, err := format.Source([]byte(head + body))
	if err != nil {
		return "", fmt.Errorf("the Go written does not parse, a bug in buttermilk-go: %v\n%s", err, head+body)
	}
	return string(src), nil
}

// Generate writes the Go program for the IR, all of it in one file.
func Generate(p Program) (string, error) {
	if p.Version != version {
		return "", fmt.Errorf("IR version %q is not one buttermilk-go reads: it reads %q", p.Version, version)
	}
	w := newWriter(p)
	return goFile(p.Source, w.section(p, func(string) bool { return true })+w.showSection(p))
}

// GenerateFiles writes the Go program for the IR as files of package generated: one
// for each of the program's files, `shop.go` for `shop.bm` and `std_lists.go` for
// `std.lists`, and `builtin.go`, with the built-in types and Show.
func GenerateFiles(p Program) ([]File, error) {
	if p.Version != version {
		return nil, fmt.Errorf("IR version %q is not one buttermilk-go reads: it reads %q", p.Version, version)
	}
	if len(p.Files) == 0 {
		src, err := Generate(p)
		return []File{{"buttermilk.go", src}}, err
	}
	w := newWriter(p)
	var files []File
	for _, f := range p.Files {
		name := f.Name
		src, err := goFile(strings.ReplaceAll(name, ".", "/")+".bm", w.section(p, func(file string) bool { return file == name }))
		if err != nil {
			return nil, err
		}
		files = append(files, File{strings.ReplaceAll(name, ".", "_") + ".go", src})
	}
	src, err := goFile(p.Source, w.section(p, func(file string) bool { return file == "" })+w.showSection(p))
	if err != nil {
		return nil, err
	}
	return append(files, File{"builtin.go", src}), nil
}

// stepLines writes a step inside a function or the selected arm of a match.
func (w writer) stepLines(s step, indent string) []string {
	if s.For != nil {
		return w.foldLines(s, indent)
	}
	if s.Match != nil {
		resultType := w.typ(s.Type)
		matched := "_matched_" + w.goName(*s.Let)
		lines := []string{indent + "var " + w.goName(*s.Let) + " " + resultType + " = func() " + resultType + " {",
			indent + "\tswitch " + matched + " := any(" + w.expr(*s.Match) + ").(type) {"}
		child := w
		if s.Match.Ref != nil {
			child.refinements = make(map[reference]string, len(w.refinements)+1)
			maps.Copy(child.refinements, w.refinements)
			child.refinements[reference{s.Match.Kind, *s.Match.Ref}] = matched
		}
		for _, arm := range s.Arms {
			lines = append(lines, indent+"\tcase "+w.choiceStruct(s.Match.Type, arm.Tag)+":", indent+"\t\t_ = "+matched)
			for _, inner := range arm.Steps {
				lines = append(lines, child.stepLines(inner, indent+"\t\t")...)
			}
			lines = append(lines, indent+"\t\treturn "+child.expr(arm.Result))
		}
		return append(lines, indent+"\t}", indent+"\tpanic(\"No arm for the matched tag\")", indent+"}()")
	}
	if s.Value != nil {
		value := w.expr(*s.Value)
		if isPrimitive(s.Type) {
			value = w.number(*s.Value, s.Type)
		}
		name := w.goName(*s.Let)
		lines := []string{indent + "var " + name + " " + w.typ(s.Type) + " = " + value}
		// A synthetic binding can preserve evaluation even when its value is unused.
		if s.At != nil && s.At.Line == 0 {
			lines = append(lines, indent+"_ = "+name)
		}
		return lines
	}
	args := make([]string, len(s.Arguments))
	for i, argument := range s.Arguments {
		args[i] = w.expr(argument)
	}
	call := needName(s.Contract) + "." + exported(s.Operation) + "(" + strings.Join(args, ", ") + ")"
	if s.Let != nil && *s.Let != "_" {
		lines := []string{indent + "var " + w.goName(*s.Let) + " " + w.typ(s.Type) + " = " + call}
		// An answer the platform hands back is checked where it comes in.
		if w.guarded[s.Type] {
			lines = append(lines, indent+checkName(s.Type)+"("+w.goName(*s.Let)+", "+strconv.Quote(s.Contract+"."+s.Operation)+")")
		}
		return lines
	}
	return []string{indent + call}
}

// foldLines keeps mutation in a generated accumulator, with immutable source bindings per iteration.
func (w writer) foldLines(s step, indent string) []string {
	binding := w.goName(*s.Let)
	collection := "_collection_" + binding
	state := "_state_" + binding
	cursor := "_cursor_" + binding
	item := w.goName(s.Item)
	acc := w.goName(s.Accumulator)
	lines := []string{
		indent + "var " + binding + " = func() " + w.typ(s.Type) + " {",
		indent + "\t" + collection + " := " + w.expr(*s.For),
		indent + "\t" + state + " := " + w.expr(*s.Initial),
	}
	if w.types[s.For.Type].Range == nil {
		lines = append(lines, indent+"\tfor _, "+item+" := range "+collection+" {")
	} else {
		lines = append(lines, indent+"\tfor "+cursor+" := "+collection+".Start; "+cursor+" < "+collection+".End; "+cursor+"++ {",
			indent+"\t\t"+item+" := "+cursor)
	}
	lines = append(lines, indent+"\t\t"+acc+" := "+state, indent+"\t\t_ = "+item, indent+"\t\t_ = "+acc)
	for _, inner := range s.Steps {
		lines = append(lines, w.stepLines(inner, indent+"\t\t")...)
	}
	return append(lines, indent+"\t\t"+state+" = "+w.expr(*s.Result), indent+"\t}", indent+"\treturn "+state, indent+"}()")
}

// entry is an entry point, exported: Main, Handle. It takes its contracts, then
// its parameters.
func (w writer) entry(f function) string {
	var params []string
	for _, n := range f.Needs {
		params = append(params, needName(n)+" "+w.typ(n))
	}
	for _, p := range f.Params {
		params = append(params, w.goName(p.Name)+" "+w.typ(p.Type))
	}
	lines := []string{"func " + exported(f.Name) + "(" + strings.Join(params, ", ") + ") " + w.typ(f.Result) + " {"}
	// What the platform hands in is checked before anything else runs.
	for _, p := range f.Params {
		if w.guarded[p.Type] {
			lines = append(lines, "\t"+checkName(p.Type)+"("+w.goName(p.Name)+", "+strconv.Quote(f.Name+": "+p.Name)+")")
		}
	}
	for _, s := range f.Steps {
		lines = append(lines, w.stepLines(s, "\t")...)
	}
	return strings.Join(append(lines, "\treturn "+w.expr(f.ReturnValue), "}"), "\n")
}

// TestRunner is tests/run.go, package main: a recorder for each contract, then a
// runner that runs each test, printing what the reference
// prints (notebook: reference/tests). It names what generated/ declares as
// `generated.Meters`, and each test's values are in a method of their own, so no
// name of the runner meets one of the program's.
func TestRunner(p Program, module string) string {
	w := writer{types: map[string]typeDecl{}, needNames: map[string]bool{}, impls: map[string]bool{},
		pkg: "generated.", contracts: map[string]bool{}}
	for _, t := range p.Types {
		w.types[t.Name] = t
	}
	for _, c := range p.Contracts {
		w.impls[c.Name+"Impl"] = true
		w.contracts[c.Name] = true
	}
	w.impls["Show"] = true
	for _, f := range p.Functions {
		if f.Entry {
			w.impls[exported(f.Name)] = true
		}
	}
	var b strings.Builder
	b.WriteString("func answerKey(call string) string { return strings.ReplaceAll(call, \"double(\\\"9223372036854775808\\\")\", \"double(\\\"0\\\")\") }\n\n")
	for _, c := range p.Contracts {
		b.WriteString("type " + c.Name + "Recorder struct{ answers map[string]any }\n\n")
		for _, o := range c.Operations {
			params := make([]string, len(o.Params))
			shown := make([]string, len(o.Params))
			for i, q := range o.Params {
				t := "any"
				if q.Type != "any" {
					t = "generated." + w.typ(q.Type)
				}
				params[i] = w.goName(q.Name) + " " + t
				shown[i] = "generated.Show(" + w.goName(q.Name) + ")"
			}
			call := "\"" + c.Name + "." + o.Name + "()\""
			if len(shown) > 0 {
				call = "\"" + c.Name + "." + o.Name + "(\" + " + strings.Join(shown, " + \", \" + ") + " + \")\""
			}
			if o.Returns == "unit" {
				b.WriteString("func (" + c.Name + "Recorder) " + exported(o.Name) + "(" + strings.Join(params, ", ") + ") {\n" +
					"\tfmt.Println(\"  \" + " + call + ")\n}\n\n")
			} else {
				t := "generated." + w.typ(o.Returns)
				b.WriteString("func (r " + c.Name + "Recorder) " + exported(o.Name) + "(" + strings.Join(params, ", ") + ") " + t + " {\n" +
					"\tcall := " + call + "\n\tfmt.Println(\"  \" + call)\n" +
					"\tanswer, ok := r.answers[answerKey(call)]\n\tif !ok {\n\t\tpanic(call + \" has no answer\")\n\t}\n" +
					"\treturn answer.(" + t + ")\n}\n\n")
			}
		}
	}
	given := func(needs []string, answers string) []string {
		rs := make([]string, len(needs))
		for i, n := range needs {
			rs[i] = n + "Recorder{" + answers + "}"
		}
		return rs
	}
	// typed is a value of its type, so that Show knows it: `generated.UserId(7)`.
	typed := func(e expr) string {
		if e.Number != nil || e.Long != nil || e.Text != nil {
			return "generated." + w.typ(e.Type) + "(" + w.expr(e) + ")"
		}
		return w.expr(e)
	}
	var methods, runs strings.Builder
	for _, t := range p.Tests {
		if t.Call.Apply == nil {
			continue
		}
		var g *function
		for i := range p.Functions {
			if p.Functions[i].Name == *t.Call.Apply {
				g = &p.Functions[i]
			}
		}
		if g == nil {
			continue
		}
		names := make([]string, len(g.Params))
		types := make([]string, len(g.Params))
		for i, q := range g.Params {
			names[i] = w.goName(q.Name)
			types[i] = "generated." + w.typ(q.Type)
		}
		result := strings.Join(types, ", ")
		if len(types) > 1 {
			result = "(" + result + ")"
		}
		methods.WriteString("func (tests) " + w.goName(t.Name) + "(answers map[string]any) " + result + " {\n")
		for _, st := range t.Steps {
			if st.Value != nil {
				methods.WriteString("\tvar " + w.goName(*st.Let) + " generated." + w.typ(st.Type) + " = " + w.expr(*st.Value) + "\n")
			} else if st.Returns != nil {
				shown := make([]string, len(st.Arguments))
				for i, a := range st.Arguments {
					shown[i] = "generated.Show(" + typed(a) + ")"
				}
				key := "\"" + st.Contract + "." + st.Operation + "()\""
				if len(shown) > 0 {
					key = "\"" + st.Contract + "." + st.Operation + "(\" + " + strings.Join(shown, " + \", \" + ") + " + \")\""
				}
				methods.WriteString("\tanswers[answerKey(" + key + ")] = " + typed(*st.Returns) + "\n")
			}
		}
		args := make([]string, len(t.Call.Args))
		for i, a := range t.Call.Args {
			args[i] = w.expr(a)
		}
		if len(args) > 0 {
			methods.WriteString("\treturn " + strings.Join(args, ", ") + "\n")
		}
		methods.WriteString("}\n\n")
		runs.WriteString("\t{\n\t\tanswers := map[string]any{}\n")
		if len(g.Params) > 0 {
			runs.WriteString("\t\t" + strings.Join(names, ", ") + " := tests{}." + w.goName(t.Name) + "(answers)\n")
		} else {
			runs.WriteString("\t\ttests{}." + w.goName(t.Name) + "(answers)\n")
		}
		runs.WriteString("\t\trecord(" + strconv.Quote(t.Name) + ", " + strconv.Quote(*t.Call.Apply) + ", []any{" +
			strings.Join(names, ", ") + "}, func() any { return generated." + exported(*t.Call.Apply) + "(" +
			strings.Join(append(given(g.Needs, "answers"), names...), ", ") + ") })\n\t}\n")
	}
	if methods.Len() > 0 {
		b.WriteString("// tests holds each test's values for its entry point.\ntype tests struct{}\n\n" + methods.String())
	}
	if runs.Len() > 0 {
		b.WriteString("// record runs a test's entry point with its values, recording the call, each call\n" +
			"// to a contract, and what it returns.\n" +
			"func record(test, entry string, values []any, run func() any) {\n" +
			"\tfmt.Println(\"test \" + test)\n" +
			"\tshown := make([]string, len(values))\n" +
			"\tfor i, v := range values {\n\t\tshown[i] = generated.Show(v)\n\t}\n" +
			"\tfmt.Println(\"  \" + entry + \"(\" + strings.Join(shown, \", \") + \")\")\n" +
			"\tresult := run()\n" +
			"\tfmt.Println(\"  returns \" + generated.Show(result))\n}\n\n")
	}
	b.WriteString("func main() {\n" + runs.String() + "}\n")
	imports := ""
	if strings.Contains(b.String(), "math.") {
		imports = "\t\"math\"\n" + imports
	}
	if strings.Contains(b.String(), "strings.") {
		imports = "\t\"strings\"\n" + imports
	}
	if strings.Contains(b.String(), "fmt.") {
		imports = "\t\"fmt\"\n" + imports
	}
	text := "// Generated by buttermilk-go from " + p.Source + ". Rewritten on every run: do not edit.\n" +
		"// Runs each test, recording each call to a contract (notebook: reference/tests).\n\n" +
		"package main\n\nimport (\n" + imports + "\n\t\"" + module + "/generated\"\n)\n\n" + b.String()
	src, err := format.Source([]byte(text))
	if err != nil {
		return text
	}
	return string(src)
}

// File is a file the generator writes into agent/: its name and first text.
type File struct {
	Name string
	Text string
}

// owned is the header of a file in agent/: who wrote it, who owns it, what to write.
func owned(p Program, what string) string {
	return "// Written by buttermilk-go from " + p.Source + ", once: yours from now on.\n// " + what + "\n"
}

// implFile is a contract's implementation file: Console is console_impl.go.
func implFile(contract string) string {
	return strings.ToLower(regexp.MustCompile(`([a-z0-9])([A-Z])`).ReplaceAllString(contract, "${1}_${2}")) + "_impl.go"
}

// mainFile is agent/main.go: Go's own main, filled in. It calls generated.Main
// with each contract's implementation and the process's arguments, and exits with
// what it returns; the agent writes only the two conversions, from the arguments
// to main's parameter and from its exit code to the process's.
func mainFile(p Program, f function, w writer, module string) string {
	gen := func(name string) string { return "generated." + w.typ(name) }
	var conversions, given []string
	for _, n := range f.Needs {
		given = append(given, "new"+w.typ(n)+"Impl()")
	}
	if len(f.Params) > 0 {
		t := f.Params[0].Type
		conversions = append(conversions, "func to"+t+"(incoming []string) "+gen(t)+" {\n\tpanic(\"to"+t+" is not written yet\")\n}")
		given = append(given, "to"+t+"(os.Args[1:])")
	}
	conversions = append(conversions, "func from"+f.Result+"("+needName(f.Result)+" "+gen(f.Result)+") int {\n\tpanic(\"from"+f.Result+" is not written yet\")\n}")
	return owned(p, fmt.Sprintf("It starts the program: generated.Main (%s, line %d) gets each contract's implementation and "+
		"the process's arguments, and its exit code is the process's. Write the conversions.", p.Source, f.At.Line)) +
		"package main\n\nimport (\n\t\"os\"\n\n\t\"" + module + "/generated\"\n)\n\n" +
		strings.Join(conversions, "\n\n") + "\n\n" +
		"func main() {\n\tos.Exit(from" + f.Result + "(generated.Main(" + strings.Join(given, ", ") + ")))\n}\n"
}

// AgentFiles is agent/, package main, each file a placeholder where the agent
// writes; module is the Go module that holds generated/.
func AgentFiles(p Program, module string) []File {
	w := writer{types: map[string]typeDecl{}, needNames: map[string]bool{}, impls: map[string]bool{}}
	for _, c := range p.Contracts {
		w.impls[c.Name+"Impl"] = true
	}
	w.impls["Show"] = true
	for _, f := range p.Functions {
		if f.Entry {
			w.impls[exported(f.Name)] = true
		}
	}
	gen := func(name string) string { return "generated." + w.typ(name) }
	imports := "import \"" + module + "/generated\"\n"
	var files []File
	for _, c := range p.Contracts {
		usesGenerated := false
		var ops []string
		for _, o := range c.Operations {
			params := make([]string, len(o.Params))
			for i, q := range o.Params {
				t := "any"
				if q.Type != "any" {
					t = gen(q.Type)
					usesGenerated = true
				}
				params[i] = w.goName(q.Name) + " " + t
			}
			result := ""
			if o.Returns != "unit" {
				result = " " + gen(o.Returns)
				usesGenerated = true
			}
			ops = append(ops, "func ("+w.typ(c.Name)+"Impl) "+exported(o.Name)+"("+strings.Join(params, ", ")+")"+result+" {\n"+
				"\tpanic(\""+c.Name+"."+o.Name+" is not written yet\")\n}")
		}
		// The constructor names the contract's interface.
		usesGenerated = true
		bound := ""
		for _, o := range c.Operations {
			if len(o.Promises) > 0 || len(o.Assumes) > 0 {
				bound = " Keep what each operation promises and assumes: its interface says what."
			}
		}
		text := owned(p, "Implement the contract `"+c.Name+"`, generated."+w.typ(c.Name)+": Buttermilk calls it, and you decide what it does."+bound) +
			"package main\n\n"
		if usesGenerated {
			text += imports + "\n"
		}
		text += "type " + w.typ(c.Name) + "Impl struct{}\n\n" +
			"// new" + w.typ(c.Name) + "Impl is the implementation main and the promises' tests use.\n" +
			"func new" + w.typ(c.Name) + "Impl() " + gen(c.Name) + " {\n\treturn " + w.typ(c.Name) + "Impl{}\n}\n\n" +
			strings.Join(ops, "\n\n") + "\n"
		files = append(files, File{implFile(c.Name), text})
	}
	platform := func(name string) string {
		for _, t := range p.Types {
			if t.Name == name && t.Platform != nil {
				return *t.Platform
			}
		}
		return ""
	}
	for _, f := range p.Functions {
		if !f.Entry {
			continue
		}
		if f.Name == "main" {
			files = append(files, File{"main.go", mainFile(p, f, w, module)})
			continue
		}
		var conversions []string
		// Each entry has its own file, but all conversion helpers share package main.
		entry := exported(f.Name)
		for i, q := range f.Params {
			if d := platform(q.Type); d == "in" || d == "in out" {
				name := fmt.Sprintf("to%s_arg%d", entry, i+1)
				conversions = append(conversions, fmt.Sprintf("func %s(incoming any) %s {\n\tpanic(\"%s is not written yet\")\n}", name, gen(q.Type), name))
			}
		}
		if d := platform(f.Result); d == "out" || d == "in out" {
			name := "from" + entry + "_result"
			conversions = append(conversions, fmt.Sprintf("func %s(%s %s) any {\n\tpanic(\"%s is not written yet\")\n}", name, needName(f.Result), gen(f.Result), name))
		}
		text := owned(p, fmt.Sprintf("Call generated.%s (%s, line %d) from your platform: turn what comes in into its parameters, "+
			"and what it returns into what goes out.", exported(f.Name), p.Source, f.At.Line)) + "package main\n"
		if len(conversions) > 0 {
			text += "\n" + imports + "\n" + strings.Join(conversions, "\n\n") + "\n"
		}
		files = append(files, File{f.Name + ".go", text})
	}
	return files
}

func main() {
	if err := run(os.Args[1:]); err != nil {
		fmt.Fprintln(os.Stderr, "error:", err)
		os.Exit(1)
	}
}

func run(args []string) error {
	if len(args) != 2 {
		return fmt.Errorf("usage: buttermilk-go <file.json> <directory>")
	}
	data, err := os.ReadFile(args[0])
	if err != nil {
		return err
	}
	var p Program
	if err := json.Unmarshal(data, &p); err != nil {
		return fmt.Errorf("not an IR file: %v", err)
	}
	sources, err := GenerateFiles(p)
	if err != nil {
		return err
	}
	dir := args[1]
	if err := os.RemoveAll(filepath.Join(dir, "generated")); err != nil {
		return err
	}
	for _, d := range []string{"generated", "agent"} {
		if err := os.MkdirAll(filepath.Join(dir, d), 0o755); err != nil {
			return err
		}
	}
	for _, f := range sources {
		if err := os.WriteFile(filepath.Join(dir, "generated", f.Name), []byte(f.Text), 0o644); err != nil {
			return err
		}
	}
	// go.mod is the agent's too: written once, named after the program; its module
	// is the one agent/ imports generated/ from.
	mod := filepath.Join(dir, "go.mod")
	if _, err := os.Stat(mod); os.IsNotExist(err) {
		name := strings.TrimSuffix(filepath.Base(p.Source), filepath.Ext(p.Source))
		if err := os.WriteFile(mod, []byte("module "+name+"\n\ngo 1.22\n"), 0o644); err != nil {
			return err
		}
	}
	text, err := os.ReadFile(mod)
	if err != nil {
		return err
	}
	m := regexp.MustCompile(`(?m)^module\s+(\S+)`).FindSubmatch(text)
	if m == nil {
		return fmt.Errorf("%s names no module", mod)
	}
	if err := os.RemoveAll(filepath.Join(dir, "tests")); err != nil {
		return err
	}
	if err := os.MkdirAll(filepath.Join(dir, "tests"), 0o755); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(dir, "tests", "run.go"), []byte(TestRunner(p, string(m[1]))), 0o644); err != nil {
		return err
	}
	for _, f := range AgentFiles(p, string(m[1])) {
		path := filepath.Join(dir, "agent", f.Name)
		if _, err := os.Stat(path); os.IsNotExist(err) {
			if err := os.WriteFile(path, []byte(f.Text), 0o644); err != nil {
				return err
			}
		}
	}
	promises := filepath.Join(dir, "agent", "promises_test.go")
	if text := PromiseTests(p, string(m[1])); text == "" {
		if err := os.Remove(promises); err != nil && !os.IsNotExist(err) {
			return err
		}
	} else {
		formatted, err := format.Source([]byte(text))
		if err != nil {
			return fmt.Errorf("the promises' tests are not Go: %v", err)
		}
		if err := os.WriteFile(promises, formatted, 0o644); err != nil {
			return err
		}
	}
	review := filepath.Join(dir, "review.md")
	if text := ReviewFile(p); text == "" {
		if err := os.Remove(review); err != nil && !os.IsNotExist(err) {
			return err
		}
	} else if err := os.WriteFile(review, []byte(text), 0o644); err != nil {
		return err
	}
	return nil
}
