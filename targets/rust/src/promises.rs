//! agent/tests/promises.rs: each promise of each platform's operation, checked
//! against the agent's implementation (notebook: reference/promises), rewritten
//! on every run. For each promise it tries every sequence of earlier calls to the
//! platform, shortest first, then the operation with each sample of its
//! arguments, and reads the promise through the queries; the first sequence that
//! breaks it is the shortest, and is reported, blaming the implementation.

use crate::agent::Modules;
use crate::body::rust_string;
use crate::context::{choice_key, Context};
use crate::ir::{Param, Program, Promise, Term};
use crate::promise_text::promise_text;

/// How long a sequence of earlier calls the tests try, and how many trials each
/// promise gets at most.
const DEPTH: usize = 2;
const TRIALS: usize = 20000;

/// Sample values of a type, as Rust: each choice, a few of each other type.
fn samples(cx: &Context, ty: &str, depth: usize) -> Vec<String> {
    if depth > 3 {
        return Vec::new();
    }
    let Some(t) = cx.types.get(ty) else {
        return match ty {
            "string" => vec!["String::from(\"a\")".to_string(), "String::from(\"b\")".to_string()],
            "int" | "long" => vec!["0".to_string(), "1".to_string()],
            _ => Vec::new(),
        };
    };
    let combos = |key: &str, parts: &[crate::ir::PartType]| -> Vec<Vec<String>> {
        let mut acc: Vec<Vec<String>> = vec![Vec::new()];
        for part in parts {
            let mut values = samples(cx, &part.ty, depth + 1);
            values.truncate(2);
            let boxed = cx.is_boxed(key, &part.name);
            let mut next = Vec::new();
            for a in &acc {
                for v in &values {
                    let v = if boxed { format!("Box::new({v})") } else { v.clone() };
                    let mut row = a.clone();
                    row.push(format!("{}: {v}", cx.field(key, &part.name)));
                    next.push(row);
                }
            }
            next.truncate(4);
            acc = next;
        }
        acc
    };
    let name = format!("{}{}", cx.crates.path(), cx.type_name(ty));
    let mut out = Vec::new();
    if let Some(choices) = &t.choices {
        for c in choices {
            let variant = format!("{}{}", cx.crates.path(), cx.variant(ty, &c.tag));
            if c.parts.is_empty() {
                out.push(variant);
                continue;
            }
            for fields in combos(&choice_key(ty, &c.tag), &c.parts) {
                out.push(format!("{variant} {{ {} }}", fields.join(", ")));
            }
        }
    } else if let Some(parts) = &t.parts {
        for fields in combos(ty, parts) {
            out.push(if fields.is_empty() { format!("{name} {{}}") } else { format!("{name} {{ {} }}", fields.join(", ")) });
        }
    } else if let Some(item) = &t.list {
        out.push(format!("{name}(Vec::new())"));
        if let Some(first) = samples(cx, item, depth + 1).first() {
            out.push(format!("{name}(vec![{first}])"));
        }
    } else if let Some(stored) = &t.stored {
        if let Some(limits) = &t.limits {
            let from: i128 = limits.from.parse().unwrap_or(0);
            let until: i128 = limits.until.parse().unwrap_or(0);
            out.push(format!("{name}({from})"));
            if from + 1 < until {
                out.push(format!("{name}({})", from + 1));
            }
        } else {
            for v in samples(cx, stored, depth + 1) {
                out.push(format!("{name}({v})"));
            }
        }
    }
    out
}

/// Every combination of sample arguments for an operation's parameters, at most eight.
fn argument_sets(cx: &Context, params: &[Param]) -> Vec<Vec<String>> {
    let mut acc: Vec<Vec<String>> = vec![Vec::new()];
    for q in params {
        let values = if q.ty == "any" { vec!["Number(0)".to_string()] } else { samples(cx, &q.ty, 0) };
        let mut next = Vec::new();
        for a in &acc {
            for v in &values {
                let mut row = a.clone();
                row.push(v.clone());
                next.push(row);
            }
        }
        next.truncate(8);
        acc = next;
    }
    acc
}

/// What the generator knows while writing one promise's condition.
struct Writer<'c, 'p> {
    cx: &'c Context<'p>,
    contract: String,
    /// The operation's parameters: their Buttermilk names, Rust names and types.
    params: Vec<(String, String, String)>,
}

impl Writer<'_, '_> {
    /// A term as a Rust block that evaluates it once, asking the implementation's
    /// queries and noting what each answered.
    fn term(&self, t: &Term) -> String {
        match t {
            Term::Param { name, parts } => {
                let Some((_, rust, ty)) = self.params.iter().find(|(n, _, _)| n == name) else {
                    return "()".to_string();
                };
                let mut code = rust.clone();
                let mut ty = ty.clone();
                for part in parts {
                    code += &format!(".{}", self.cx.field(&ty, part));
                    ty = self
                        .cx
                        .types
                        .get(&ty)
                        .and_then(|t| t.parts.as_ref())
                        .and_then(|ps| ps.iter().find(|q| &q.name == part))
                        .map(|q| q.ty.clone())
                        .unwrap_or_default();
                }
                format!("{code}.clone()")
            }
            Term::Query { name, arguments } => {
                let method = self.cx.contract_method(&self.contract, name);
                let mut lines = Vec::new();
                let mut names = Vec::new();
                for (i, a) in arguments.iter().enumerate() {
                    lines.push(format!("let _a{i} = {};", self.term(a)));
                    names.push(format!("_a{i}"));
                }
                let shown: Vec<String> = names.iter().map(|n| format!("{n}.show()")).collect();
                let given: Vec<String> = names.iter().map(|n| format!("{n}.clone()")).collect();
                lines.push(format!("let _answer = implementation.{method}({});", given.join(", ")));
                lines.push(format!("ask(seen, {}, &[{}], _answer)", rust_string(name), shown.join(", ")));
                format!("{{ {} }}", lines.join(" "))
            }
            Term::Tag { tag, ty, parts } => {
                let variant = format!("{}{}", self.cx.crates.path(), self.cx.variant(ty, tag));
                if parts.is_empty() {
                    return variant;
                }
                let key = choice_key(ty, tag);
                let fields: Vec<String> = parts
                    .iter()
                    .map(|(n, v)| {
                        let value = self.term(v);
                        let value = if self.cx.is_boxed(&key, n) { format!("Box::new({value})") } else { value };
                        format!("{}: {value}", self.cx.field(&key, n))
                    })
                    .collect();
                format!("{variant} {{ {} }}", fields.join(", "))
            }
            Term::Number(n) => format!("Number({n})"),
            Term::Text(s) => format!("Text(String::from({}))", rust_string(s)),
        }
    }

    /// A promise as a Rust condition.
    fn condition(&self, p: &Promise) -> String {
        if p.and.len() == 2 {
            return format!("({} && {})", self.condition(&p.and[0]), self.condition(&p.and[1]));
        }
        if p.or.len() == 2 {
            return format!("({} || {})", self.condition(&p.or[0]), self.condition(&p.or[1]));
        }
        let (Some(l), Some(r)) = (&p.left, &p.right) else {
            return "true".to_string();
        };
        let (l, r) = (self.term(l), self.term(r));
        match p.compare.as_str() {
            "==" => format!("same(&{l}, &{r})"),
            "!=" => format!("!same(&{l}, &{r})"),
            op => format!("(num(&{l}) {op} num(&{r}))"),
        }
    }
}

/// Whether a promise reads the parameter `name`.
fn reads(p: &Promise, name: &str) -> bool {
    fn term(t: &Term, name: &str) -> bool {
        match t {
            Term::Param { name: n, .. } => n == name,
            Term::Query { arguments, .. } => arguments.iter().any(|a| term(a, name)),
            Term::Tag { parts, .. } => parts.iter().any(|(_, v)| term(v, name)),
            _ => false,
        }
    }
    p.and.iter().chain(&p.or).any(|q| reads(q, name))
        || p.left.as_deref().is_some_and(|t| term(t, name))
        || p.right.as_deref().is_some_and(|t| term(t, name))
}

/// The text of a call: `syncFailed("a", ok)`, from each argument's `Show`.
fn call_text(op: &str, args: &[String]) -> String {
    if args.is_empty() {
        return format!("String::from(\"{op}()\")");
    }
    format!(
        "format!(\"{op}({})\", {})",
        vec!["{}"; args.len()].join(", "),
        args.iter().map(|a| format!("{a}.show()")).collect::<Vec<_>>().join(", ")
    )
}

/// agent/tests/promises.rs. With nothing promised, it says so and passes.
pub fn promise_tests(p: &Program) -> String {
    let cx = Context::new(p);
    let mut modules = Modules::new(p);
    let mut blocks = Vec::new();
    for c in &p.contracts {
        let iface = format!("dyn {}{}", cx.crates.path(), cx.type_name(&c.name));
        let mut steps = Vec::new();
        let mut promised = Vec::new();
        for o in &c.operations {
            let method = cx.contract_method(&c.name, &o.name);
            let names = cx.contract_params(&c.name, &o.name);
            for args in argument_sets(&cx, &o.params) {
                let given: Vec<String> =
                    args.iter().zip(&o.params).map(|(a, q)| if q.ty == "any" { format!("&{a}") } else { a.clone() }).collect();
                steps.push(format!(
                    "            Step {{ text: {}, run: |implementation| {{ implementation.{method}({}); }} }},",
                    call_text(&o.name, &args),
                    given.join(", ")
                ));
            }
            for pr in &o.promises {
                let writer = Writer {
                    cx: &cx,
                    contract: c.name.clone(),
                    params: o.params.iter().zip(&names).map(|(q, n)| (q.name.clone(), n.clone(), q.ty.clone())).collect(),
                };
                let mut targets = Vec::new();
                for args in argument_sets(&cx, &o.params) {
                    let given: Vec<String> =
                        args.iter().zip(&o.params).map(|(a, q)| if q.ty == "any" { format!("&{a}") } else { a.clone() }).collect();
                    let binds: String = o
                        .params
                        .iter()
                        .zip(&names)
                        .zip(&args)
                        .filter(|((q, _), _)| reads(pr, &q.name))
                        .map(|((_, n), a)| format!("let {n} = {a}; "))
                        .collect();
                    let seen = if reads_query(pr) { "seen" } else { "_seen" };
                    targets.push(format!(
                        "                    Target {{\n                        text: {},\n                        \
                         run: |implementation| {{ implementation.{method}({}); }},\n                        \
                         holds: |implementation, {seen}| {{ {binds}{} }},\n                    }},",
                        call_text(&o.name, &args),
                        given.join(", "),
                        writer.condition(pr)
                    ));
                }
                if targets.is_empty() {
                    continue;
                }
                promised.push(format!(
                    "            Promised {{\n                operation: {},\n                method: {},\n                promise: {},\n                \
                     targets: vec![\n{}\n                ],\n            }},",
                    rust_string(&o.name),
                    rust_string(&method),
                    rust_string(&promise_text(pr)),
                    targets.join("\n")
                ));
            }
        }
        if promised.is_empty() {
            continue;
        }
        let module = modules.implementation(&c.name);
        blocks.push(format!(
            "    broken += check::<{iface}>(\n        {},\n        \"agent/src/{module}.rs\",\n        \"{}Impl\",\n        \
             || Box::new({agent}::new_{module}()),\n        &[\n{}\n        ],\n        &[\n{}\n        ],\n        &mut checked,\n    );",
            rust_string(&c.name),
            c.name,
            steps.join("\n"),
            promised.join("\n"),
            agent = cx.crates.agent
        ));
    }
    let head = format!(
        "// Generated by buttermilk-rust from {}. Rewritten on every run: do not edit.\n\
         // Checks what each platform's operation promises against the implementation in\n\
         // agent/ (notebook: reference/promises): cargo test -p {} --test promises.\n\
         // It runs the implementation itself.\n\n",
        p.source,
        cx.crates.package("agent")
    );
    if blocks.is_empty() {
        return head + "fn main() {\n    println!(\"nothing to check: no operation promises anything\");\n}\n";
    }
    head + HARNESS.replace("GENERATED", &cx.crates.generated).replace("DEPTH", &DEPTH.to_string()).replace("TRIALS", &TRIALS.to_string()).as_str()
        + &format!(
            "fn main() {{\n    // A panic in the implementation is reported, not printed.\n    std::panic::set_hook(Box::new(|_| {{}}));\n    \
             let mut broken = 0;\n    let mut checked = 0;\n{}\n    if broken > 0 {{\n        std::process::exit(1);\n    }}\n    \
             println!(\"every promise holds: {{checked}} checked\");\n}}\n",
            blocks.join("\n")
        )
}

/// Whether a promise asks a query: one that does notes what it answered.
fn reads_query(p: &Promise) -> bool {
    fn term(t: &Term) -> bool {
        match t {
            Term::Query { .. } => true,
            Term::Tag { parts, .. } => parts.iter().any(|(_, v)| term(v)),
            _ => false,
        }
    }
    p.and.iter().chain(&p.or).any(reads_query) || p.left.as_deref().is_some_and(term) || p.right.as_deref().is_some_and(term)
}

const HARNESS: &str = r#"#![allow(clippy::type_complexity)]

use GENERATED::Show;

/// A call to the platform, made before the operation whose promise is checked.
struct Step<I: ?Sized> {
    text: String,
    run: fn(&mut I),
}

/// The operation with one sample of its arguments, and its promise read after it.
struct Target<I: ?Sized> {
    text: String,
    run: fn(&mut I),
    holds: fn(&mut I, &mut Vec<String>) -> bool,
}

struct Promised<I: ?Sized> {
    operation: &'static str,
    method: &'static str,
    promise: &'static str,
    targets: Vec<Target<I>>,
}

/// A number a promise reads, shown as Buttermilk shows one.
#[allow(dead_code)]
struct Number(i64);

impl Show for Number {
    fn show(&self) -> String {
        self.0.to_string()
    }
}

/// Text a promise reads.
#[allow(dead_code)]
struct Text(String);

impl Show for Text {
    fn show(&self) -> String {
        GENERATED::show_text(&self.0)
    }
}

#[allow(dead_code)]
fn same(a: &dyn Show, b: &dyn Show) -> bool {
    a.show() == b.show()
}

#[allow(dead_code)]
fn num(v: &dyn Show) -> f64 {
    v.show().parse().unwrap_or(0.0)
}

/// Notes what a query answered, and gives the answer.
#[allow(dead_code)]
fn ask<T: Show>(seen: &mut Vec<String>, query: &str, args: &[String], answer: T) -> T {
    seen.push(format!("{query}({}) -> {}", args.join(", "), answer.show()));
    answer
}

/// Every sequence of steps of each length up to depth, shortest first.
fn sequences<T>(steps: &[T], depth: usize) -> Vec<Vec<&T>> {
    let mut all = Vec::new();
    let mut level: Vec<Vec<&T>> = vec![Vec::new()];
    for _ in 0..=depth {
        all.extend(level.iter().cloned());
        let mut next = Vec::new();
        for s in &level {
            for step in steps {
                let mut longer = s.clone();
                longer.push(step);
                next.push(longer);
            }
        }
        level = next;
    }
    all
}

/// Runs one sequence and the operation, then reads the promise: `None` when it
/// holds, else what went wrong.
fn attempt<I: ?Sized>(make: fn() -> Box<I>, before: &[&Step<I>], target: &Target<I>, seen: &mut Vec<String>) -> Option<String> {
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut implementation = make();
        for step in before {
            (step.run)(&mut *implementation);
        }
        (target.run)(&mut *implementation);
        (target.holds)(&mut *implementation, seen)
    }));
    match outcome {
        Ok(true) => None,
        Ok(false) => Some("it does not hold".to_string()),
        Err(payload) => {
            let message = payload
                .downcast_ref::<&str>()
                .map(|s| s.to_string())
                .or_else(|| payload.downcast_ref::<String>().cloned())
                .unwrap_or_default();
            Some(format!("the implementation panicked: {message}"))
        }
    }
}

fn check<I: ?Sized>(
    platform: &str,
    file: &str,
    implementation: &str,
    make: fn() -> Box<I>,
    steps: &[Step<I>],
    promises: &[Promised<I>],
    checked: &mut usize,
) -> usize {
    let mut broken = 0;
    for p in promises {
        let mut trials = 0;
        'search: for before in sequences(steps, DEPTH) {
            for t in &p.targets {
                if trials >= TRIALS {
                    break 'search;
                }
                trials += 1;
                let mut seen = Vec::new();
                if let Some(failure) = attempt(make, &before, t, &mut seen) {
                    broken += 1;
                    let mut lines = vec![
                        format!("PromiseBroken: {platform}.{} broke its promise", p.operation),
                        format!("  promise: once it has run, {}", p.promise),
                        format!("  blaming: the implementation, {file} ({implementation}::{})", p.method),
                        "  calls:".to_string(),
                    ];
                    for (i, s) in before.iter().enumerate() {
                        lines.push(format!("    {}. {}", i + 1, s.text));
                    }
                    lines.push(format!("    {}. {}", before.len() + 1, t.text));
                    if !seen.is_empty() {
                        lines.push("  then:".to_string());
                        lines.extend(seen.iter().map(|s| format!("    {s}")));
                    }
                    lines.push(format!("  so: {failure}"));
                    lines.push("  (assuming the promise is right; if it cannot be kept, tell whoever wrote it)".to_string());
                    println!("{}", lines.join("\n"));
                    break 'search;
                }
            }
        }
        *checked += 1;
    }
    broken
}

"#;
