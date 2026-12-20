//! agent/: the agent's crate, a library with a binary when the program has
//! `main`. Each file is written only when it is not there: a placeholder for each
//! contract's implementation and each entry point's conversions, which compiles
//! and panics when run before it is written.

use crate::context::{module_name, Context};
use crate::crates::Crates;
use crate::generate::{op_signature_named, File};
use crate::ir::{Function, Program};
use crate::names::{snake, Names};

/// The header of a file in agent/: who wrote it, who owns it, what to write.
fn owned(p: &Program, what: &str) -> String {
    format!("// Written by buttermilk-rust from {}, once: yours from now on.\n// {what}\n", p.source)
}

/// Each module of agent/, by contract and by entry point: Console's
/// implementation is `console_impl`, `handle`'s conversions `handle`.
pub struct Modules {
    names: Names,
}

impl Modules {
    pub fn new(p: &Program) -> Modules {
        // A module named after either library would hide it.
        let crates = Crates::new(p);
        let mut modules = Modules { names: Names::new(&["main", "lib", "tests", "std", "core", "alloc", &crates.generated, &crates.agent]) };
        for c in &p.contracts {
            modules.implementation(&c.name);
        }
        modules
    }

    /// A contract's implementation module: Console's is `console_impl`.
    pub fn implementation(&mut self, contract: &str) -> String {
        self.names.fresh(&format!("\u{0}impl {contract}"), format!("{}_impl", snake(contract)))
    }

    /// An entry point's module, from its Rust name.
    pub fn entry(&mut self, entry: &str) -> String {
        self.names.fresh(&format!("\u{0}entry {entry}"), module_name(entry))
    }
}

/// The workspace's Cargo.toml, written once: the three crates.
pub fn workspace(p: &Program) -> String {
    format!(
        "# Written by buttermilk-rust from {}, once: yours from now on.\n\
         # generated/ and tests/ are rewritten on every run; agent/ is yours.\n\
         [workspace]\nmembers = [\"generated\", \"tests\", \"agent\"]\nresolver = \"3\"\n",
        p.source
    )
}

/// Every file of agent/, each written only where none is.
pub fn agent_files(p: &Program) -> Vec<File> {
    let cx = Context::new(p);
    let pkg = cx.crates.path();
    let mut files = vec![File {
        name: "Cargo.toml".to_string(),
        text: format!(
            "# Written by buttermilk-rust from {}, once: yours from now on.\n\
             [package]\nname = \"{agent}\"\nversion = \"0.1.0\"\nedition = \"2024\"\nrust-version = \"1.88\"\npublish = false\n\n\
             [dependencies]\n{} = {{ path = \"../generated\" }}\n\n\
             # What each operation promises, checked against the implementations here:\n\
             # tests/promises.rs, rewritten on every run. cargo test -p {agent}\n\
             [[test]]\nname = \"promises\"\nharness = false\n",
            p.source,
            cx.crates.package("generated"),
            agent = cx.crates.package("agent")
        ),
    }];
    let mut modules = Modules::new(p);
    let mut lib = vec![owned(p, "The agent's library: each contract's implementation and each entry point's conversions.")];
    for c in &p.contracts {
        let module = modules.implementation(&c.name);
        let name = format!("{}Impl", c.name);
        let promised = c.operations.iter().any(|o| !o.promises.is_empty() || !o.assumes.is_empty());
        let bound = if promised { " Keep what each operation promises and assumes: its trait says what." } else { "" };
        let mut text = owned(
            p,
            &format!(
                "Implement the contract `{}`, {}{}: Buttermilk calls it, and you decide what it does.{bound}",
                c.name,
                pkg,
                cx.type_name(&c.name)
            ),
        );
        text += &format!(
            "\npub struct {name};\n\n\
             /// The implementation `main` and the promises' tests use.\npub fn new_{module}() -> {name} {{\n    {name}\n}}\n\n\
             impl {pkg}{} for {name} {{\n",
            cx.type_name(&c.name)
        );
        let methods: Vec<String> = c
            .operations
            .iter()
            .map(|o| {
                format!(
                    "    {} {{\n        panic!(\"{}.{} is not written yet\")\n    }}\n",
                    op_signature_named(&cx, c, o, &pkg, "_"),
                    c.name,
                    o.name
                )
            })
            .collect();
        text += &methods.join("\n");
        text += "}\n";
        files.push(File { name: format!("src/{module}.rs"), text });
        lib.push(format!("mod {module};\npub use {module}::*;"));
    }
    let platform = |name: &str| p.types.iter().find(|t| t.name == name).and_then(|t| t.platform.clone()).unwrap_or_default();
    for f in p.functions.iter().filter(|f| f.entry) {
        if f.name == "main" {
            files.push(File { name: "src/main.rs".to_string(), text: main_file(&cx, f) });
            continue;
        }
        let entry = cx.function(&f.name);
        let module = modules.entry(&entry);
        let mut conversions = Vec::new();
        for (i, q) in f.params.iter().enumerate() {
            if matches!(platform(&q.ty).as_str(), "in" | "in out") {
                let name = format!("to_{entry}_arg{}", i + 1);
                conversions.push(format!(
                    "pub fn {name}(_incoming: &dyn std::any::Any) -> {pkg}{} {{\n    panic!(\"{name} is not written yet\")\n}}",
                    cx.type_name(&q.ty)
                ));
            }
        }
        if matches!(platform(&f.result).as_str(), "out" | "in out") {
            let name = format!("from_{entry}_result");
            conversions.push(format!(
                "pub fn {name}(_{}: {pkg}{}) -> Box<dyn std::any::Any> {{\n    panic!(\"{name} is not written yet\")\n}}",
                snake(&f.result),
                cx.type_name(&f.result)
            ));
        }
        let mut text = owned(
            p,
            &format!(
                "Call {pkg}{entry} ({}, line {}) from your platform: turn what comes in into its parameters, \
                 and what it returns into what goes out.",
                p.source, f.line
            ),
        );
        if !conversions.is_empty() {
            text += &format!("\n{}\n", conversions.join("\n\n"));
        }
        files.push(File { name: format!("src/{module}.rs"), text });
        lib.push(format!("mod {module};\n#[allow(unused_imports)]\npub use {module}::*;"));
    }
    files.push(File { name: "src/lib.rs".to_string(), text: lib.join("\n\n") + "\n" });
    files
}

/// agent/src/main.rs: the program's `main`, filled in. It calls the generated `main`
/// with each contract's implementation and the process's arguments, and exits
/// with what it returns; the agent writes only the two conversions.
fn main_file(cx: &Context, f: &Function) -> String {
    let p = cx.program;
    let pkg = cx.crates.path();
    let mut modules = Modules::new(p);
    let mut names = Names::new(&["main"]);
    let mut conversions = Vec::new();
    let mut lets = Vec::new();
    let mut given = Vec::new();
    for n in &f.needs {
        let name = names.name(n, snake);
        lets.push(format!("    let mut {name} = {}::new_{}();", cx.crates.agent, modules.implementation(n)));
        given.push(format!("&mut {name}"));
    }
    if let Some(q) = f.params.first() {
        let name = format!("to_{}", snake(&q.ty));
        names.take(&name);
        conversions.push(format!(
            "fn {name}(_incoming: Vec<String>) -> {pkg}{} {{\n    panic!(\"{name} is not written yet\")\n}}",
            cx.type_name(&q.ty)
        ));
        given.push(format!("{name}(std::env::args().skip(1).collect())"));
    }
    let from = format!("from_{}", snake(&f.result));
    conversions.push(format!(
        "fn {from}(_{}: {pkg}{}) -> i32 {{\n    panic!(\"{from} is not written yet\")\n}}",
        snake(&f.result),
        cx.type_name(&f.result)
    ));
    owned(
        p,
        &format!(
            "It starts the program: {pkg}main ({}, line {}) gets each contract's implementation and \
             the process's arguments, and its exit code is the process's. Write the conversions.",
            p.source, f.line
        ),
    ) + &format!(
        "\n{}\n\nfn main() {{\n    {pkg}report_boundary_errors();\n{}    std::process::exit({from}({pkg}{}({})));\n}}\n",
        conversions.join("\n\n"),
        lets.iter().map(|l| l.clone() + "\n").collect::<String>(),
        cx.function(&f.name),
        given.join(", ")
    )
}

/// What to change in an agent/ written before crates were named after the
/// program (notebook: targets/rust, An output folder written before), when its
/// `Cargo.toml` still names the package `agent` or the dependency `generated`.
/// agent/ is the agent's, so buttermilk-rust says what to change and changes
/// nothing.
pub fn old_layout(p: &Program, cargo_toml: &str) -> Option<String> {
    let old = cargo_toml.lines().map(str::trim).any(|line| {
        line.replace(' ', "") == "name=\"agent\"" || line.starts_with("generated =") || line.starts_with("generated=")
    });
    if !old {
        return None;
    }
    let crates = Crates::new(p);
    let (generated, agent) = (crates.package("generated"), crates.package("agent"));
    Some(format!(
        "agent/ was written when the crates were `generated` and `agent`; they are now named after the program \
         (notebook: targets/rust, An output folder written before). agent/ is yours, so change it:\n\
         - agent/Cargo.toml: the package `agent` becomes `{agent}`, and the dependency \
         `generated = {{ path = \"../generated\" }}` becomes `{generated} = {{ path = \"../generated\" }}`\n\
         - agent/src/: `generated::` becomes `{lib}::`, and in main.rs `agent::` becomes `{agent_lib}::`\n\
         - an application of your own: its dependency on `generated` becomes `{generated}`, and `use generated::` becomes `use {lib}::`",
        lib = crates.generated,
        agent_lib = crates.agent
    ))
}

/// review.md: each operation's assumptions, which nothing can check, with the
/// file and method of the agent's implementation a reviewer reads; `None` when no
/// operation assumes anything.
pub fn review_file(p: &Program) -> Option<String> {
    let cx = Context::new(p);
    let mut modules = Modules::new(p);
    let mut items = Vec::new();
    for c in &p.contracts {
        for o in &c.operations {
            for a in &o.assumes {
                items.push(format!(
                    "## {}.{}\n\n- read: `agent/src/{}.rs`, method `{}` of `{}Impl`\n- check that it holds: {a}\n",
                    c.name,
                    o.name,
                    modules.implementation(&c.name),
                    cx.contract_method(&c.name, &o.name),
                    c.name
                ));
            }
        }
    }
    if items.is_empty() {
        return None;
    }
    Some(format!(
        "# Review\n\nWritten by buttermilk-rust from {} on every run. Each item is an assumption of a platform's operation \
         that nothing can check: read the implementation it names and confirm it holds. Everything else is checked by the \
         verifier, the promises' tests or the tests' snapshots.\n\n{}",
        p.source,
        items.join("\n")
    ))
}
