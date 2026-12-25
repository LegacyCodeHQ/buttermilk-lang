//! What every file the target writes needs to know of the program: the Rust name of
//! each thing Buttermilk declares, which parts are boxed, and which types hold a
//! value with a range.

use std::collections::{HashMap, HashSet};

use crate::crates::Crates;
use crate::ir::{Contract, ContractOp, Program, TypeDecl};
use crate::names::{camel, keep, screaming, snake, Names, RESERVED_TYPES};

/// Method names a type's own function cannot take: those the generated code
/// calls or declares on every type.
const RESERVED_METHODS: &[&str] = &["clone", "clone_from", "show", "fmt", "to_string", "to_owned", "type_id", "append"];

/// Function names the generated crate declares itself.
const RESERVED_FUNCTIONS: &[&str] = &["show_text", "report_boundary_errors"];

/// Module names the generated crate cannot give a file.
const RESERVED_MODULES: &[&str] = &["std", "core", "alloc", "builtin", "lib", "main", "tests", "generated", "agent"];

pub struct Context<'p> {
    pub program: &'p Program,
    /// The crates' names, from the program's.
    pub crates: Crates,
    pub types: HashMap<String, &'p TypeDecl>,
    /// Each type's and contract's Rust name.
    type_names: HashMap<String, String>,
    /// Each part's field: by type, or by type and tag for a choice's.
    fields: HashMap<(String, String), String>,
    /// The parts held in a `Box`, by the same key, because their type contains
    /// the type that holds them.
    boxed: HashSet<(String, String)>,
    /// Each top-level function's, entry point's and check's Rust name.
    functions: HashMap<String, String>,
    /// Each type's function, `Money.doubled`, as a method: `doubled`.
    methods: HashMap<String, String>,
    /// Each top-level value's static.
    statics: HashMap<String, String>,
    /// Each contract operation's method, and its parameters.
    contract_methods: HashMap<(String, String), String>,
    contract_params: HashMap<(String, String), Vec<String>>,
    /// The types whose values hold, at any depth, a value of a type with a range.
    pub guarded: HashSet<String>,
    /// Rust's f64 has neither Eq nor Hash. Containers inherit that restriction.
    pub holds_double: HashSet<String>,
    /// Each file's module, in the order of `files`, then `builtin`.
    pub modules: Vec<(String, String)>,
    /// Every function name the crate takes, which no local may hide.
    pub crate_functions: Vec<String>,
}

/// The key of a choice's parts: `Shape.circle`.
pub fn choice_key(ty: &str, tag: &str) -> String {
    format!("{ty}.{tag}")
}

impl<'p> Context<'p> {
    pub fn new(program: &'p Program) -> Context<'p> {
        let types: HashMap<String, &TypeDecl> = program.types.iter().map(|t| (t.name.clone(), t)).collect();
        let mut type_space = Names::new(RESERVED_TYPES);
        for c in &program.contracts {
            type_space.take(&format!("{}Impl", c.name));
            type_space.take(&format!("{}Recorder", c.name));
        }
        let mut type_names = HashMap::new();
        for t in &program.types {
            type_names.insert(t.name.clone(), type_space.name(&t.name, keep));
        }
        for c in &program.contracts {
            type_names.insert(c.name.clone(), type_space.name(&c.name, keep));
        }

        let mut fields = HashMap::new();
        let declare = |fields: &mut HashMap<(String, String), String>, key: &str, parts: &[crate::ir::PartType]| {
            let mut space = Names::new(&[]);
            for part in parts {
                fields.insert((key.to_string(), part.name.clone()), space.name(&part.name, snake));
            }
        };
        for t in &program.types {
            if let Some(parts) = &t.parts {
                declare(&mut fields, &t.name, parts);
            }
            for c in t.choices.iter().flatten() {
                declare(&mut fields, &choice_key(&t.name, &c.tag), &c.parts);
            }
            if t.range.is_some() {
                fields.insert((t.name.clone(), "start".to_string()), "start".to_string());
                fields.insert((t.name.clone(), "end".to_string()), "end".to_string());
            }
        }

        let boxed = find_boxed(program, &types);
        let guarded = find_guarded(&program.types);

        // Entry points first: they are what an application calls.
        let mut function_space = Names::new(RESERVED_FUNCTIONS);
        let mut functions = HashMap::new();
        for f in program.functions.iter().filter(|f| f.entry) {
            functions.insert(f.name.clone(), function_space.name(&f.name, snake));
        }
        for f in program.functions.iter().filter(|f| !f.entry && !f.method) {
            functions.insert(f.name.clone(), function_space.name(&f.name, snake));
        }
        // Checks: `bm_check_minute`, after every Buttermilk name.
        let mut checks = HashMap::new();
        for t in &program.types {
            if guarded.contains(&t.name) {
                let candidate = format!("bm_check_{}", snake(&t.name));
                checks.insert(check_key(&t.name), function_space.fresh(&check_key(&t.name), candidate));
            }
        }
        functions.extend(checks);
        let crate_functions = function_space.all();

        let mut method_spaces: HashMap<String, Names> = HashMap::new();
        let mut methods = HashMap::new();
        for f in program.functions.iter().filter(|f| f.method) {
            let (ty, name) = f.name.split_once('.').unwrap_or(("", &f.name));
            let space = method_spaces.entry(ty.to_string()).or_insert_with(|| Names::new(RESERVED_METHODS));
            methods.insert(f.name.clone(), space.name(name, snake));
        }

        let mut static_space = Names::new(&[]);
        for name in type_names.values() {
            static_space.take(name);
        }
        let statics = program.values.iter().map(|v| (v.name.clone(), static_space.name(&v.name, screaming))).collect();

        let mut contract_methods = HashMap::new();
        let mut contract_params = HashMap::new();
        for c in &program.contracts {
            let mut space = Names::new(&[]);
            for o in &c.operations {
                contract_methods.insert((c.name.clone(), o.name.clone()), space.name(&o.name, snake));
                let mut params = Names::new(&[]);
                contract_params.insert(
                    (c.name.clone(), o.name.clone()),
                    o.params.iter().map(|q| params.name(&q.name, snake)).collect(),
                );
            }
        }

        let mut module_space = Names::new(RESERVED_MODULES);
        let mut modules: Vec<(String, String)> = program
            .files
            .iter()
            .map(|f| (f.clone(), module_space.name(f, module_name)))
            .collect();
        modules.push((String::new(), "builtin".to_string()));

        Context {
            program,
            crates: Crates::new(program),
            types,
            type_names,
            fields,
            boxed,
            functions,
            methods,
            statics,
            contract_methods,
            contract_params,
            guarded,
            holds_double: containing(&program.types, |t| t.stored.as_deref() == Some("double")),
            modules,
            crate_functions,
        }
    }

    /// A type's or contract's Rust name.
    pub fn type_name(&self, name: &str) -> String {
        self.type_names.get(name).cloned().unwrap_or_else(|| name.to_string())
    }

    /// A part's field.
    pub fn field(&self, key: &str, part: &str) -> String {
        self.fields.get(&(key.to_string(), part.to_string())).cloned().unwrap_or_else(|| snake(part))
    }

    pub fn is_boxed(&self, key: &str, part: &str) -> bool {
        self.boxed.contains(&(key.to_string(), part.to_string()))
    }

    pub fn function(&self, name: &str) -> String {
        self.functions.get(name).cloned().unwrap_or_else(|| snake(name))
    }

    pub fn check(&self, ty: &str) -> String {
        self.functions.get(&check_key(ty)).cloned().unwrap_or_default()
    }

    pub fn method(&self, name: &str) -> String {
        self.methods.get(name).cloned().unwrap_or_else(|| snake(name))
    }

    pub fn static_name(&self, name: &str) -> String {
        self.statics.get(name).cloned().unwrap_or_else(|| screaming(name))
    }

    pub fn contract_method(&self, contract: &str, op: &str) -> String {
        self.contract_methods.get(&(contract.to_string(), op.to_string())).cloned().unwrap_or_else(|| snake(op))
    }

    pub fn contract_params(&self, contract: &str, op: &str) -> Vec<String> {
        self.contract_params.get(&(contract.to_string(), op.to_string())).cloned().unwrap_or_default()
    }

    pub fn contract(&self, name: &str) -> Option<&'p Contract> {
        self.program.contracts.iter().find(|c| c.name == name)
    }

    pub fn contract_op(&self, contract: &str, op: &str) -> Option<&'p ContractOp> {
        self.contract(contract).and_then(|c| c.operations.iter().find(|o| o.name == op))
    }

    /// A tag's variant: `Shape::Circle`.
    pub fn variant(&self, ty: &str, tag: &str) -> String {
        format!("{}::{}", self.type_name(ty), variant_name(tag))
    }

    /// The primitive a type is stored as, if it is.
    pub fn stored(&self, ty: &str) -> Option<&str> {
        self.types.get(ty).and_then(|t| t.stored.as_deref())
    }

    /// The module of a file.
    pub fn module_of(&self, file: &str) -> &str {
        self.modules
            .iter()
            .find(|(f, _)| f == file)
            .map_or("builtin", |(_, m)| m.as_str())
    }
}

/// A tag's variant name: `circle` is `Circle`; `self` would be `Self`, Rust's.
pub fn variant_name(tag: &str) -> String {
    let name = camel(tag);
    if name == "Self" { "Self_".to_string() } else { name }
}

/// A file's module: `std.lists` is `std_lists`.
pub fn module_name(file: &str) -> String {
    let mut name: String = snake(file).chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    if name.starts_with(|c: char| c.is_ascii_digit()) || name.is_empty() {
        name.insert(0, 'm');
    }
    name
}

fn check_key(ty: &str) -> String {
    format!("\u{0}check {ty}")
}

/// The types directly inside a type: its parts', its choices' parts', its range's item.
fn inside(t: &TypeDecl) -> Vec<String> {
    let mut names: Vec<String> = t.parts.iter().flatten().map(|q| q.ty.clone()).collect();
    for c in t.choices.iter().flatten() {
        names.extend(c.parts.iter().map(|q| q.ty.clone()));
    }
    names.extend(t.range.clone());
    names
}

/// Every part whose type contains the type that holds it, directly or through
/// other parts: Rust needs a `Box` there, since a value cannot hold itself. A list
/// is already on the heap, so it ends the search.
fn find_boxed(program: &Program, types: &HashMap<String, &TypeDecl>) -> HashSet<(String, String)> {
    let reaches = |from: &str, to: &str| {
        let mut seen = HashSet::new();
        let mut stack = vec![from.to_string()];
        while let Some(name) = stack.pop() {
            if name == to {
                return true;
            }
            if !seen.insert(name.clone()) {
                continue;
            }
            if let Some(t) = types.get(&name) {
                stack.extend(inside(t));
            }
        }
        false
    };
    let mut boxed = HashSet::new();
    for t in &program.types {
        for q in t.parts.iter().flatten() {
            if reaches(&q.ty, &t.name) {
                boxed.insert((t.name.clone(), q.name.clone()));
            }
        }
        for c in t.choices.iter().flatten() {
            for q in &c.parts {
                if reaches(&q.ty, &t.name) {
                    boxed.insert((choice_key(&t.name, &c.tag), q.name.clone()));
                }
            }
        }
    }
    boxed
}

/// The types whose values hold, at any depth, a value of a type with a range.
pub fn find_guarded(types: &[TypeDecl]) -> HashSet<String> {
    containing(types, |t| t.limits.is_some() || t.set || t.map)
}

fn containing(types: &[TypeDecl], seed: impl Fn(&TypeDecl) -> bool) -> HashSet<String> {
    let declared: HashSet<&str> = types.iter().map(|t| t.name.as_str()).collect();
    let mut found: HashSet<String> = types.iter().filter(|t| seed(t)).map(|t| t.name.clone()).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for t in types {
            if found.contains(&t.name) {
                continue;
            }
            let mut held = inside(t);
            held.extend(t.list.clone());
            if held.iter().any(|n| found.contains(n) && declared.contains(n.as_str())) {
                found.insert(t.name.clone());
                changed = true;
            }
        }
    }
    found
}
