//! Values and steps as Rust: what a function, an operation, a top-level value or a
//! test computes. Values are owned. Reading a name copies a primitive or clones
//! a declared type to preserve the original binding.

use std::collections::HashMap;

use crate::context::{choice_key, Context};
use crate::ir::{Expr, Step};
use crate::names::Names;

/// Rust code for a value: `atom` when a method call or a field can follow it
/// without parentheses.
#[derive(Clone, Debug)]
pub struct Code {
    pub text: String,
    pub atom: bool,
}

impl Code {
    fn atom(text: String) -> Code {
        Code { text, atom: true }
    }

    fn compound(text: String) -> Code {
        Code { text, atom: false }
    }

    /// The code, in parentheses unless it is an atom.
    pub fn wrapped(&self) -> String {
        if self.atom { self.text.clone() } else { format!("({})", self.text) }
    }
}

/// A place a value can be read from without moving it: a local, a static, a part
/// of one. `deref` when it is behind a `LazyLock` or a `Box`.
#[derive(Clone, Debug)]
struct Place {
    text: String,
    deref: bool,
}

/// Writes the values and steps of one function, test or value.
pub struct Body<'c, 'p> {
    pub cx: &'c Context<'p>,
    /// What names from generated/ start with: empty inside it, its crate's,
    /// `points::`, outside.
    pub pkg: String,
    /// The function's own names: its contracts, parameters and values.
    pub locals: Names,
    /// Each contract the function needs, by the name of its parameter.
    pub needs: HashMap<String, String>,
    /// Inside a match's arm, each part of the matched value the arm reads, by the
    /// binding that holds it.
    refined: HashMap<(String, String, String), (String, bool)>,
    matches: usize,
}

impl<'c, 'p> Body<'c, 'p> {
    pub fn new(cx: &'c Context<'p>, pkg: &str) -> Body<'c, 'p> {
        let mut locals = Names::new(&["answers", "result"]);
        for f in &cx.crate_functions {
            locals.take(f);
        }
        Body { cx, pkg: pkg.to_string(), locals, needs: HashMap::new(), refined: HashMap::new(), matches: 0 }
    }

    /// A type as Rust names it from here: `any` is `&dyn Show`, `unit` is `()`.
    pub fn ty(&self, name: &str) -> String {
        match name {
            "any" => format!("&dyn {}Show", self.pkg),
            "unit" => "()".to_string(),
            "int" => "i32".to_string(),
            "long" => "i64".to_string(),
            _ => format!("{}{}", self.pkg, self.cx.type_name(name)),
        }
    }

    /// A local's name.
    pub fn local(&mut self, name: &str) -> String {
        if name == "_" {
            return "_".to_string();
        }
        self.locals.name(name, crate::names::snake)
    }

    fn field_key(&self, e: &Expr) -> String {
        e.ty.clone()
    }

    fn place(&mut self, e: &Expr) -> Option<Place> {
        if let Some(name) = &e.reference {
            return Some(match e.kind.as_str() {
                "value" => Place { text: format!("{}{}", self.pkg, self.cx.static_name(name)), deref: true },
                _ => Place { text: self.local(name), deref: false },
            });
        }
        let (part, of) = (e.part.as_ref()?, e.of.as_ref()?);
        if let Some(name) = &of.reference
            && let Some((binding, boxed)) = self.refined.get(&(of.kind.clone(), name.clone(), part.clone()))
        {
            return Some(Place { text: binding.clone(), deref: *boxed });
        }
        if self.cx.types.get(&of.ty).is_some_and(|t| t.list.is_some()) {
            if part == "first" {
                let base = self.place(of)?;
                return Some(Place { text: format!("{}.0[0]", base.text), deref: false });
            }
            return None;
        }
        let base = self.place(of)?;
        let key = self.field_key(of);
        Some(Place { text: format!("{}.{}", base.text, self.cx.field(&key, part)), deref: self.cx.is_boxed(&key, part) })
    }

    /// A value, owned.
    pub fn value(&mut self, e: &Expr) -> Code {
        if let Some(place) = self.place(e) {
            return match (is_primitive(&e.ty), place.deref) {
                (true, false) => Code::atom(place.text),
                (true, true) => Code::compound(format!("*{}", place.text)),
                (false, true) => Code::atom(format!("{}::clone(&{})", self.ty(&e.ty), place.text)),
                (false, false) => Code::atom(format!("{}.clone()", place.text)),
            };
        }
        if let Some(bits) = e.double {
            return Code::atom(format!("{}(f64::from_bits({bits}))", self.ty(&e.ty)));
        }
        if let Some(n) = e.number.or(e.long) {
            if is_primitive(&e.ty) {
                let suffix = if e.ty == "long" { "i64" } else { "i32" };
                let literal = self.literal(&e.ty, n);
                return Code::atom(if literal.contains("::") { literal } else { format!("{literal}{suffix}") });
            }
            return Code::atom(format!("{}({})", self.ty(&e.ty), self.literal(&e.ty, n)));
        }
        if let Some(value) = &e.convert {
            if self.cx.types.get(&e.ty).is_some_and(|t| t.list.is_some()) {
                return Code::atom(format!("{}({}.0)", self.ty(&e.ty), self.value(value).wrapped()));
            }
            return Code::atom(format!("{}({})", self.ty(&e.ty), self.number(value)));
        }
        if let Some(text) = &e.text {
            return Code::atom(format!("{}(String::from({}))", self.ty(&e.ty), rust_string(text)));
        }
        if let Some(tag) = &e.tag {
            let variant = format!("{}{}", self.pkg, self.cx.variant(&e.ty, tag));
            let has_parts = self
                .cx
                .types
                .get(&e.ty)
                .and_then(|t| t.choices.as_ref())
                .and_then(|cs| cs.iter().find(|c| &c.tag == tag))
                .is_some_and(|c| !c.parts.is_empty());
            if !has_parts {
                return Code::atom(variant);
            }
            let fields = self.fields(&choice_key(&e.ty, tag), e.parts.as_deref().unwrap_or_default());
            return Code::atom(format!("{variant} {{ {fields} }}"));
        }
        if let Some(parts) = &e.parts {
            let fields = self.fields(&e.ty, parts);
            let ty = self.ty(&e.ty);
            return Code::atom(if fields.is_empty() { format!("{ty} {{}}") } else { format!("{ty} {{ {fields} }}") });
        }
        if let (Some(part), Some(of)) = (&e.part, &e.of) {
            if self.cx.types.get(&of.ty).is_some_and(|t| t.list.is_some()) {
                let base = match self.place(of) {
                    Some(p) => p.text,
                    None => self.value(of).wrapped(),
                };
                if part == "#list length" {
                    let width = if self.cx.stored(&e.ty) == Some("long") { "i64" } else { "i32" };
                    return Code::atom(format!("{}({base}.0.len() as {width})", self.ty(&e.ty)));
                }
                return Code::atom(format!("{base}.0[0].clone()"));
            }
            let base = self.value(of).wrapped();
            let key = self.field_key(of);
            let field = self.cx.field(&key, part);
            return if self.cx.is_boxed(&key, part) {
                Code::compound(format!("*{base}.{field}"))
            } else {
                Code::atom(format!("{base}.{field}"))
            };
        }
        if let Some(op) = &e.call
            && is_primitive(&e.ty)
        {
            // Arithmetic on the primitive itself, inside a conversion: it wraps, as an
            // operation of a type stored as it does.
            let (left, right) = (e.left.as_deref().unwrap_or(e), e.right.as_deref().unwrap_or(e));
            let method = match op.as_str() {
                "+" => "wrapping_add",
                "-" => "wrapping_sub",
                "*" => "wrapping_mul",
                _ => "wrapping_div",
            };
            let (left, right) = (self.number(left), self.number(right));
            return Code::atom(format!("{left}.{method}({right})"));
        }
        if let Some(op) = &e.call {
            let (left, right) = (e.left.as_deref().unwrap_or(e), e.right.as_deref().unwrap_or(e));
            let left = self.value(left).wrapped();
            let right = self.value(right).wrapped();
            return Code::compound(format!("{left} {op} {right}"));
        }
        if let Some(op) = &e.compare {
            let test = self.comparison(e, op);
            return Code::compound(format!(
                "if {test} {{ {}{} }} else {{ {}{} }}",
                self.pkg,
                self.cx.variant(&e.ty, "holds"),
                self.pkg,
                self.cx.variant(&e.ty, "fails")
            ));
        }
        if let Some(function) = &e.apply {
            let args: Vec<String> = e.arguments.iter().map(|a| self.value(a).text).collect();
            if function.contains('.') {
                let receiver = e.arguments.first().map(|a| self.value(a).wrapped()).unwrap_or_default();
                return Code::atom(format!("{receiver}.{}({})", self.cx.method(function), args[1..].join(", ")));
            }
            return Code::atom(format!("{}{}({})", self.pkg, self.cx.function(function), args.join(", ")));
        }
        if let Some(items) = &e.list {
            let ty = self.ty(&e.ty);
            if items.is_empty() {
                return Code::atom(format!("{ty}(Vec::new())"));
            }
            let items: Vec<String> = items.iter().map(|i| self.value(i).text).collect();
            return Code::atom(format!("{ty}(vec![{}])", items.join(", ")));
        }
        if let (Some(list), Some(item)) = (&e.append, &e.item) {
            let list = self.value(list).wrapped();
            let item = self.value(item).text;
            return Code::atom(format!("{list}.append({item})"));
        }
        if let (Some(start), Some(end)) = (&e.start, &e.end) {
            let start = self.value(start).text;
            let end = self.value(end).text;
            let (line, column) = e.at;
            return Code::compound(format!(
                "{{ let (_start, _end) = ({start}, {end}); if _start > _end {{ panic!(\"line {line}, column {column}: \
                 cannot create range: start {{}} is greater than end {{}}\", _start.0, _end.0) }} {} {{ start: _start, end: _end }} }}",
                self.ty(&e.ty)
            ));
        }
        Code::atom("()".to_string())
    }

    /// A comparison of two values, read in place.
    fn comparison(&mut self, e: &Expr, op: &str) -> String {
        let left = self.operand(e.left.as_deref().unwrap_or(e));
        let right = self.operand(e.right.as_deref().unwrap_or(e));
        if e.left.as_deref().is_some_and(|left| self.cx.types.get(&left.ty).is_some_and(|t| t.list.is_some())) {
            return format!("{left}.0.is_empty() && {right}.0.is_empty()");
        }
        format!("{left} {op} {right}")
    }

    fn operand(&mut self, e: &Expr) -> String {
        match self.place(e) {
            Some(p) if p.deref => format!("*{}", p.text),
            Some(p) => p.text,
            None => self.value(e).wrapped(),
        }
    }

    /// A value as the number it is stored as, where a primitive is expected: a named
    /// type's `.0`, or the primitive itself, read in place.
    fn number(&mut self, e: &Expr) -> String {
        let named = !is_primitive(&e.ty);
        match self.place(e) {
            Some(p) if named => format!("{}.0", p.text),
            Some(p) if p.deref => format!("*{}", p.text),
            Some(p) => p.text,
            None if named => format!("{}.0", self.value(e).wrapped()),
            None => self.value(e).text,
        }
    }

    /// A value lent, for a parameter of type `any`: `&dyn Show`.
    pub fn borrow(&mut self, e: &Expr) -> String {
        match self.place(e) {
            Some(p) if p.deref => format!("&*{}", p.text),
            Some(p) => format!("&{}", p.text),
            None => format!("&{}", self.value(e).wrapped()),
        }
    }

    fn literal(&self, ty: &str, n: i64) -> String {
        match (self.cx.stored(ty), n) {
            (Some("long"), i64::MIN) => "i64::MIN".to_string(),
            (Some("int") | None, -2147483648) => "i32::MIN".to_string(),
            _ => n.to_string(),
        }
    }

    fn fields(&mut self, key: &str, fields: &[crate::ir::Field]) -> String {
        fields
            .iter()
            .map(|f| {
                let value = self.value(&f.value).text;
                let value = if self.cx.is_boxed(key, &f.name) { format!("Box::new({value})") } else { value };
                format!("{}: {value}", self.cx.field(key, &f.name))
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// A block's steps, then the value it ends with, each line indented.
    pub fn block(&mut self, steps: &[Step], result: &Expr, indent: &str) -> String {
        let mut lines = Vec::new();
        // A last step that names the result is the result: Rust needs no name for it.
        let tail = steps.last().filter(|last| {
            result.kind == "local"
                && result.reference.is_some()
                && last.binding == result.reference
                && !(last.value.is_none() && last.subject.is_none() && last.over.is_none() && self.cx.guarded.contains(&last.ty))
        });
        let count = if tail.is_some() { steps.len() - 1 } else { steps.len() };
        for (i, step) in steps[..count].iter().enumerate() {
            let used = step.binding.as_ref().is_some_and(|name| name != "_" && used_after(name, &steps[i + 1..], result));
            lines.push(self.step(step, used, indent));
        }
        let end = match tail {
            Some(last) => self.step_value(last, indent),
            None => self.value(result).text,
        };
        lines.push(format!("{indent}{end}"));
        lines.join("\n")
    }

    /// A step as a statement; `used` when a later step reads what it binds.
    fn step(&mut self, s: &Step, used: bool, indent: &str) -> String {
        let value = self.step_value(s, indent);
        if s.value.is_none() && s.subject.is_none() && s.over.is_none() {
            // A call to a contract's operation.
            let Some(name) = s.binding.as_ref().filter(|_| used) else {
                return format!("{indent}{value};");
            };
            let local = self.local(name);
            let mut text = format!("{indent}let {local}: {} = {value};", self.ty(&s.ty));
            // An answer the platform hands back is checked where it comes in.
            if self.cx.guarded.contains(&s.ty) {
                text += &format!(
                    "\n{indent}{}{}(&{local}, {});",
                    self.pkg,
                    self.cx.check(&s.ty),
                    rust_string(&format!("{}.{}", s.contract, s.operation))
                );
            }
            return text;
        }
        if !used {
            return format!("{indent}let _ = {value};");
        }
        let local = self.local(s.binding.as_deref().unwrap_or("_"));
        format!("{indent}let {local}: {} = {value};", self.ty(&s.ty))
    }

    /// What a step computes, as an expression.
    fn step_value(&mut self, s: &Step, indent: &str) -> String {
        if let Some(over) = &s.over {
            return self.fold(s, over, indent);
        }
        if let Some(subject) = &s.subject {
            return self.matching(s, subject, indent);
        }
        if let Some(value) = &s.value {
            return if is_primitive(&s.ty) { self.number(value) } else { self.value(value).text };
        }
        let op = self.cx.contract_op(&s.contract, &s.operation);
        let args: Vec<String> = s
            .arguments
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let any = op.and_then(|o| o.params.get(i)).is_some_and(|q| q.ty == "any");
                if any { self.borrow(a) } else { self.value(a).text }
            })
            .collect();
        let need = self.needs.get(&s.contract).cloned().unwrap_or_default();
        format!("{need}.{}({})", self.cx.contract_method(&s.contract, &s.operation), args.join(", "))
    }

    /// A match: on a comparison, an `if`; otherwise a `match` on the value, whose
    /// arm binds each part of it the arm reads.
    fn matching(&mut self, s: &Step, subject: &Expr, indent: &str) -> String {
        let inner = format!("{indent}    ");
        if let Some(op) = &subject.compare {
            let test = self.comparison(subject, op);
            let mut branch = |tag: &str| {
                s.arms
                    .iter()
                    .find(|a| a.tag == tag)
                    .map(|a| self.block(&a.steps, &a.result, &inner))
                    .unwrap_or_else(|| format!("{inner}unreachable!(\"No arm for the matched tag\")"))
            };
            let holds = branch("holds");
            let fails = branch("fails");
            return format!("if {test} {{\n{holds}\n{indent}}} else {{\n{fails}\n{indent}}}");
        }
        self.matches += 1;
        let id = self.matches;
        let scrutinee = self.value(subject).text;
        let choices = self.cx.types.get(&subject.ty).and_then(|t| t.choices.clone()).unwrap_or_default();
        let mut lines = vec![format!("match {scrutinee} {{")];
        for arm in &s.arms {
            let parts = choices.iter().find(|c| c.tag == arm.tag).map(|c| c.parts.clone()).unwrap_or_default();
            let key = choice_key(&subject.ty, &arm.tag);
            let variant = format!("{}{}", self.pkg, self.cx.variant(&subject.ty, &arm.tag));
            let mut bound = Vec::new();
            let saved = self.refined.clone();
            if let Some(name) = &subject.reference {
                for part in &parts {
                    if arm_reads(&subject.kind, name, &part.name, arm) {
                        let field = self.cx.field(&key, &part.name);
                        let binding = format!("_m{id}_{field}");
                        bound.push(format!("{field}: {binding}"));
                        self.refined.insert(
                            (subject.kind.clone(), name.clone(), part.name.clone()),
                            (binding, self.cx.is_boxed(&key, &part.name)),
                        );
                    }
                }
            }
            let pattern = if parts.is_empty() {
                variant
            } else if bound.is_empty() {
                format!("{variant} {{ .. }}")
            } else if bound.len() == parts.len() {
                format!("{variant} {{ {} }}", bound.join(", "))
            } else {
                format!("{variant} {{ {}, .. }}", bound.join(", "))
            };
            let body = if arm.steps.is_empty() {
                format!("{} => {},", pattern, self.value(&arm.result).text)
            } else {
                format!("{pattern} => {{\n{}\n{inner}}}", self.block(&arm.steps, &arm.result, &format!("{inner}    ")))
            };
            self.refined = saved;
            lines.push(format!("{inner}{body}"));
        }
        if !choices.iter().all(|c| s.arms.iter().any(|a| a.tag == c.tag)) {
            lines.push(format!("{inner}_ => unreachable!(\"No arm for the matched tag\"),"));
        }
        lines.push(format!("{indent}}}"));
        lines.join("\n")
    }

    /// A fold: the accumulator is the only thing that changes, kept in `_state`;
    /// each item and each step's value is bound once.
    fn fold(&mut self, s: &Step, over: &Expr, indent: &str) -> String {
        let inner = format!("{indent}    ");
        let body_indent = format!("{inner}    ");
        let collection = self.value(over).text;
        let initial = self.value(s.initial.as_ref().unwrap_or(over)).text;
        let result = s.result.clone().unwrap_or_default();
        let item_used = used_after(&s.item, &s.steps, &result);
        let acc_used = used_after(&s.accumulator, &s.steps, &result);
        let item = if item_used { self.local(&s.item) } else { "_".to_string() };
        let mut lines = vec![
            "{".to_string(),
            format!("{inner}let _items = {collection};"),
            format!("{inner}let mut _state = {initial};"),
        ];
        match self.cx.types.get(&over.ty).and_then(|t| t.range.clone()) {
            Some(item_type) => {
                let cursor = if item_used { "_cursor" } else { "_" };
                lines.push(format!("{inner}for {cursor} in _items.start.0.._items.end.0 {{"));
                if item_used {
                    lines.push(format!("{body_indent}let {item} = {}(_cursor);", self.ty(&item_type)));
                }
            }
            None => lines.push(format!("{inner}for {item} in _items.0 {{")),
        }
        if acc_used {
            let acc = self.local(&s.accumulator);
            lines.push(format!("{body_indent}let {acc} = _state;"));
        }
        for (i, step) in s.steps.iter().enumerate() {
            let used = step.binding.as_ref().is_some_and(|name| name != "_" && used_after(name, &s.steps[i + 1..], &result));
            lines.push(self.step(step, used, &body_indent));
        }
        lines.push(format!("{body_indent}_state = {};", self.value(&result).text));
        lines.push(format!("{inner}}}"));
        lines.push(format!("{inner}_state"));
        lines.push(format!("{indent}}}"));
        lines.join("\n")
    }
}

/// Whether `name`, a local, is read by any of `steps` or by `result`.
pub fn used_after(name: &str, steps: &[Step], result: &Expr) -> bool {
    steps.iter().any(|s| step_reads(name, s)) || reads(name, result)
}

/// Whether a type is a primitive itself, `int` or `long`, as inside a conversion
/// (notebook: reference/conversions).
fn is_primitive(name: &str) -> bool {
    name == "int" || name == "long"
}

fn step_reads(name: &str, s: &Step) -> bool {
    let exprs = [&s.value, &s.subject, &s.over, &s.initial, &s.result];
    exprs.iter().any(|e| e.as_ref().is_some_and(|e| reads(name, e)))
        || s.arguments.iter().any(|a| reads(name, a))
        || s.steps.iter().any(|t| step_reads(name, t))
        || s.arms.iter().any(|a| a.steps.iter().any(|t| step_reads(name, t)) || reads(name, &a.result))
}

/// Whether a value reads `name`, a local or a parameter.
pub fn reads(name: &str, e: &Expr) -> bool {
    if e.reference.as_deref() == Some(name) && e.kind != "value" {
        return true;
    }
    let children = [&e.of, &e.left, &e.right, &e.start, &e.end, &e.append, &e.item, &e.convert];
    children.iter().any(|c| c.as_ref().is_some_and(|c| reads(name, c)))
        || e.parts.iter().flatten().any(|f| reads(name, &f.value))
        || e.list.iter().flatten().any(|i| reads(name, i))
        || e.arguments.iter().any(|a| reads(name, a))
}

/// Whether an arm reads the part `part` of the matched name.
fn arm_reads(kind: &str, name: &str, part: &str, arm: &crate::ir::Arm) -> bool {
    fn expr(kind: &str, name: &str, part: &str, e: &Expr) -> bool {
        if e.part.as_deref() == Some(part)
            && let Some(of) = &e.of
            && of.reference.as_deref() == Some(name)
            && of.kind == kind
        {
            return true;
        }
        let children = [&e.of, &e.left, &e.right, &e.start, &e.end, &e.append, &e.item, &e.convert];
        children.iter().any(|c| c.as_ref().is_some_and(|c| expr(kind, name, part, c)))
            || e.parts.iter().flatten().any(|f| expr(kind, name, part, &f.value))
            || e.list.iter().flatten().any(|i| expr(kind, name, part, i))
            || e.arguments.iter().any(|a| expr(kind, name, part, a))
    }
    fn step(kind: &str, name: &str, part: &str, s: &Step) -> bool {
        let exprs = [&s.value, &s.subject, &s.over, &s.initial, &s.result];
        exprs.iter().any(|e| e.as_ref().is_some_and(|e| expr(kind, name, part, e)))
            || s.arguments.iter().any(|a| expr(kind, name, part, a))
            || s.steps.iter().any(|t| step(kind, name, part, t))
            || s.arms.iter().any(|a| a.steps.iter().any(|t| step(kind, name, part, t)) || expr(kind, name, part, &a.result))
    }
    arm.steps.iter().any(|s| step(kind, name, part, s)) || expr(kind, name, part, &arm.result)
}

/// Text as a Rust string literal.
pub fn rust_string(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if c.is_control() => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
