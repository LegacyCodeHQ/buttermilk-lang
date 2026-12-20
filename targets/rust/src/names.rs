//! Buttermilk's names as Rust's (notebook: targets/rust): a value, a function or a
//! part in snake case, a top-level value in upper snake case, a tag in camel case.
//! A name Rust takes, or one the program already gave, gets `_` after it until it
//! is free; Buttermilk names have no `_`, so this clashes with nothing.

use std::collections::{HashMap, HashSet};

/// Rust's keywords, strict, reserved and weak: none can name anything here.
pub const KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for",
    "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static",
    "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while", "abstract", "become", "box", "do",
    "final", "gen", "macro", "override", "priv", "try", "typeof", "unsized", "virtual", "yield", "union", "macro_rules",
    "raw", "safe",
];

/// The names a type or a contract cannot take: those the generated code writes
/// unqualified (the prelude's), and those the target declares itself.
pub const RESERVED_TYPES: &[&str] = &[
    "Self", "String", "Vec", "Box", "Option", "Some", "None", "Result", "Ok", "Err", "Clone", "Copy", "Debug", "Default",
    "Drop", "Eq", "PartialEq", "Ord", "PartialOrd", "Hash", "Send", "Sync", "Sized", "Unpin", "Fn", "FnMut", "FnOnce",
    "From", "Into", "TryFrom", "TryInto", "Iterator", "IntoIterator", "DoubleEndedIterator", "ExactSizeIterator",
    "Extend", "FromIterator", "ToString", "ToOwned", "AsRef", "AsMut", "Show", "BoundaryError", "Answers",
];

/// snake case: `startPoint` is `start_point`, `HTTPServer` is `http_server`.
pub fn snake(name: &str) -> String {
    let chars: Vec<char> = name.chars().collect();
    let mut out = String::new();
    for (i, &c) in chars.iter().enumerate() {
        if c.is_ascii_uppercase() {
            let previous = if i > 0 { Some(chars[i - 1]) } else { None };
            let next = chars.get(i + 1);
            let boundary = match previous {
                Some(p) if p.is_ascii_lowercase() || p.is_ascii_digit() => true,
                Some(p) if p.is_ascii_uppercase() => next.is_some_and(|n| n.is_ascii_lowercase()),
                _ => false,
            };
            if boundary && !out.ends_with('_') {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    out
}

/// upper snake case, a static's: `startPoint` is `START_POINT`.
pub fn screaming(name: &str) -> String {
    snake(name).to_ascii_uppercase()
}

/// A tag as a variant: `notStarted` is `NotStarted`.
pub fn camel(name: &str) -> String {
    let mut chars = name.chars();
    match chars.next() {
        Some(first) => first.to_ascii_uppercase().to_string() + chars.as_str(),
        None => String::new(),
    }
}

/// Gives each Buttermilk name of one namespace a Rust name of its own: the same
/// one every time it is asked, and never one already taken.
#[derive(Clone, Debug, Default)]
pub struct Names {
    given: HashMap<String, String>,
    taken: HashSet<String>,
}

impl Names {
    /// A namespace where Rust's keywords and `reserved` are taken.
    pub fn new(reserved: &[&str]) -> Names {
        let mut names = Names::default();
        for word in KEYWORDS.iter().chain(reserved) {
            names.taken.insert((*word).to_string());
        }
        names
    }

    /// Takes a Rust name outright, so that no Buttermilk name is given it.
    pub fn take(&mut self, rust: &str) {
        self.taken.insert(rust.to_string());
    }

    /// The Rust name of `name`, written by `convert` and then freed with `_`.
    pub fn name(&mut self, name: &str, convert: fn(&str) -> String) -> String {
        self.fresh(name, convert(name))
    }

    /// The Rust name of `key`: `candidate`, freed with `_`. A key that is not a
    /// Buttermilk name lets the target name what it declares itself.
    pub fn fresh(&mut self, key: &str, candidate: String) -> String {
        if let Some(given) = self.given.get(key) {
            return given.clone();
        }
        let mut rust = candidate;
        while self.taken.contains(&rust) {
            rust.push('_');
        }
        self.taken.insert(rust.clone());
        self.given.insert(key.to_string(), rust.clone());
        rust
    }

    /// Every Rust name given, sorted.
    pub fn all(&self) -> Vec<String> {
        let mut names: Vec<String> = self.given.values().cloned().collect();
        names.sort();
        names
    }
}

/// The name a type keeps: its own, or with `_` after one taken.
pub fn keep(name: &str) -> String {
    name.to_string()
}
