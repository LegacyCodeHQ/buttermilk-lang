//! Promises written as Buttermilk writes them, for comments and reports.

use crate::ir::{ContractOp, Promise, Term};

/// Text quoted as Go's `strconv.Quote` and Buttermilk quote it.
pub fn quote(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn term_text(t: &Term) -> String {
    match t {
        Term::Param { name, parts } => std::iter::once(name.as_str()).chain(parts.iter().map(String::as_str)).collect::<Vec<_>>().join("."),
        Term::Query { name, arguments } => {
            format!("{name}({})", arguments.iter().map(term_text).collect::<Vec<_>>().join(", "))
        }
        Term::Tag { tag, parts, .. } if parts.is_empty() => tag.clone(),
        Term::Tag { tag, parts, .. } => format!(
            "{tag}({})",
            parts.iter().map(|(n, v)| format!("{n} = {}", term_text(v))).collect::<Vec<_>>().join(", ")
        ),
        Term::Number(n) => n.clone(),
        Term::Text(s) => quote(s),
    }
}

pub fn promise_text(p: &Promise) -> String {
    if p.and.len() == 2 {
        return format!("{} and {}", promise_text(&p.and[0]), promise_text(&p.and[1]));
    }
    if p.or.len() == 2 {
        return format!("{} or {}", promise_text(&p.or[0]), promise_text(&p.or[1]));
    }
    match (&p.left, &p.right) {
        (Some(l), Some(r)) => format!("{} {} {}", term_text(l), p.compare, term_text(r)),
        _ => String::new(),
    }
}

/// What an operation promises and assumes, as comment lines starting with
/// `marker`; empty when it does neither.
pub fn promises_comment(o: &ContractOp, indent: &str, marker: &str) -> String {
    let mut lines: Vec<String> = o
        .promises
        .iter()
        .map(|p| format!("{indent}{marker} Promises: once it has run, {}. Its tests check this.", promise_text(p)))
        .collect();
    lines.extend(
        o.assumes
            .iter()
            .map(|a| format!("{indent}{marker} Assumes: {a}. Nothing can check this; a reviewer reads the implementation for it.")),
    );
    lines.join("\n")
}
