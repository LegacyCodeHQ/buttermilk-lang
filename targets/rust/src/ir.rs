//! The IR `buttermilk ir` writes (targets/ir.schema.json), read from JSON.

use crate::json::Json;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct PartType {
    pub name: String,
    pub ty: String,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Choice {
    pub tag: String,
    pub parts: Vec<PartType>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Limits {
    pub from: String,
    pub until: String,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct TypeDecl {
    pub name: String,
    pub file: String,
    pub platform: Option<String>,
    pub builtin: bool,
    /// A range type's item type.
    pub range: Option<String>,
    /// The primitive it is stored as: int, long or string.
    pub stored: Option<String>,
    pub parts: Option<Vec<PartType>>,
    pub choices: Option<Vec<Choice>>,
    /// A list type's item type.
    pub list: Option<String>,
    pub set: bool,
    pub map: bool,
    pub non_empty: bool,
    pub limits: Option<Limits>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Field {
    pub name: String,
    pub value: Expr,
}

/// A value: exactly one of its kinds, with its type.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Expr {
    pub number: Option<i64>,
    pub long: Option<i64>,
    pub double: Option<u64>,
    pub text: Option<String>,
    pub tag: Option<String>,
    pub parts: Option<Vec<Field>>,
    pub reference: Option<String>,
    pub kind: String,
    pub part: Option<String>,
    pub of: Option<Box<Expr>>,
    pub call: Option<String>,
    pub range: Option<String>,
    pub start: Option<Box<Expr>>,
    pub end: Option<Box<Expr>>,
    pub at: (i64, i64),
    pub compare: Option<String>,
    pub left: Option<Box<Expr>>,
    pub right: Option<Box<Expr>>,
    pub ty: String,
    pub apply: Option<String>,
    pub list: Option<Vec<Expr>>,
    pub append: Option<Box<Expr>>,
    pub item: Option<Box<Expr>>,
    pub arguments: Vec<Expr>,
    /// A conversion's value, a number of its type's primitive (notebook: reference/conversions).
    pub convert: Option<Box<Expr>>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Operation {
    pub ty: String,
    pub file: String,
    pub op: String,
    pub primitive: bool,
    pub left: String,
    pub right: String,
    pub body: Option<Expr>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Arm {
    pub tag: String,
    pub steps: Vec<Step>,
    pub result: Expr,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Step {
    pub binding: Option<String>,
    pub ty: String,
    pub value: Option<Expr>,
    pub contract: String,
    pub operation: String,
    pub arguments: Vec<Expr>,
    pub subject: Option<Expr>,
    pub arms: Vec<Arm>,
    pub over: Option<Expr>,
    pub item: String,
    pub accumulator: String,
    pub initial: Option<Expr>,
    pub steps: Vec<Step>,
    pub result: Option<Expr>,
    /// What a test's answer gives its call.
    pub returns: Option<Expr>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Param {
    pub name: String,
    pub ty: String,
}

/// A promise: a comparison of two terms, or two promises joined by `and` or `or`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Promise {
    pub compare: String,
    pub left: Option<Box<Term>>,
    pub right: Option<Box<Term>>,
    pub and: Vec<Promise>,
    pub or: Vec<Promise>,
}

/// A value a promise reads: a parameter and its parts, a query and its arguments,
/// a tag of a type with its parts, a number or text.
#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Param { name: String, parts: Vec<String> },
    Query { name: String, arguments: Vec<Term> },
    Tag { tag: String, ty: String, parts: Vec<(String, Term)> },
    Number(String),
    Text(String),
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ContractOp {
    pub name: String,
    pub params: Vec<Param>,
    pub returns: String,
    pub promises: Vec<Promise>,
    pub assumes: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Contract {
    pub name: String,
    pub file: String,
    pub operations: Vec<ContractOp>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ValueDecl {
    pub name: String,
    pub file: String,
    pub ty: String,
    pub value: Expr,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Function {
    pub name: String,
    pub entry: bool,
    pub line: i64,
    pub params: Vec<PartType>,
    pub result: String,
    pub needs: Vec<String>,
    pub steps: Vec<Step>,
    pub return_value: Expr,
    pub method: bool,
    pub file: String,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Test {
    pub name: String,
    pub steps: Vec<Step>,
    pub call: Expr,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Program {
    pub version: String,
    pub source: String,
    pub files: Vec<String>,
    pub types: Vec<TypeDecl>,
    pub operations: Vec<Operation>,
    pub contracts: Vec<Contract>,
    pub values: Vec<ValueDecl>,
    pub functions: Vec<Function>,
    pub tests: Vec<Test>,
}

fn text(j: &Json, key: &str) -> String {
    j.field(key).and_then(Json::as_str).unwrap_or_default().to_string()
}

fn opt_text(j: &Json, key: &str) -> Option<String> {
    j.field(key).and_then(Json::as_str).map(str::to_string)
}

fn integer(j: &Json, key: &str) -> Result<Option<i64>, String> {
    match j.field(key).and_then(Json::number_text) {
        None => Ok(None),
        Some(n) => n.parse().map(Some).map_err(|_| format!("`{key}` is not a 64-bit integer: {n}")),
    }
}

fn list<T>(j: &Json, key: &str, read: impl Fn(&Json) -> Result<T, String>) -> Result<Vec<T>, String> {
    j.field(key).map(Json::as_list).unwrap_or_default().iter().map(read).collect()
}

fn opt_list<T>(j: &Json, key: &str, read: impl Fn(&Json) -> Result<T, String>) -> Result<Option<Vec<T>>, String> {
    match j.field(key) {
        None => Ok(None),
        Some(v) => v.as_list().iter().map(read).collect::<Result<_, _>>().map(Some),
    }
}

fn boxed(j: &Json, key: &str) -> Result<Option<Box<Expr>>, String> {
    j.field(key).map(|v| expr(v).map(Box::new)).transpose()
}

fn part_type(j: &Json) -> Result<PartType, String> {
    Ok(PartType { name: text(j, "name"), ty: text(j, "type") })
}

fn type_decl(j: &Json) -> Result<TypeDecl, String> {
    Ok(TypeDecl {
        name: text(j, "name"),
        file: text(j, "file"),
        platform: opt_text(j, "platform"),
        builtin: j.field("builtin").is_some_and(Json::as_bool),
        range: opt_text(j, "range"),
        stored: opt_text(j, "stored"),
        parts: opt_list(j, "parts", part_type)?,
        choices: opt_list(j, "choices", |c| Ok(Choice { tag: text(c, "tag"), parts: list(c, "parts", part_type)? }))?,
        list: opt_text(j, "list"),
        set: j.field("set").is_some_and(Json::as_bool),
        map: j.field("map").is_some_and(Json::as_bool),
        non_empty: j.field("nonEmpty").is_some_and(Json::as_bool),
        limits: j.field("limits").map(|l| Limits {
            from: l.field("from").and_then(Json::number_text).unwrap_or_default().to_string(),
            until: l.field("until").and_then(Json::number_text).unwrap_or_default().to_string(),
        }),
    })
}

pub fn expr(j: &Json) -> Result<Expr, String> {
    let at = j.field("at").map_or((0, 0), |a| {
        let n = |k| a.field(k).and_then(Json::number_text).and_then(|n| n.parse().ok()).unwrap_or(0);
        (n("line"), n("column"))
    });
    Ok(Expr {
        number: integer(j, "number")?,
        long: integer(j, "long")?,
        double: opt_text(j, "double").map(|s| s.parse().map_err(|_| format!("invalid binary64 bits: {s}"))).transpose()?,
        text: opt_text(j, "text"),
        tag: opt_text(j, "tag"),
        parts: opt_list(j, "parts", |f| Ok(Field { name: text(f, "name"), value: expr(f.field("value").unwrap_or(&Json::Null))? }))?,
        reference: opt_text(j, "ref"),
        kind: text(j, "kind"),
        part: opt_text(j, "part"),
        of: boxed(j, "of")?,
        call: opt_text(j, "call"),
        range: opt_text(j, "range"),
        start: boxed(j, "start")?,
        end: boxed(j, "end")?,
        at,
        compare: opt_text(j, "compare"),
        left: boxed(j, "left")?,
        right: boxed(j, "right")?,
        ty: text(j, "type"),
        apply: opt_text(j, "apply"),
        list: opt_list(j, "list", expr)?,
        append: boxed(j, "append")?,
        item: boxed(j, "item")?,
        arguments: list(j, "arguments", expr)?,
        convert: boxed(j, "convert")?,
    })
}

fn opt_expr(j: &Json, key: &str) -> Result<Option<Expr>, String> {
    j.field(key).map(expr).transpose()
}

fn step(j: &Json) -> Result<Step, String> {
    Ok(Step {
        binding: opt_text(j, "let"),
        ty: text(j, "type"),
        value: opt_expr(j, "value")?,
        contract: text(j, "contract"),
        operation: text(j, "operation"),
        arguments: list(j, "arguments", expr)?,
        subject: opt_expr(j, "match")?,
        arms: list(j, "arms", |a| {
            Ok(Arm { tag: text(a, "tag"), steps: list(a, "steps", step)?, result: expr(a.field("result").unwrap_or(&Json::Null))? })
        })?,
        over: opt_expr(j, "for")?,
        item: text(j, "item"),
        accumulator: text(j, "accumulator"),
        initial: opt_expr(j, "initial")?,
        steps: list(j, "steps", step)?,
        result: opt_expr(j, "result")?,
        returns: opt_expr(j, "returns")?,
    })
}

fn term(j: &Json) -> Result<Term, String> {
    if let Some(name) = opt_text(j, "param") {
        return Ok(Term::Param { name, parts: list(j, "parts", |p| Ok(p.as_str().unwrap_or_default().to_string()))? });
    }
    if let Some(name) = opt_text(j, "query") {
        return Ok(Term::Query { name, arguments: list(j, "arguments", term)? });
    }
    if let Some(tag) = opt_text(j, "tag") {
        let parts = list(j, "parts", |p| Ok((text(p, "name"), term(p.field("value").unwrap_or(&Json::Null))?)))?;
        return Ok(Term::Tag { tag, ty: text(j, "type"), parts });
    }
    if let Some(n) = j.field("number").and_then(Json::number_text) {
        return Ok(Term::Number(n.to_string()));
    }
    if let Some(t) = opt_text(j, "text") {
        return Ok(Term::Text(t));
    }
    Err("a promise reads a term of no known kind".to_string())
}

fn promise(j: &Json) -> Result<Promise, String> {
    Ok(Promise {
        compare: text(j, "compare"),
        left: j.field("left").map(|t| term(t).map(Box::new)).transpose()?,
        right: j.field("right").map(|t| term(t).map(Box::new)).transpose()?,
        and: list(j, "and", promise)?,
        or: list(j, "or", promise)?,
    })
}

fn function(j: &Json) -> Result<Function, String> {
    Ok(Function {
        name: text(j, "name"),
        entry: j.field("entry").is_some_and(Json::as_bool),
        line: j.field("at").and_then(|a| a.field("line")).and_then(Json::number_text).and_then(|n| n.parse().ok()).unwrap_or(0),
        params: list(j, "params", part_type)?,
        result: text(j, "result"),
        needs: list(j, "needs", |n| Ok(n.as_str().unwrap_or_default().to_string()))?,
        steps: list(j, "steps", step)?,
        return_value: expr(j.field("returnValue").unwrap_or(&Json::Null))?,
        method: j.field("method").is_some_and(Json::as_bool),
        file: text(j, "file"),
    })
}

/// Reads the IR from its JSON.
pub fn program(j: &Json) -> Result<Program, String> {
    if !matches!(j, Json::Object(_)) {
        return Err("the IR is not a JSON object".to_string());
    }
    Ok(Program {
        version: text(j, "version"),
        source: text(j, "source"),
        files: list(j, "files", |f| Ok(text(f, "name")))?,
        types: list(j, "types", type_decl)?,
        operations: list(j, "operations", |o| {
            Ok(Operation {
                ty: text(o, "type"),
                file: text(o, "file"),
                op: text(o, "op"),
                primitive: o.field("primitive").is_some_and(Json::as_bool),
                left: text(o, "left"),
                right: text(o, "right"),
                body: opt_expr(o, "body")?,
            })
        })?,
        contracts: list(j, "contracts", |c| {
            Ok(Contract {
                name: text(c, "name"),
                file: text(c, "file"),
                operations: list(c, "operations", |o| {
                    Ok(ContractOp {
                        name: text(o, "name"),
                        params: list(o, "params", |p| Ok(Param { name: text(p, "name"), ty: text(p, "type") }))?,
                        returns: text(o, "returns"),
                        promises: list(o, "promises", promise)?,
                        assumes: list(o, "assumes", |a| Ok(a.as_str().unwrap_or_default().to_string()))?,
                    })
                })?,
            })
        })?,
        values: list(j, "values", |v| {
            Ok(ValueDecl {
                name: text(v, "name"),
                file: text(v, "file"),
                ty: text(v, "type"),
                value: expr(v.field("value").unwrap_or(&Json::Null))?,
            })
        })?,
        functions: list(j, "functions", function)?,
        tests: list(j, "tests", |t| {
            Ok(Test { name: text(t, "name"), steps: list(t, "steps", step)?, call: expr(t.field("call").unwrap_or(&Json::Null))? })
        })?,
    })
}
