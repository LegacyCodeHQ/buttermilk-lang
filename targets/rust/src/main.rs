//! buttermilk-rust: the Rust target (notebook: targets/rust).
//!
//! Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes a Cargo
//! workspace of three crates (notebook: targets, Generated and agent code), each
//! named after the program (crates.rs): generated/, a library of everything written in Buttermilk, rewritten on every
//! run; tests/, a binary with a recorder for each contract and a runner for each
//! test, rewritten on every run; and agent/, the agent's crate, each file written
//! only when missing, but for its promises' tests.
//!
//! Usage: buttermilk-rust <file.json> <directory>

mod agent;
mod body;
mod context;
mod crates;
mod generate;
mod ir;
mod json;
mod names;
mod promise_text;
mod promises;
mod runner;
#[cfg(test)]
mod tests;

use std::fs;
use std::path::Path;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(error) = run(&args) {
        eprintln!("error: {error}");
        std::process::exit(1);
    }
}

/// Reads the IR file.
pub fn read(path: &str) -> Result<ir::Program, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let json = json::parse(&text).map_err(|e| format!("not an IR file: {e}"))?;
    ir::program(&json).map_err(|e| format!("not an IR file: {e}"))
}

fn write(path: &Path, text: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    }
    fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

/// Writes a file only where none is.
fn write_once(path: &Path, text: &str) -> Result<(), String> {
    if path.exists() { Ok(()) } else { write(path, text) }
}

fn remove(path: &Path) -> Result<(), String> {
    match fs::remove_dir_all(path) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(format!("{}: {e}", path.display())),
        _ => Ok(()),
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let [input, dir] = args else {
        return Err("usage: buttermilk-rust <file.json> <directory>".to_string());
    };
    let program = read(input)?;
    let generated = generate::generate(&program)?;
    let dir = Path::new(dir);
    // generated/ and tests/ are the target's: rewriting them removes what no longer exists.
    remove(&dir.join("generated"))?;
    for f in &generated {
        write(&dir.join("generated").join(&f.name), &f.text)?;
    }
    remove(&dir.join("tests"))?;
    for f in runner::runner(&program) {
        write(&dir.join("tests").join(&f.name), &f.text)?;
    }
    write_once(&dir.join("Cargo.toml"), &agent::workspace(&program))?;
    let old = fs::read_to_string(dir.join("agent/Cargo.toml")).ok().and_then(|text| agent::old_layout(&program, &text));
    for f in agent::agent_files(&program) {
        write_once(&dir.join("agent").join(&f.name), &f.text)?;
    }
    write(&dir.join("agent/tests/promises.rs"), &promises::promise_tests(&program))?;
    let review = dir.join("review.md");
    match agent::review_file(&program) {
        Some(text) => write(&review, &text)?,
        None => {
            if review.exists() {
                fs::remove_file(&review).map_err(|e| format!("{}: {e}", review.display()))?;
            }
        }
    }
    if let Some(warning) = old {
        eprintln!("warning: {warning}");
    }
    Ok(())
}
