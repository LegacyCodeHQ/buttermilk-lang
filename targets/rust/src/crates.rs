//! The crates' names (notebook: targets/rust, Crate names): each after the
//! program, the root `.bm` file's stem, so that two programs build in one
//! application. `points.bm` writes the packages `points-generated`,
//! `points-tests` and `points-agent`, whose libraries are `points` and
//! `points_agent`. The folders keep their names.

use crate::ir::Program;
use crate::names::KEYWORDS;

/// Crates every build already has, whose names a library cannot take.
const BUILTIN_CRATES: &[&str] = &["std", "core", "alloc", "test", "proc_macro"];

#[derive(Clone, Debug)]
pub struct Crates {
    /// The program's name in kebab case, which every package starts with.
    program: String,
    /// generated/'s library, the program's name in snake case: `points`.
    pub generated: String,
    /// agent/'s library: `points_agent`.
    pub agent: String,
}

impl Crates {
    pub fn new(p: &Program) -> Crates {
        let file = p.source.rsplit('/').next().unwrap_or(&p.source);
        let stem = file.strip_suffix(".bm").unwrap_or(file);
        let mut generated = stem.to_string();
        while KEYWORDS.contains(&generated.as_str()) || BUILTIN_CRATES.contains(&generated.as_str()) {
            generated.push('_');
        }
        Crates { program: stem.replace('_', "-"), agent: format!("{stem}_agent"), generated }
    }

    /// The package of a folder: `points-generated` for `generated`.
    pub fn package(&self, folder: &str) -> String {
        format!("{}-{folder}", self.program)
    }

    /// What a name from generated/ starts with outside it: `points::`.
    pub fn path(&self) -> String {
        format!("{}::", self.generated)
    }
}
