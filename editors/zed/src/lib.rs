//! Starts `buttermilk lsp`, Buttermilk's language server, for Zed (notebook:
//! reference/editors).
//!
//! It runs, in order: the executable the `lsp.buttermilk.binary.path` setting names;
//! in the Buttermilk repository, the repository's own build,
//! `lean/.lake/build/bin/buttermilk` (`make lean` builds it), so the server is the
//! language as that checkout specifies it; else `buttermilk` from the PATH. The
//! repository is the folder whose `lean/lakefile.toml` names the package
//! `buttermilk`: another Lean project has a lakefile too.

use zed_extension_api::{self as zed, settings::LspSettings, LanguageServerId, Result, Worktree};

/// Whether the open folder is the Buttermilk repository.
fn is_buttermilk_repository(worktree: &Worktree) -> bool {
    worktree
        .read_text_file("lean/lakefile.toml")
        .map(|lakefile| lakefile.lines().any(|line| line.trim() == "name = \"buttermilk\""))
        .unwrap_or(false)
}

struct ButtermilkExtension;

impl zed::Extension for ButtermilkExtension {
    fn new() -> Self {
        ButtermilkExtension
    }

    fn language_server_command(&mut self, _id: &LanguageServerId, worktree: &Worktree) -> Result<zed::Command> {
        let configured = LspSettings::for_worktree("buttermilk", worktree)
            .ok()
            .and_then(|settings| settings.binary)
            .and_then(|binary| binary.path);
        let command = if let Some(path) = configured {
            path
        } else if is_buttermilk_repository(worktree) {
            format!("{}/lean/.lake/build/bin/buttermilk", worktree.root_path())
        } else if let Some(path) = worktree.which("buttermilk") {
            path
        } else {
            return Err("cannot find `buttermilk`: set `lsp.buttermilk.binary.path`, open the Buttermilk repository after `make lean`, or put `buttermilk` on the PATH".into());
        };
        Ok(zed::Command { command, args: vec!["lsp".into()], env: worktree.shell_env() })
    }
}

zed::register_extension!(ButtermilkExtension);
