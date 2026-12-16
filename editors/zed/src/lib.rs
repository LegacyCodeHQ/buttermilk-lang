//! Starts `buttermilk lsp`, Buttermilk's language server, for Zed (notebook:
//! reference/editors).
//!
//! In the Buttermilk repository it runs the repository's own build,
//! `lean/.lake/build/bin/buttermilk` (`make lean` builds it), so the server is the
//! language as that checkout specifies it. Elsewhere it runs `buttermilk` from the
//! PATH.

use zed_extension_api::{self as zed, LanguageServerId, Result, Worktree};

struct ButtermilkExtension;

impl zed::Extension for ButtermilkExtension {
    fn new() -> Self {
        ButtermilkExtension
    }

    fn language_server_command(&mut self, _id: &LanguageServerId, worktree: &Worktree) -> Result<zed::Command> {
        let command = if worktree.read_text_file("lean/lakefile.toml").is_ok() {
            format!("{}/lean/.lake/build/bin/buttermilk", worktree.root_path())
        } else if let Some(path) = worktree.which("buttermilk") {
            path
        } else {
            return Err("cannot find `buttermilk`: open the Buttermilk repository after `make lean`, or put `buttermilk` on the PATH".into());
        };
        Ok(zed::Command { command, args: vec!["lsp".into()], env: worktree.shell_env() })
    }
}

zed::register_extension!(ButtermilkExtension);
