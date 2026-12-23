//! Pure `#![no_std]`, zero-unsafe, sans-IO CLI schema, help/usage renderer, and
//! flag/subcommand completion spec parser built on `blaze-own` explicit allocators
//! (`Alloc<'a>`, `cap::Vec`, `cap::String`) and `bstd::cli::CommandSpec`.
//!
//! Combines five pure parsing/data layers with zero OS IO:
//! 1. **Blaze CLI single source of truth** ([`blaze_app`]) — `bstd::cli::CommandSpec` for commands, flags, help, man pages, and shell completions
//! 2. **Curated manual specs** ([`manual`]) for popular CLIs & tools with non-standard help
//! 3. **`--help` / `-h` parser** ([`help_parser`]) across clap, commander (`claude`), cobra, GNU, argparse
//! 4. **Fish completion & `man` page parsers** ([`man_parser`])
//! 5. **Cache line codec** ([`codec`]) for thin host drivers to persist parsed specs by binary mtime.

#![no_std]
#![feature(register_tool, custom_inner_attributes, default_field_values)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod blaze_app;
pub mod codec;
pub mod explain;
pub mod help_doc;
pub mod help_parser;
pub mod man_parser;
pub mod manual;
pub mod remote;

use core::fmt;

use blaze_own::cap::{BTreeMap, String, Vec};
use blaze_own::{Alloc, DropWith, replace_linear};

#[cfg(test)]
mod test_support {
    use core::fmt::Debug;

    #[track_caller]
    pub(crate) fn must_some<#[blaze::linear] T>(value: Option<T>) -> T {
        match value {
            Some(value) => value,
            None => panic!("expected Some, got None"),
        }
    }

    #[track_caller]
    pub(crate) fn must_ok<#[blaze::linear] T, #[blaze::linear] E: Debug>(result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("expected Ok, got Err({error:?})"),
        }
    }

    #[track_caller]
    pub(crate) fn must_err<#[blaze::linear] T: Debug, #[blaze::linear] E>(result: Result<T, E>) -> E {
        match result {
            Err(error) => error,
            Ok(value) => panic!("expected Err, got Ok({value:?})"),
        }
    }
}

/// Canonical CLI flag selecting all workspace members (`--workspace`, rule 30).
pub const FLAG_WORKSPACE: &str = "--workspace";

/// Populate an empty slot without discarding an existing linear payload.
fn fill_missing<T>(#[blaze::consumes] slot: &mut Option<T>, init: impl FnOnce() -> T) -> &mut T {
    slot.get_or_insert_with(init)
}

/// Origin of a parsed [`CliSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecSource {
    Manual,
    Help,
    Fish,
    Man,
    Merged,
}

/// One CLI option/flag parsed from `--help`, fish completions, `man`, or manual specs.
#[derive(PartialEq, Eq)]
pub struct FlagSpec {
    /// Long flag including leading `--`.
    pub long: Option<String>,
    /// Short flag including leading `-`.
    pub short: Option<String>,
    pub value_hint: Option<String>,
    pub description: String,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<FlagSpec>() == 96);

impl FlagSpec {
    pub fn primary(&self) -> &str {
        self.long.as_deref().or(self.short.as_deref()).unwrap_or("")
    }

    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            long: self.long.as_deref().map(|s| String::from_str(s)),
            short: self.short.as_deref().map(|s| String::from_str(s)),
            value_hint: self.value_hint.as_deref().map(|s| String::from_str(s)),
            description: String::from_str(&self.description),
        }
    }
}

impl fmt::Debug for FlagSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FlagSpec")
            .field("long", &self.long.as_deref())
            .field("short", &self.short.as_deref())
            .field("value_hint", &self.value_hint.as_deref())
            .field("description", &self.description.as_str())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for FlagSpec {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.long.drop_with(alloc);
        self.short.drop_with(alloc);
        self.value_hint.drop_with(alloc);
        self.description.drop_with(alloc);
    }
}

/// One CLI subcommand parsed from `--help`, fish completions, or manual specs.
#[derive(PartialEq, Eq)]
pub struct SubcommandSpec {
    pub name: String,
    pub description: String,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SubcommandSpec>() == 48);

impl SubcommandSpec {
    pub fn clone_in(&self) -> Self using alloc: Alloc<'_> {
        Self {
            name: String::from_str(&self.name),
            description: String::from_str(&self.description),
        }
    }
}

impl fmt::Debug for SubcommandSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SubcommandSpec")
            .field("name", &self.name.as_str())
            .field("description", &self.description.as_str())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for SubcommandSpec {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.name.drop_with(alloc);
        self.description.drop_with(alloc);
    }
}

/// Complete command spec. The shell caches it in an Rc, so the root owns the
/// teardown capability for all its rows, even when the last reader drops it.
pub struct CliSpec<'a> {
    pub command: String,
    pub flags: Vec<FlagSpec>,
    pub subcommands: Vec<SubcommandSpec>,
    pub source: SpecSource,
    alloc: Alloc<'a>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CliSpec<'static>>() == 88);

impl fmt::Debug for CliSpec<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CliSpec")
            .field("command", &self.command.as_str())
            .field("flags", &self.flags)
            .field("subcommands", &self.subcommands)
            .field("source", &self.source)
            .finish()
    }
}

impl PartialEq for CliSpec<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.command == other.command && self.flags == other.flags
            && self.subcommands == other.subcommands && self.source == other.source
    }
}

impl Eq for CliSpec<'_> {}

impl Drop for CliSpec<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.command, String::new()).drop_with(self.alloc);
        replace_linear(&mut self.flags, Vec::new()).drop_with_alloc_elems(self.alloc);
        replace_linear(&mut self.subcommands, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

impl<'a> CliSpec<'a> {
    pub fn empty_in(command: &str, source: SpecSource, alloc: Alloc<'a>) -> Self {
        Self {
            command: with alloc = alloc { String::from_str(command) },
            flags: Vec::new(),
            subcommands: Vec::new(),
            source,
            alloc,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.flags.is_empty() && self.subcommands.is_empty()
    }

    /// Prefer existing descriptions and value hints. Borrow keys only from the
    /// incoming rows so growing the destination never invalidates an index.
    pub fn merge_from(&mut self, other: &CliSpec<'_>, alloc: Alloc<'a>) {
        if other.is_empty() {
            return;
        }
        // Temporary indexes use the caller's allocator. Destination rows
        // must grow in the same allocator that will drop them.
        with alloc = alloc {
            let mut longs = BTreeMap::<&str, Option<usize>>::new();
            let mut shorts = BTreeMap::<&str, Option<usize>>::new();
            for flag in other.flags.iter() {
                if let Some(long) = flag.long.as_deref() {
                    let _previous = longs.insert(long, None);
                } else if let Some(short) = flag.short.as_deref() {
                    let _previous = shorts.insert(short, None);
                }
            }
            // Reverse iteration preserves the original first-match rule.
            for (i, flag) in self.flags.iter().enumerate().rev() {
                if let Some(slot) = flag.long.as_deref().and_then(|key| longs.get_mut(key)) {
                    *slot = Some(i);
                }
                if let Some(slot) = flag.short.as_deref().and_then(|key| shorts.get_mut(key)) {
                    *slot = Some(i);
                }
            }
            for flag in other.flags.iter() {
                let slot = if let Some(key) = flag.long.as_deref() {
                    longs.get_mut(key)
                } else {
                    flag.short.as_deref().and_then(|key| shorts.get_mut(key))
                };
                let i = if let Some(i) = slot.as_deref().copied().flatten()
                    && let Some(existing) = self.flags.get_mut_at(i)
                {
                    with alloc = self.alloc {
                        if existing.description.is_empty() {
                            existing.description.push_str(&flag.description);
                        }
                        if let Some(h) = flag.value_hint.as_deref() {
                            fill_missing(&mut existing.value_hint, || String::from_str(h));
                        }
                        if let Some(s) = flag.short.as_deref() {
                            fill_missing(&mut existing.short, || String::from_str(s));
                        }
                    }
                    i
                } else {
                    let i = self.flags.len();
                    with alloc = self.alloc {
                        self.flags.push(flag.clone_in());
                    }
                    if let Some(slot) = slot {
                        *slot = Some(i);
                    }
                    i
                };
                if let Some(slot) = self.flags.get(i)
                    .and_then(|row| row.short.as_deref())
                    .and_then(|key| shorts.get_mut(key))
                {
                    *slot = Some(slot.map_or(i, |old| old.min(i)));
                }
            }
            longs.free();
            shorts.free();

            let mut names = BTreeMap::<&str, Option<usize>>::new();
            for sub in other.subcommands.iter() {
                let _previous = names.insert(sub.name.as_str(), None);
            }
            for (i, sub) in self.subcommands.iter().enumerate().rev() {
                if let Some(slot) = names.get_mut(sub.name.as_str()) {
                    *slot = Some(i);
                }
            }
            for sub in other.subcommands.iter() {
                let key = sub.name.as_str();
                if let Some(existing) = names.get(key).copied().flatten()
                    .and_then(|i| self.subcommands.get_mut_at(i))
                {
                    if existing.description.is_empty() {
                        with alloc = self.alloc {
                            existing.description.push_str(&sub.description);
                        }
                    }
                } else {
                    let _previous = names.insert(key, Some(self.subcommands.len()));
                    with alloc = self.alloc {
                        self.subcommands.push(sub.clone_in());
                    }
                }
            }
            names.free();
        }
        if self.source != other.source {
            self.source = SpecSource::Merged;
        }
    }
}

// Completion names are inserted as a single unquoted word.
fn literal_name(name: &str) -> bool {
    !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || matches!(c, '-' | '_' | '.' | '+' | ':'))
}

/// Binaries a thin host driver must NEVER execute with `--help` (destructive, privileged, or TUI);
/// they still get completion from fish completions, `man`, and curated manual specs.
pub fn is_unsafe_to_exec_help(cmd: &str) -> bool {
    if cmd.chars().any(char::is_control) {
        return true;
    }
    let cmd = cmd.rsplit(['/', '\\']).next().unwrap_or("");
    matches!(
        cmd,
        "" | "." | ".." | "rm" | "rmdir"
            | "dd"
            | "mkfs"
            | "fdisk"
            | "diskutil"
            | "sudo"
            | "su"
            | "doas"
            | "kill"
            | "killall"
            | "pkill"
            | "reboot"
            | "shutdown"
            | "halt"
            | "poweroff"
            | "yes"
            | "vi"
            | "vim"
            | "nvim"
            | "nano"
            | "emacs"
            | "ed"
            | "top"
            | "htop"
            | "btop"
            | "less"
            | "more"
            | "man"
            | "ssh"
            | "scp"
            | "sftp"
            | "login"
            | "passwd"
            | "open"
            | "pbcopy"
            | "pbpaste"
    )
}
