//! A command line read by hand, for a command's own parser to take apart: `--name value` and
//! `--name=value` flags, switches, positionals and a first word naming a subcommand. An argument
//! no reader took is an [`ArgError`] naming it; everything after `--` is positional.
//!
//! ```text
//! let mut args = Args::from_env()?;
//! let command = args.first();               // the subcommand, or a top-level flag
//! let json = args.switch(&["--json"])?;     // --json
//! let relation = args.value("--relation")?; // --relation r, --relation=r
//! let rules = args.positional();            // the first positional
//! let paths = args.finish()?;               // the rest, or the first unread flag
//! ```

use std::ffi::OsString;
use std::fmt;

/// The arguments after the program name, each taken once by the command's parser.
#[derive(Debug)]
pub struct Args {
    /// The arguments in order; `None` once taken (and for the `--` itself).
    items: Vec<Option<String>>,
    /// Where `--` was (else the end): from there on nothing is a flag.
    flags_end: usize,
}

impl Args {
    /// The process's arguments after its name.
    ///
    /// # Errors
    ///
    /// See [`Self::new`] for encoding and size errors.
    pub fn from_env() -> Result<Self, ArgError> {
        Self::new(std::env::args_os().skip(1))
    }

    /// # Errors
    ///
    /// [`ArgError::NotUnicode`] for an argument that is not UTF-8, or
    /// [`ArgError::TooLarge`] if the argument list exceeds the storage budget.
    pub fn new(args: impl IntoIterator<Item = OsString>) -> Result<Self, ArgError> {
        let mut items = Vec::new();
        // Include the slot so even a stream of empty arguments has a finite cost.
        let mut remaining = 8 * 1024 * 1024usize;
        for (at, arg) in args.into_iter().enumerate() {
            remaining = remaining
                .checked_sub(std::mem::size_of::<Option<String>>())
                .and_then(|left| left.checked_sub(arg.capacity()))
                .ok_or(ArgError::TooLarge)?;
            let arg = arg.into_string().map_err(|arg| ArgError::NotUnicode { at: at + 1, arg })?;
            items.push(Some(arg));
        }
        let mut flags_end = items.len();
        for (at, item) in items.iter_mut().enumerate() {
            if item.as_deref() == Some("--") {
                *item = None;
                flags_end = at;
                break;
            }
        }
        Ok(Self { items, flags_end })
    }

    /// The first argument, flag or not, taken: where a command reads its subcommand.
    pub fn first(&mut self) -> Option<String> {
        self.items.iter_mut().find_map(Option::take)
    }

    /// Whether the switch was given under any of `names`, each spelled in full (`--json`, `-h`).
    ///
    /// # Errors
    ///
    /// [`ArgError::Repeated`] when given twice, [`ArgError::UnexpectedValue`] for `--json=x`.
    pub fn switch(&mut self, names: &[&str]) -> Result<bool, ArgError> {
        let mut found = false;
        for item in self.items.iter_mut().take(self.flags_end) {
            let Some(arg) = item.as_deref() else { continue };
            let flag = arg.split_once('=').map_or(arg, |(flag, _)| flag);
            if !names.contains(&flag) {
                continue;
            }
            if flag != arg {
                return Err(ArgError::UnexpectedValue { flag: flag.to_owned() });
            }
            if found {
                return Err(ArgError::Repeated { flag: flag.to_owned() });
            }
            found = true;
            *item = None;
        }
        Ok(found)
    }

    /// The value of `name` (`--relation`) given as `--relation value` or `--relation=value`.
    ///
    /// # Errors
    ///
    /// [`ArgError::MissingValue`] for an empty value, a last `--relation` or one followed by a flag,
    /// [`ArgError::Repeated`] when given twice.
    pub fn value(&mut self, name: &str) -> Result<Option<String>, ArgError> {
        let mut found = None;
        let mut items = self.items.iter_mut().take(self.flags_end);
        while let Some(item) = items.next() {
            let Some(arg) = item.as_deref() else { continue };
            let value = if arg == name {
                let next = items.next().and_then(Option::take);
                match next {
                    Some(value) if !is_flag(&value) => value,
                    Some(_) | None => return Err(ArgError::MissingValue { flag: name.to_owned() }),
                }
            } else if let Some(value) = arg.strip_prefix(name).and_then(|it| it.strip_prefix('=')) {
                value.to_owned()
            } else {
                continue;
            };
            if value.is_empty() {
                return Err(ArgError::MissingValue { flag: name.to_owned() });
            }
            if found.is_some() {
                return Err(ArgError::Repeated { flag: name.to_owned() });
            }
            found = Some(value);
            *item = None;
        }
        Ok(found)
    }

    /// The first positional argument left (one not starting with `-`, or any after `--`), taken.
    pub fn positional(&mut self) -> Option<String> {
        let flags_end = self.flags_end;
        let (_, item) = self.items.iter_mut().enumerate().find(|(at, item)| {
            item.as_deref().is_some_and(|arg| *at > flags_end || !is_flag(arg))
        })?;
        item.take()
    }

    /// The positional arguments left, in order.
    ///
    /// # Errors
    ///
    /// [`ArgError::UnknownFlag`] naming the first flag no reader took.
    pub fn finish(self) -> Result<Vec<String>, ArgError> {
        let mut rest = Vec::new();
        for (at, arg) in self.items.into_iter().enumerate() {
            let Some(arg) = arg else { continue };
            if at < self.flags_end && is_flag(&arg) {
                return Err(ArgError::UnknownFlag { flag: arg });
            }
            rest.push(arg);
        }
        Ok(rest)
    }
}

fn is_flag(arg: &str) -> bool {
    arg.starts_with('-') && arg != "-"
}

/// A command line its command does not accept.
#[derive(Debug)]
pub enum ArgError {
    TooLarge,
    /// Argument `at` (1-based, after the program name) is not UTF-8.
    NotUnicode { at: usize, arg: OsString },
    UnknownFlag { flag: String },
    MissingValue { flag: String },
    UnexpectedValue { flag: String },
    Repeated { flag: String },
    /// No subcommand was given; `commands` lists the ones there are.
    MissingCommand { commands: &'static str },
    UnknownCommand { name: String, commands: &'static str },
    /// A required positional (`what`, as the usage line names it) is missing.
    Missing { what: &'static str },
    /// A positional argument the command takes none of.
    Unexpected { arg: String },
}

impl fmt::Display for ArgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLarge => f.write_str("argument list exceeds 8 MiB storage limit"),
            Self::NotUnicode { at, arg } => write!(f, "argument {at} is not UTF-8: {arg:?}"),
            Self::UnknownFlag { flag } => write!(f, "unknown flag `{flag}`"),
            Self::MissingValue { flag } => write!(f, "`{flag}` needs a value"),
            Self::UnexpectedValue { flag } => write!(f, "`{flag}` takes no value"),
            Self::Repeated { flag } => write!(f, "`{flag}` is given more than once"),
            Self::MissingCommand { commands } => write!(f, "no command given; one of {commands}"),
            Self::UnknownCommand { name, commands } => {
                write!(f, "unknown command `{name}`; one of {commands}")
            }
            Self::Missing { what } => write!(f, "missing {what}"),
            Self::Unexpected { arg } => write!(f, "unexpected argument `{arg}`"),
        }
    }
}

impl std::error::Error for ArgError {}

#[cfg(test)]
mod tests {
    use super::{ArgError, Args};

    #[track_caller]
    fn args(line: &[&str]) -> Args {
        Args::new(line.iter().map(Into::into))
            .unwrap_or_else(|error| panic!("failed to parse UTF-8 arguments: {error}"))
    }

    #[test]
    fn rejects_excessive_argument_storage() {
        let arg = std::ffi::OsString::with_capacity(8 * 1024 * 1024);
        assert!(matches!(Args::new([arg]), Err(ArgError::TooLarge)));
    }

    #[test]
    fn reads_flags_values_and_positionals_in_any_order() -> Result<(), ArgError> {
        let mut line = args(&["query", "r.astlog", "--json", "src", "--relation=x", "--", "--y"]);
        assert_eq!(line.first().as_deref(), Some("query"));
        assert!(line.switch(&["--json"])?);
        assert!(!line.switch(&["--write"])?);
        assert_eq!(line.value("--relation")?.as_deref(), Some("x"));
        assert_eq!(line.positional().as_deref(), Some("r.astlog"));
        assert_eq!(line.finish()?, ["src", "--y"]);
        let mut spaced = args(&["--relation", "x", "p"]);
        assert_eq!(spaced.value("--relation")?.as_deref(), Some("x"));
        assert_eq!(spaced.finish()?, ["p"]);
        Ok(())
    }

    #[test]
    fn rejects_empty_values_in_both_spellings() {
        for mut line in [args(&["--relation="]), args(&["--relation", ""])] {
            assert!(matches!(
                line.value("--relation"),
                Err(ArgError::MissingValue { flag }) if flag == "--relation"
            ));
        }
    }

    #[test]
    fn refusals_name_the_flag() {
        let unknown = args(&["p", "--jsn"]).finish();
        assert!(matches!(unknown, Err(ArgError::UnknownFlag { flag }) if flag == "--jsn"));
        let missing = args(&["--relation"]).value("--relation");
        assert!(matches!(missing, Err(ArgError::MissingValue { .. })));
        let valued = args(&["--json=1"]).switch(&["--json"]);
        assert!(matches!(valued, Err(ArgError::UnexpectedValue { .. })));
        let twice = args(&["--json", "--json"]).switch(&["--json"]);
        assert!(matches!(twice, Err(ArgError::Repeated { .. })));
    }
}
