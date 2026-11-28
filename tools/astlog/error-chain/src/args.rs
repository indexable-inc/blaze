//! A command line read by hand, for a command's own parser to take apart: `--name value` and
//! `--name=value` flags, switches, positionals and a first word naming a subcommand. An argument
//! no reader took is an [`ArgError`] naming it; everything after `--` is positional.
//!
//! The arguments are lent, never copied: from bstd's `Args` capability (`std::args::Args`
//! under the blaze edition)
//! ([`Args::from_args`], the program's name skipped), or from any `&str`s ([`Args::new`]). The
//! one table of them is in the allocator the caller names.
//!
//! ```text
//! let mut args = Args::from_args(&grant, cx.frame());
//! let command = args.first();               // the subcommand, or a top-level flag
//! let json = args.switch(&["--json"])?;     // --json
//! let relation = args.value("--relation")?; // --relation r, --relation=r
//! let rules = args.positional();            // the first positional
//! let paths = args.finish()?;               // the rest, or the first unread flag
//! ```

use core::alloc::Allocator;
use core::fmt;

use blaze_own::Vec;

/// The arguments after the program name, each taken once by the command's parser.
pub struct Args<'a, A: Allocator> {
    /// The arguments in order; `None` once taken (and for the `--` itself).
    items: Vec<Option<&'a str>, A>,
    /// Where `--` was (else the end): from there on nothing is a flag.
    flags_end: usize,
}

impl<'a, A: Allocator> Args<'a, A> {
    /// The program's arguments after its name, from bstd's command-line capability.
    pub fn from_args(args: &'a std::args::Args, alloc: A) -> Self {
        Self::new(args.each().skip(1), alloc)
    }

    /// `args` (the program's name not among them), in `alloc`.
    pub fn new(args: impl IntoIterator<Item = &'a str>, alloc: A) -> Self {
        let mut items = Vec::new_in(alloc);
        for arg in args {
            items.push(Some(arg));
        }
        let flags_end = items.iter().position(|it| *it == Some("--"));
        let flags_end = flags_end.map_or(items.len(), |at| {
            items[at] = None;
            at
        });
        Self { items, flags_end }
    }

    /// The first argument, flag or not, taken: where a command reads its subcommand.
    pub fn first(&mut self) -> Option<&'a str> {
        self.items.iter_mut().find_map(Option::take)
    }

    /// Whether the switch was given under any of `names`, each spelled in full (`--json`, `-h`).
    ///
    /// # Errors
    ///
    /// [`ArgError::Repeated`] when given twice, [`ArgError::UnexpectedValue`] for `--json=x`.
    pub fn switch(&mut self, names: &[&str]) -> Result<bool, ArgError<'a>> {
        let mut found = false;
        for item in &mut self.items[..self.flags_end] {
            let Some(arg) = *item else { continue };
            let flag = arg.split_once('=').map_or(arg, |(flag, _)| flag);
            if !names.contains(&flag) {
                continue;
            }
            if flag != arg {
                return Err(ArgError::UnexpectedValue { flag });
            }
            if found {
                return Err(ArgError::Repeated { flag });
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
    /// [`ArgError::MissingValue`] for a last `--relation` or one followed by a flag,
    /// [`ArgError::Repeated`] when given twice.
    pub fn value(&mut self, name: &'a str) -> Result<Option<&'a str>, ArgError<'a>> {
        let mut found = None;
        for at in 0..self.flags_end {
            let Some(arg) = self.items[at] else { continue };
            let value = if arg == name {
                let next = self.items[at + 1..self.flags_end].first_mut().and_then(Option::take);
                match next {
                    Some(value) if !is_flag(value) => value,
                    _ => return Err(ArgError::MissingValue { flag: name }),
                }
            } else if let Some(value) = arg.strip_prefix(name).and_then(|it| it.strip_prefix('=')) {
                value
            } else {
                continue;
            };
            if found.is_some() {
                return Err(ArgError::Repeated { flag: name });
            }
            found = Some(value);
            self.items[at] = None;
        }
        Ok(found)
    }

    /// The first positional argument left (one not starting with `-`, or any after `--`), taken.
    pub fn positional(&mut self) -> Option<&'a str> {
        let flags_end = self.flags_end;
        let (_, item) = self
            .items
            .iter_mut()
            .enumerate()
            .find(|(at, item)| item.is_some_and(|arg| *at > flags_end || !is_flag(arg)))?;
        item.take()
    }

    /// The positional arguments left, in order.
    ///
    /// # Errors
    ///
    /// [`ArgError::UnknownFlag`] naming the first flag no reader took.
    pub fn finish(self) -> Result<impl Iterator<Item = &'a str>, ArgError<'a>> {
        let unread = self.items[..self.flags_end].iter().flatten().find(|arg| is_flag(arg));
        if let Some(&flag) = unread {
            return Err(ArgError::UnknownFlag { flag });
        }
        Ok(self.items.into_iter().flatten())
    }
}

fn is_flag(arg: &str) -> bool {
    arg.starts_with('-') && arg != "-"
}

/// A command line its command does not accept, naming the argument (lent from the line).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ArgError<'a> {
    UnknownFlag { flag: &'a str },
    MissingValue { flag: &'a str },
    UnexpectedValue { flag: &'a str },
    Repeated { flag: &'a str },
    /// No subcommand was given; `commands` lists the ones there are.
    MissingCommand { commands: &'static str },
    UnknownCommand { name: &'a str, commands: &'static str },
    /// A required positional (`what`, as the usage line names it) is missing.
    Missing { what: &'static str },
    /// A positional argument the command takes none of.
    Unexpected { arg: &'a str },
}

impl fmt::Display for ArgError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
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

/// `core::error::Error` asks for `Debug`: the same words as `Display`.
impl fmt::Debug for ArgError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl core::error::Error for ArgError<'_> {}

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use super::{ArgError, Args};

    fn args<'a>(line: &'a [&'a str]) -> Args<'a, Alloc<'static>> {
        Args::new(line.iter().copied(), blaze_own::testing::heap().alloc())
    }

    #[test]
    fn reads_flags_values_and_positionals_in_any_order() -> Result<(), ArgError<'static>> {
        let mut line = args(&["query", "r.astlog", "--json", "src", "--relation=x", "--", "--y"]);
        assert_eq!(line.first(), Some("query"));
        assert!(line.switch(&["--json"])?);
        assert!(!line.switch(&["--write"])?);
        assert_eq!(line.value("--relation")?, Some("x"));
        assert_eq!(line.positional(), Some("r.astlog"));
        assert!(line.finish()?.eq(["src", "--y"]));
        let mut spaced = args(&["--relation", "x", "p"]);
        assert_eq!(spaced.value("--relation")?, Some("x"));
        assert!(spaced.finish()?.eq(["p"]));
        Ok(())
    }

    #[test]
    fn refusals_name_the_flag() {
        let unknown = args(&["p", "--jsn"]).finish().err();
        assert_eq!(unknown, Some(ArgError::UnknownFlag { flag: "--jsn" }));
        let missing = args(&["--relation"]).value("--relation");
        assert!(matches!(missing, Err(ArgError::MissingValue { .. })));
        let valued = args(&["--json=1"]).switch(&["--json"]);
        assert!(matches!(valued, Err(ArgError::UnexpectedValue { .. })));
        let twice = args(&["--json", "--json"]).switch(&["--json"]);
        assert!(matches!(twice, Err(ArgError::Repeated { .. })));
    }
}
