//! Which package names cargo accepts: `cargo-util-schemas`' `restricted_names.rs` of cargo 1.99.0
//! (5f94df4789), `validate_package_name`. Moved here from blaze-resolve's `names.rs` when that
//! crate was deleted, so `cargo new`'s check (blaze-new) has a home on the bare crate.
//!
//! A package name is one or more `::`-separated parts, each a Unicode identifier that may also
//! hold `-` and does not start with a digit. Nothing is allocated: the error borrows the name.

use core::fmt;

/// What is wrong with a name, without the name (`Copy`, for a caller that keeps its own copy of
/// the name and pairs them again in a [`NameError`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NameFault {
    /// The name, or one of its `::`-separated parts, is empty.
    Empty,
    /// It starts with an ASCII digit.
    Digit(char),
    /// Its first character is no `XID_Start` and no `_`.
    Start(char),
    /// A later character is no `XID_Continue` and no `-`.
    Continue(char),
}

/// A package name cargo refuses: the name as given, and why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NameError<'n> {
    pub name: &'n str,
    pub fault: NameFault,
}

/// Checks `name` as cargo's `validate_package_name` does.
pub fn package_name(name: &str) -> Result<(), NameError<'_>> {
    for part in name.split("::") {
        if let Err(fault) = part_fault(part) {
            return Err(NameError { name, fault });
        }
    }
    Ok(())
}

fn part_fault(part: &str) -> Result<(), NameFault> {
    let mut chars = part.chars();
    let Some(first) = chars.next() else {
        return Err(NameFault::Empty);
    };
    if first.is_ascii_digit() {
        return Err(NameFault::Digit(first));
    }
    if !(blaze_unicode::is_xid_start(first) || first == '_') {
        return Err(NameFault::Start(first));
    }
    for ch in chars {
        if !(blaze_unicode::is_xid_continue(ch) || ch == '-') {
            return Err(NameFault::Continue(ch));
        }
    }
    Ok(())
}

/// cargo's words: `package name cannot be empty`, else
/// ``invalid character `C` in package name: `NAME`, REASON``.
impl fmt::Display for NameError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (ch, reason) = match self.fault {
            NameFault::Empty => return f.write_str("package name cannot be empty"),
            NameFault::Digit(ch) => (ch, "the name cannot start with a digit"),
            NameFault::Start(ch) => {
                (ch, "the first character must be a Unicode XID start character (most letters or `_`)")
            }
            NameFault::Continue(ch) => {
                (ch, "characters must be Unicode XID characters (numbers, `-`, `_`, or most letters)")
            }
        };
        write!(f, "invalid character `{ch}` in package name: `{}`, {reason}", self.name)
    }
}

impl core::error::Error for NameError<'_> {}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use super::{NameError, NameFault, package_name};

    #[test]
    fn package_names_as_cargo_reads_them() {
        for ok in ["serde", "serde_json", "tokio-util", "_x", "é", "a::b"] {
            assert_eq!(package_name(ok), Ok(()), "{ok}");
        }
        for (bad, fault) in [
            ("", NameFault::Empty),
            ("a::", NameFault::Empty),
            ("1x", NameFault::Digit('1')),
            ("-x", NameFault::Start('-')),
            ("a.b", NameFault::Continue('.')),
            ("a b", NameFault::Continue(' ')),
            ("a+b", NameFault::Continue('+')),
        ] {
            assert_eq!(package_name(bad), Err(NameError { name: bad, fault }), "{bad}");
        }
        // The message cargo prints, word for word (as blaze-resolve's test held it).
        assert_eq!(
            package_name("1x").map_err(|error| error.to_string()),
            Err("invalid character `1` in package name: `1x`, the name cannot start with a digit".to_string())
        );
        assert_eq!(package_name("").map_err(|error| error.to_string()), Err("package name cannot be empty".to_string()));
    }
}
