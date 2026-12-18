//! Standalone formatter and sibling entry point for `blaze fmt`.

#![forbid(unsafe_code)]

use std::ffi::{OsStr, OsString};
use std::io::Write;

fn normalize_fmt_args(raw: impl Iterator<Item = OsString>) -> Result<Vec<String>, OsString> {
    let mut args = raw.skip(1).peekable();
    drop(args.next_if_eq(OsStr::new("fmt")));
    args.map(OsString::into_string).collect()
}

fn main() {
    let args = match normalize_fmt_args(std::env::args_os()) {
        Ok(args) => args,
        Err(bad) => {
            writeln!(std::io::stderr(), "blaze-fmt: non-UTF-8 argument {bad:?}")
                .unwrap_or_default();
            std::process::exit(2);
        }
    };
    let code = blaze_fmt::command::main(args, blaze_own::Heap::process().alloc());
    std::process::exit(code);
}

#[cfg(test)]
mod tests {
    use std::ffi::OsString;

    use super::normalize_fmt_args;

    fn normalize(args: &[&str]) -> Result<Vec<String>, OsString> {
        normalize_fmt_args(args.iter().copied().map(OsString::from))
    }

    #[test]
    fn direct_and_forwarded_args_agree() -> Result<(), OsString> {
        let expected = ["--check", "src/lib.rs"];
        assert_eq!(
            normalize(&["blaze-fmt", "--check", "src/lib.rs"])?,
            expected
        );
        assert_eq!(
            normalize(&["blaze-fmt", "fmt", "--check", "src/lib.rs"])?,
            expected
        );
        assert!(normalize(&["blaze-fmt"])?.is_empty());
        assert!(normalize(&["blaze-fmt", "fmt"])?.is_empty());
        Ok(())
    }

    #[test]
    fn only_one_leading_fmt_is_consumed() -> Result<(), OsString> {
        assert_eq!(normalize(&["blaze-fmt", "fmt", "fmt"])?, ["fmt"]);
        assert_eq!(
            normalize(&["blaze-fmt", "-p", "fmt", "--", "fmt"])?,
            ["-p", "fmt", "--", "fmt"]
        );
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn non_utf8_argument_returns_original_bytes() {
        use std::os::unix::ffi::OsStringExt;

        let bad = OsString::from_vec(vec![0xff]);
        let args = [
            OsString::from("blaze-fmt"),
            OsString::from("fmt"),
            bad.clone(),
        ];
        assert_eq!(normalize_fmt_args(args.into_iter()), Err(bad));
    }
}
