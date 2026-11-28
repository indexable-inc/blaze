//! Operator-facing rendering for a Rust error and its source chain, and the command-line reader
//! ([`args`]) whose refusals it renders: the two ends of a command the person runs.
//!
//! On bstd's edition: nothing here allocates or prints. [`Chain`] writes an error and its sources
//! into the caller's sink; [`Failed`] is what a command's `main` returns when its body failed, a
//! `Display` that bstd's entry (`bstd::entry::Outcome` for `Result<T, E: Display>`) writes on
//! standard error before it exits `Status::FAILED`.

#![feature(allocator_api)]

use core::fmt;

pub mod args;

/// `error: source: deeper source`, without internal type or backtrace noise: suitable for
/// terminal errors and language-binding exceptions. Writes into the caller's sink; nothing is
/// allocated.
#[derive(Clone, Copy)]
pub struct Chain<'e>(pub &'e (dyn core::error::Error + 'static));

impl fmt::Display for Chain<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.0, f)?;
        let mut source = self.0.source();
        while let Some(cause) = source {
            f.write_str(": ")?;
            fmt::Display::fmt(cause, f)?;
            source = cause.source();
        }
        Ok(())
    }
}

/// A command's failure: its `prefix` (the command's name), then the error's [`Chain`]. A
/// blaze-edition `main` returns `Result<(), Failed<E>>` (`run().map_err(|error| Failed {
/// prefix: "astlog", error })`), and bstd's entry prints it and exits failed.
pub struct Failed<E> {
    pub prefix: &'static str,
    pub error: E,
}

impl<E: core::error::Error + 'static> fmt::Display for Failed<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.prefix)?;
        f.write_str(": ")?;
        fmt::Display::fmt(&Chain(&self.error), f)
    }
}

#[cfg(test)]
mod tests {
    use core::fmt;

    use bstd::boxed::Box;
    use bstd::mem::Alloc;

    use super::{Chain, Failed};

    struct Layer {
        message: &'static str,
        source: Option<Box<Layer, Alloc<'static>>>,
    }

    impl fmt::Debug for Layer {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(self.message)
        }
    }

    impl fmt::Display for Layer {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(self.message)
        }
    }

    impl core::error::Error for Layer {
        fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
            self.source.as_deref().map(|source| source as _)
        }
    }

    /// What `shown` writes, in a fixed buffer.
    fn written(shown: impl fmt::Display) -> bstd::text::FixedString<64> {
        let mut out = bstd::text::FixedString::<64>::new();
        fmt::Write::write_fmt(&mut out, format_args!("{shown}")).expect("fits in 64 bytes");
        out
    }

    #[test]
    fn renders_every_source_in_order() {
        let alloc = blaze_own::testing::heap().alloc();
        let leaf = Layer { message: "leaf", source: None };
        let middle = Layer { message: "middle", source: Some(Box::new_in(leaf, alloc)) };
        let error = Layer { message: "outer", source: Some(Box::new_in(middle, alloc)) };
        assert_eq!(written(Chain(&error)).as_str(), "outer: middle: leaf");
        assert_eq!(written(Failed { prefix: "astlog", error }).as_str(), "astlog: outer: middle: leaf");
    }
}
