//! What may be done with an error (docs/plan/design/errors-must-be-handled.md): propagate it
//! (`?`, returned), match it by variant, or hand it to the one sink, [`ignored`], with a reason.
//! Nothing else drops one: `.ok()`, `let _ =`, `unwrap_or_default()`, `unwrap_or_else(|_| ..)`,
//! `Err(_) =>` and `if let Ok(..)` with no `else` are what the lint `blaze::discarded_error`
//! finds (blaze-lint `discarded_error.rs`), and on an error type marked `#[blaze::must_handle]`
//! what the checker refuses (the spec, "The checker rule").
//!
//! Two forms stand in for the discarding ones:
//!
//! - [`Absent::absent_if`]: the named variants become `None`, every other error stays an error.
//!   `fs.metadata(path).absent_if(|e| matches!(e, FsError::NotFound { .. }))?` is "a file that
//!   is not there is no answer", where `.ok()` was "any failure is no answer" (the stat read as
//!   mtime 0 that let gc delete a live run's files).
//! - [`ignored`]: the one place an error is dropped on purpose. It takes a reason of the crate's
//!   own [`Why`] enum and records one event on the profile ring (blaze-trace, target
//!   [`TARGET`], fields `why`, `file`, `line`), so every ignored error is in the run's profile
//!   by reason and place, and `rg 'ignored\('` lists every one in the tree.
//!
//! Start a trail on a raw result with [`TrailResultExt::with_trail_lazy`].
//! Append to a traced result with [`TracedResultExt::note`] or use [`with_scope`]
//! for context shared by several `?` calls. All three build fields only on failure.
//! [`Traced::into_domain`] keeps the typed cause through translation. Render
//! the boundary error and its ID with [`render_agent`] or [`render_human`].

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(allocator_ext, custom_inner_attributes, register_tool)]
#![register_tool(blaze)]

use core::panic::Location;

mod collect;
mod meta;
mod render;
mod trail;

pub use collect::{ErrorBag, Traced, TracedResultExt, TrailResultExt, collect_all, with_scope};
pub use meta::{ErasedError, ErrorFix, ErrorMeta, Fault, FieldValue, FieldVisitor, Retry, TrailField};
pub use render::{render_agent, render_human};
pub use trail::{ErrorTrail, TrailCheckpoint, TrailError, TrailFrame, TrailId};

#[cfg(test)]
mod trail_tests;

/// The profile ring's target an ignored error is recorded under.
pub const TARGET: &str = "blaze::ignored";

/// A reason an error is ignored: each crate names its own as an enum, one variant per reason,
/// so the reasons of a crate are in one place and a profile row names one of them.
///
/// ```ignore
/// #[derive(Clone, Copy)]
/// enum Ignore { CloseAfterCommit }
/// impl bstd::error::Why for Ignore {
///     fn id(self) -> &'static str {
///         match self {
///             Ignore::CloseAfterCommit => "close-after-commit: the data is durable; a failed close loses nothing",
///         }
///     }
/// }
/// ```
pub trait Why: Copy {
    /// The reason in words: its first word a stable id (`close-after-commit`), then why the
    /// error changes nothing the program goes on to do.
    fn id(self) -> &'static str;
}

/// Drops `err` on purpose, for `why`: one event on the profile ring naming the reason and the
/// caller's place. The one sink for an error: no other form drops one (the module's doc).
///
/// Under the checker this is the function that consumes a `#[blaze::must_handle]` value
/// (`#[blaze::consumes]`): its parameter is not must-handle in its body.
#[track_caller]
#[blaze::consumes]
pub fn ignored<E, W: Why>(err: E, why: W) {
    let at = Location::caller();
    blaze_trace::info!(target: TARGET, why = why.id(), file = at.file(), line = at.line(), "an error was ignored");
    drop(err);
}

/// `absent_if` on a `Result`: the error variants a caller means as "no answer" turned into
/// `None`, every other error kept.
pub trait Absent<#[blaze::linear] T, #[blaze::linear] E> {
    /// `Ok(v)` is `Ok(Some(v))`; an `Err(e)` that `absent` holds for is `Ok(None)`; any other
    /// `Err(e)` stays `Err(e)`. `absent` names variants (`|e| matches!(e, E::NotFound { .. })`):
    /// a predicate that holds for every error is `.ok()` again, which the lint finds.
    fn absent_if(#[blaze::consumes] self, absent: impl FnOnce(&E) -> bool) -> Result<Option<T>, E>;
}

impl<#[blaze::linear] T, #[blaze::linear] E> Absent<T, E> for Result<T, E> {
    #[inline]
    fn absent_if(#[blaze::consumes] self, absent: impl FnOnce(&E) -> bool) -> Result<Option<T>, E> {
        match self {
            Ok(value) => Ok(Some(value)),
            Err(e) if absent(&e) => Ok(None),
            Err(e) => Err(e),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Absent, Why, ignored};

    #[derive(Debug, PartialEq, Eq)]
    enum Probe {
        NotFound,
        Denied,
    }

    #[derive(Clone, Copy)]
    enum Ignore {
        Planted,
    }

    impl Why for Ignore {
        fn id(self) -> &'static str {
            match self {
                Ignore::Planted => "planted: the test's own error",
            }
        }
    }

    fn not_found(e: &Probe) -> bool {
        matches!(e, Probe::NotFound)
    }

    /// The named variant becomes `None`; the other error stays an error; a value stays a value.
    /// Removing the `Err(e) if absent(&e)` arm flips the first assertion (NotFound stays Err);
    /// replacing the last arm by `Err(_) => Ok(None)` flips the second (Denied becomes None).
    #[test]
    fn absent_if_turns_only_the_named_variants_into_none() {
        assert_eq!(Err::<u8, Probe>(Probe::NotFound).absent_if(not_found), Ok(None));
        assert_eq!(Err::<u8, Probe>(Probe::Denied).absent_if(not_found), Err(Probe::Denied));
        assert_eq!(Ok::<u8, Probe>(7).absent_if(not_found), Ok(Some(7)));
    }

    /// The predicate is not asked about a value.
    #[test]
    fn absent_if_asks_nothing_of_a_value() {
        let asked = core::cell::Cell::new(false);
        let got = Ok::<u8, Probe>(1).absent_if(|_| {
            asked.set(true);
            true
        });
        assert_eq!(got, Ok(Some(1)));
        assert!(!asked.get());
    }

    /// `ignored` takes the error by value and its reason; it returns nothing to branch on.
    #[test]
    fn ignored_takes_the_error_and_its_reason() {
        ignored(Probe::Denied, Ignore::Planted);
        assert_eq!(Ignore::Planted.id().split(':').next(), Some("planted"));
    }
}
