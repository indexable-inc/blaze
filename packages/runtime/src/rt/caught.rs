//! A test's panic as a value: `blaze_runtime::test::catch`, `expect_panic` and [`Caught`] (packages/test_kit/src/lib.rs
//! has the surface's doc and its table). Here because it names Rust std's unwinding and panic
//! hook, which only this module (`rt`) may (S4's ban list).
//!
//! The panic's own output is suppressed inside a `catch`, so a test needs no `set_hook`: on its
//! first call `catch` installs one hook for the process, wrapping the hook that was there (std's
//! default, or a runner's). While a thread is inside a `catch` (a depth on that thread, so
//! nested catches and other threads' tests are each their own), the hook records the panic's
//! place for the [`Caught`] and writes nothing; outside one it hands the panic to the hook it
//! wrapped, unchanged, so an uncaught panic still prints `thread '..' panicked at ..`, which
//! `blaze test` reads to judge `#[should_panic]` (blaze-cli test_drive.rs `parse_panic_header`).
//!
//! What this does not cover, named: a panic on another thread the body started prints (its
//! thread is not inside a catch); a hook set later by someone else (blaze-sim's `check` sets
//! one for its run and restores the one it took) replaces this one while it is set; a panic
//! while panicking, or under `panic = "abort"`, ends the process, as it does under std's
//! `catch_unwind`.
//!
//! The one process-wide hook and the per-thread depth are state outside any value, which runtime
//! otherwise never keeps: Rust std's hook is process-wide by its design, and this is the form
//! libtest's own output capture takes. It exists only with the `testing` feature (and runtime's own
//! tests), never in a shipped program.

use core::cell::Cell;

use super::std::{
    any::Any,
    boxed::Box,
    panic::{self, AssertUnwindSafe, PanicHookInfo},
    string::String,
    sync::Once,
    thread_local,
};

use blaze_text::{Put, Show, Writes as _};

/// The marker a cut file name ends with.
const CUT: &str = " [cut]";

// ---------------------------------------------------------------------------------------------
// The fixed sink that cuts.

/// Up to `N` bytes of text on the stack that keeps the longest whole-character start of what
/// was written, and says it cut ([`Clip::is_cut`]).
/// Unlike blaze-own's `FixedString`, which refuses a write that does not fit whole, a line of
/// output keeps as much as fits; everything written after the cut is dropped, so the text is
/// always a true start of the line, never one with a hole.
#[derive(Clone, Copy)]
struct Clip<const N: usize> {
    bytes: [u8; N],
    len: usize,
    cut: bool,
}

impl<const N: usize> Clip<N> {
    const fn new() -> Clip<N> {
        Clip { bytes: [0; N], len: 0, cut: false }
    }

    /// The kept text.
    fn as_str(&self) -> &str {
        match core::str::from_utf8(&self.bytes[..self.len]) {
            Ok(text) => text,
            Err(_) => unreachable!("a Clip copies whole characters only"),
        }
    }

    /// Whether a write did not fit and the text is a start of what was written.
    const fn is_cut(&self) -> bool {
        self.cut
    }
}

impl<const N: usize> Put for Clip<N> {
    fn put_str(&mut self, text: &str) {
        if self.cut {
            return;
        }
        let room = N - self.len;
        let take = if text.len() <= room {
            text.len()
        } else {
            self.cut = true;
            let mut at = room;
            while !text.is_char_boundary(at) {
                at -= 1;
            }
            at
        };
        self.bytes[self.len..self.len + take].copy_from_slice(&text.as_bytes()[..take]);
        self.len += take;
    }
}

/// The bytes of a panic's file name a [`Caught`] keeps; a longer one is cut and says so
/// ([`At::cut`]).
pub const FILE: usize = 256;

/// Where a panic was raised, as the hook saw it.
#[derive(Clone, Copy)]
struct Spot {
    file: Clip<FILE>,
    line: u32,
    column: u32,
}

thread_local! {
    /// How many `catch`es this thread is inside.
    static QUIET: Cell<u32> = const { Cell::new(0) };
    /// The place of the last panic raised while this thread was inside a `catch`.
    static SPOT: Cell<Option<Spot>> = const { Cell::new(None) };
    /// How many panics the hook handed on to the hook it wrapped, on this thread: what the
    /// suppression tests read.
    #[cfg(test)]
    static LOUD: Cell<u32> = const { Cell::new(0) };
}

/// The hook is installed once for the process.
static HOOK: Once = Once::new();

fn install() {
    HOOK.call_once(|| {
        let before = panic::take_hook();
        panic::set_hook(Box::new(move |info: &PanicHookInfo<'_>| {
            if QUIET.with(Cell::get) > 0 {
                let spot = info.location().map(|at| {
                    let mut file = Clip::new();
                    file.put_str(at.file());
                    Spot { file, line: at.line(), column: at.column() }
                });
                SPOT.with(|kept| kept.set(spot));
                return;
            }
            #[cfg(test)]
            LOUD.with(|loud| loud.set(loud.get() + 1));
            before(info);
        }));
    });
}

/// A panic caught by [`catch`]: its payload, and where it was raised.
pub struct Caught {
    payload: Box<dyn Any + Send>,
    at: Option<Spot>,
}

/// Where a caught panic was raised.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct At<'c> {
    /// The source file as the panic's location names it (`crates/x/src/y.rs`); its first
    /// [`FILE`] bytes when [`At::cut`].
    pub file: &'c str,
    pub line: u32,
    pub column: u32,
    /// The file's name was longer than [`FILE`] bytes and `file` is its start.
    pub cut: bool,
}

impl Caught {
    /// The panic's message: the text of `panic!("..")` (a `&'static str` payload) or of a
    /// formatted `panic!("{x}")` (a `String` payload); empty when the payload is not text
    /// (`resume_unwind(Box::new(5))`, `panic_any(..)` of another type).
    pub fn message(&self) -> &str {
        if let Some(text) = self.payload.downcast_ref::<&'static str>() {
            return text;
        }
        if let Some(text) = self.payload.downcast_ref::<String>() {
            return text.as_str();
        }
        ""
    }

    /// Where the panic was raised; `None` when the runtime gave no location, or when the
    /// payload came by `resume_unwind` (which runs no hook) with no panic before it inside
    /// this `catch`.
    pub fn at(&self) -> Option<At<'_>> {
        self.at.as_ref().map(|spot| At { file: spot.file.as_str(), line: spot.line, column: spot.column, cut: spot.file.is_cut() })
    }

    /// The payload, for a test that asserts on a payload that is not text.
    pub fn payload(&self) -> &(dyn Any + Send) {
        &*self.payload
    }

    /// Raises the same panic again, as `std::panic::resume_unwind(payload)` does: for a test
    /// that caught a panic it did not expect.
    pub fn resume(self) -> ! {
        panic::resume_unwind(self.payload)
    }
}

/// `panicked at <file>:<line>:<column>: <message>` (no place when none was recorded).
impl Show for Caught {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("panicked");
        if let Some(at) = self.at() {
            out.str(" at ").str(at.file);
            if at.cut {
                out.str(CUT);
            }
            out.str(":").int(at.line).str(":").int(at.column);
        }
        out.str(": ").str(self.message());
    }
}

/// `body`'s value, or the panic it raised, with the panic's output suppressed (the module doc).
/// `body` is taken as unwind-safe: a test that looks at state a panic left half-written does so
/// on purpose (`std::panic::catch_unwind(AssertUnwindSafe(..))` is the form this replaces).
pub fn catch<R>(body: impl FnOnce() -> R) -> Result<R, Caught> {
    install();
    let before = SPOT.with(Cell::take);
    QUIET.with(|depth| depth.set(depth.get() + 1));
    let ran = panic::catch_unwind(AssertUnwindSafe(body));
    QUIET.with(|depth| depth.set(depth.get() - 1));
    let at = SPOT.with(|kept| kept.replace(before));
    match ran {
        Ok(value) => Ok(value),
        Err(payload) => Err(Caught { payload, at }),
    }
}

/// The panic `body` must raise, whose message contains `containing`; otherwise a panic at the
/// caller naming what came instead (a return, or a panic with other words). The panic's own
/// output is suppressed, as in [`catch`].
#[track_caller]
pub fn expect_panic<R>(body: impl FnOnce() -> R, containing: &str) -> Caught {
    match catch(body) {
        Err(caught) if caught.message().contains(containing) => caught,
        Err(caught) => panic!(
            "blaze_runtime::test::expect_panic: the body {}, whose message does not contain {containing:?}",
            blaze_text::Shown(&caught)
        ),
        Ok(_) => panic!("blaze_runtime::test::expect_panic: the body returned with no panic; a panic containing {containing:?} was expected"),
    }
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;

    use super::{Clip, LOUD, Put, catch, expect_panic};

    /// The cut: a write past the room keeps the longest whole-character start and says so;
    /// later writes are dropped. The control is the text that fits exactly.
    #[test]
    fn a_clip_cuts_at_a_character_and_says_so() {
        let mut fits = Clip::<4>::new();
        fits.put_str("abcd");
        assert_eq!((fits.as_str(), fits.is_cut()), ("abcd", false));
        let mut cut = Clip::<4>::new();
        // `é` is two bytes and would end at byte 5: the cut is before it, at 3.
        cut.put_str("abcé");
        cut.put_str("z");
        assert_eq!((cut.as_str(), cut.is_cut()), ("abc", true));
    }

    fn loud() -> u32 {
        LOUD.with(Cell::get)
    }

    #[test]
    fn a_value_passes_through_and_a_panic_is_caught_with_its_words_and_place() {
        assert_eq!(catch(|| 7u8).ok(), Some(7));
        let line = line!() + 1;
        let caught = catch(|| panic!("the words")).err().expect("a panic");
        assert_eq!(caught.message(), "the words");
        let at = caught.at().expect("a place");
        assert!(at.file.ends_with("caught.rs"), "{}", at.file);
        assert_eq!((at.line, at.cut), (line, false));
        let n = 3;
        assert_eq!(catch(|| panic!("formatted {n}")).err().expect("a panic").message(), "formatted 3");
    }

    /// A payload that is not text has the empty message; `resume_unwind` runs no hook, so no
    /// place is recorded for it.
    #[test]
    fn a_payload_that_is_not_text_has_no_message() {
        let caught = catch(|| super::panic::resume_unwind(super::Box::new(5u32))).err().expect("a panic");
        assert_eq!(caught.message(), "");
        assert_eq!(caught.payload().downcast_ref::<u32>(), Some(&5));
        assert!(caught.at().is_none());
    }

    /// Suppression: a panic inside `catch` reaches no other hook. The control is the same panic
    /// under std's `catch_unwind` alone, after the hook is installed: the hook hands it on (and
    /// it prints, once, in this test's output).
    #[test]
    fn a_caught_panic_is_silent_and_an_uncaught_one_is_not() {
        let before = loud();
        let _ = catch(|| panic!("silent"));
        assert_eq!(loud(), before, "a panic inside catch reached the wrapped hook");
        let _ = super::panic::catch_unwind(|| panic!("the control: printed by the wrapped hook"));
        assert_eq!(loud(), before + 1, "a panic outside catch must reach the wrapped hook");
    }

    /// Nested: the inner catch takes its own panic and place, and the outer still suppresses.
    #[test]
    fn nested_catches_each_take_their_own_panic() {
        let before = loud();
        let outer = catch(|| {
            let inner = catch(|| panic!("inner")).err().expect("the inner panic");
            assert_eq!(inner.message(), "inner");
            panic!("outer")
        });
        assert_eq!(outer.err().expect("the outer panic").message(), "outer");
        assert_eq!(loud(), before);
    }

    #[test]
    fn expect_panic_takes_the_panic_it_names_and_refuses_others() {
        assert_eq!(expect_panic(|| panic!("index 9 out of range"), "out of range").message(), "index 9 out of range");
        let other = catch(|| expect_panic(|| panic!("something else"), "out of range")).err().expect("a refusal");
        assert!(other.message().contains("does not contain \"out of range\""), "{}", other.message());
        assert!(other.message().contains("something else"), "{}", other.message());
        let none = catch(|| expect_panic(|| 1u8, "x")).err().expect("a refusal");
        assert!(none.message().contains("returned with no panic"), "{}", none.message());
    }
}
