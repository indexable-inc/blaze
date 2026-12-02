//! What rust-analyzer's crates took from their "missing batteries", kept only while a caller
//! is left: a crate D172 deletes. Every item with no caller is gone; what is left, by where it
//! goes:
//!
//! - core already, moves to its callers or to bstd as is: [`Either`], [`iter`] but its
//!   allocating adaptors, the macros, [`is_ci`], [`assert`]'s `always!` and `never!`.
//! - [`ensure_sufficient_stack`] and the thread-local fiber limit (`stacker` is gone):
//!   remaining callers are vendored trait-solver crates and blaze-graph's scheduler; rule 18
//!   replaces it with recursion bounds (tools/ratchets/recursion.txt), not a new home.
//! - test drivers on std (a child process, a thread-local lend, a panic's text, a text's
//!   indent): [`JodChild`], [`child`], [`lend`], [`panic_text`], [`trim_indent`].
//! - [`myers`]: its one caller (tools/astlog's edit-applier) moves to `bstd::diff`.

// `#[expect(blaze::..)]` names blaze's own lints; inert under rustc.
#![feature(register_tool)]
#![register_tool(blaze)]

use core::ops;

mod macros;

pub mod assert;
pub mod child;
pub mod either;
pub mod iter;
pub mod lend;
pub mod myers;

pub use either::Either;
pub use lend::lend;

#[inline(always)]
pub const fn is_ci() -> bool {
    option_env!("CI").is_some()
}

/// Runs `f` directly on the current stack.
///
/// Previously grew a new stack segment via `stacker`; `stacker` has been removed in favour of
/// explicit recursion bounds (rule 18) and the 16 MiB native fiber stack. Kept as a pass-through
/// while vendored trait-solver crates and `blaze-graph` still call it.
#[cfg(not(target_family = "wasm"))]
#[inline(always)]
pub fn ensure_sufficient_stack<R>(f: impl FnOnce() -> R) -> R {
    f()
}

thread_local! {
    static FIBER_STACK_LIMIT: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// The lowest usable address of the fiber stack this thread runs now; 0 on the thread's own
/// stack. `inline(never)`: a job can resume on another thread after a wait, and an inlined
/// thread-local's address could be kept across it.
#[inline(never)]
pub fn fiber_stack_limit() -> usize {
    FIBER_STACK_LIMIT.get()
}

/// Sets [`fiber_stack_limit`]; `inline(never)` for the same reason.
#[inline(never)]
pub fn set_fiber_stack_limit(limit: usize) {
    FIBER_STACK_LIMIT.set(limit);
}

/// Where this frame's memory is: on wasm, the shadow stack in linear memory (an address-taken
/// local lives there).
#[cfg(target_family = "wasm")]
#[inline(always)]
fn stack_pointer() -> usize {
    let here = 0u8;
    core::ptr::addr_of!(here).addr()
}

/// On wasm a fiber's stack is linear memory with no guard below it (blaze-graph's
/// `sched::stack`), and nothing can grow it: a call that would leave less than the red zone of
/// a fiber's stack stops with a panic naming how much is left, instead of running on into the
/// memory below. wasm32-wasip1 builds with panic=abort (its target spec's `panic-strategy`), so
/// that panic aborts the whole seed, naming it, rather than failing one job: rule 20 can't hold
/// there until blaze's wasm codegen supports exception handling (docs/future/bootstrap.md, "Fibers
/// in the seed"). Off a fiber (limit 0) it runs as is: the module's own stack is the linker's
/// ("Stack in the seed").
#[cfg(target_family = "wasm")]
pub fn ensure_sufficient_stack<R>(f: impl FnOnce() -> R) -> R {
    const RED_ZONE: usize = if cfg!(debug_assertions) { 1024 * 1024 } else { 100 * 1024 };
    let limit = fiber_stack_limit();
    if limit != 0 {
        let left = stack_pointer().saturating_sub(limit);
        assert!(
            left >= RED_ZONE,
            "a fiber's stack is used up: {left} bytes left above its limit {limit:#x}, the red zone is {RED_ZONE}, and a wasm fiber's stack cannot grow"
        );
    }
    f()
}

/// The text a panic was raised with, as `catch_unwind` or a joined thread hands its payload:
/// `panic!`'s `&'static str` or formatted `String`. `None` for any other payload.
// dyn: a panic's payload, read once per panic caught
pub fn panic_text(payload: &(dyn core::any::Any + Send)) -> Option<&str> {
    match payload.downcast_ref::<&'static str>() {
        Some(text) => Some(text),
        None => payload.downcast_ref::<String>().map(String::as_str),
    }
}

#[must_use]
pub fn trim_indent(mut text: &str) -> String {
    if text.starts_with('\n') {
        text = &text[1..];
    }
    let indent = indent_of(text);
    text.split_inclusive('\n')
        .map(
            |line| {
                if line.len() <= indent { line.trim_start_matches(' ') } else { &line[indent..] }
            },
        )
        .collect()
}

#[must_use]
fn indent_of(text: &str) -> usize {
    text.lines()
        .filter(|it| !it.trim().is_empty())
        .map(|it| it.len() - it.trim_start().len())
        .min()
        .unwrap_or(0)
}

/// A [`std::process::Child`] wrapper that will kill the child on drop.
#[cfg_attr(not(target_family = "wasm"), repr(transparent))]
#[derive(Debug)]
pub struct JodChild(pub std::process::Child);

impl ops::Deref for JodChild {
    type Target = std::process::Child;
    fn deref(&self) -> &std::process::Child {
        &self.0
    }
}

impl ops::DerefMut for JodChild {
    fn deref_mut(&mut self) -> &mut std::process::Child {
        &mut self.0
    }
}

impl Drop for JodChild {
    fn drop(&mut self) {
        _ = self.0.kill();
        _ = self.0.wait();
    }
}

impl JodChild {
    #[must_use]
    #[cfg(not(target_family = "wasm"))]
    pub fn into_inner(self) -> std::process::Child {
        // SAFETY: repr transparent, except on WASM
        unsafe { core::mem::transmute::<Self, std::process::Child>(self) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ensure_sufficient_stack_runs_directly_and_keeps_fiber_limit() {
        assert_eq!(ensure_sufficient_stack(|| 42), 42);
        #[cfg(not(target_family = "wasm"))]
        {
            set_fiber_stack_limit(4096);
            assert_eq!(ensure_sufficient_stack(fiber_stack_limit), 4096);
            let unwound =
                std::panic::catch_unwind(|| ensure_sufficient_stack(|| panic!("inside")));
            assert!(unwound.is_err());
            assert_eq!(fiber_stack_limit(), 4096);
            set_fiber_stack_limit(0);
        }
    }

    #[test]
    fn test_trim_indent() {
        assert_eq!(trim_indent(""), "");
        assert_eq!(
            trim_indent(
                "
            hello
            world
"
            ),
            "hello\nworld\n"
        );
        assert_eq!(
            trim_indent(
                "
            hello
            world"
            ),
            "hello\nworld"
        );
        assert_eq!(trim_indent("    hello\n    world\n"), "hello\nworld\n");
        assert_eq!(
            trim_indent(
                "
            fn main() {
                return 92;
            }
        "
            ),
            "fn main() {\n    return 92;\n}\n"
        );
    }

    #[test]
    fn test_indent_of() {
        assert_eq!(indent_of(""), 0);
        assert_eq!(indent_of(" "), 0);
        assert_eq!(indent_of(" x"), 1);
        assert_eq!(indent_of(" x\n"), 1);
        assert_eq!(indent_of(" x\ny"), 0);
        assert_eq!(indent_of(" x\n y"), 1);
        assert_eq!(indent_of(" x\n  y"), 1);
        assert_eq!(indent_of("  x\n  y"), 2);
        assert_eq!(indent_of("  x\n  y\n"), 2);
        assert_eq!(indent_of("  x\n\n  y\n"), 2);
    }

    #[test]
    fn panic_text_is_the_copies_it_replaced() {
        // blaze-engine's and hir-ty-codegen's copy, which looked for a `String` first.
        fn kept(panic: &(dyn std::any::Any + Send)) -> Option<&str> {
            panic
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| panic.downcast_ref::<&str>().copied())
        }
        let payloads: [Box<dyn std::any::Any + Send>; 6] = [
            Box::new("static text"),
            Box::new(String::from("formatted 7")),
            Box::new(String::new()),
            Box::new(7u32),
            Box::new(Box::new("boxed") as Box<dyn std::any::Any + Send>),
            Box::new(()),
        ];
        for payload in &payloads {
            assert_eq!(panic_text(&**payload), kept(&**payload));
        }
        let caught = std::panic::catch_unwind(|| -> u8 { panic!("caught {}", 7) }).unwrap_err();
        assert_eq!(panic_text(&*caught), Some("caught 7"));
    }
}
