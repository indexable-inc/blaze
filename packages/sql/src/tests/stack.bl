//! A test-only measure of the stack a call uses. Every recursive function of the checker calls
//! [`touch`] on entry when native TLS is available. Each thread tracks its own stack.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::cell::Cell;

use crate::parse::STACK_MOST;

#[thread_local]
static LOW: Cell<usize> = Cell::new(usize::MAX);

/// Records the address of this frame if it is the lowest seen on this thread since [`measure`]
/// began. The stack grows down on every target blaze builds for.
#[inline(never)]
pub(crate) fn touch() {
    let here = 0u8;
    let at = core::ptr::addr_of!(here).addr();
    LOW.set(LOW.get().min(at));
}

/// Record all missed probes and budget overruns so one failure shows every affected phase.
#[inline(never)]
pub(crate) fn measure<R>(
    failures: &mut Vec<String>,
    name: &str,
    phase: &str,
    f: impl FnOnce() -> R,
) -> R {
    let here = 0u8;
    let top = core::ptr::addr_of!(here).addr();
    LOW.set(usize::MAX);
    let result = f();
    let bytes = top.saturating_sub(LOW.get());
    if bytes == 0 {
        failures.push(format!("{name} {phase}: no probe below the measuring frame"));
    } else if bytes > STACK_MOST {
        failures.push(format!("{name} {phase}: {bytes} bytes, over {STACK_MOST}"));
    }
    result
}
