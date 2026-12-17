//! A stack of indices with lock-free pushes and one popper at a time. A removed link can
//! immediately be reused in a different index space (a chunk's arena chain). Even a failed
//! compare-and-swap would be too late to protect a batch walk through such a link.
//! While a popper walks, pushes can only prepend, so no observed link can be reused and the
//! head cannot return to its old value. No wrapping generation counter is needed.

use blaze_own::spin::{SPIN_ROUNDS, SpinMutex, SpinMutexOpts};

use crate::sync::{OsYield, atomic::{AtomicU32, Ordering}};

mod links;

pub(crate) use links::LinkTable;

/// The empty index: no slot is numbered `u32::MAX`.
pub(crate) const NONE: u32 = u32::MAX;

/// The side table of links.
pub(crate) trait Links {
    /// The link of `index`, which the caller has made exist (committed) before pushing it.
    fn link(&self, index: u32) -> &AtomicU32;
}

/// 128-byte cache-line padded stack head so concurrent push/pop traffic on one stack
/// never false-shares cache lines with adjacent stacks, counters, or carved cursors (rule 86).
#[repr(align(128))]
pub(crate) struct Stack {
    head: AtomicU32,
    popper: SpinMutex<(), OsYield>,
}

const _: () = assert!(core::mem::align_of::<Stack>() == 128);

impl Stack {
    pub(crate) const fn new() -> Stack {
        Stack {
            head: AtomicU32::new(NONE),
            popper: SpinMutex::new(SpinMutexOpts {
                name: "blaze-mem stack pop",
                value: (),
                yielder: OsYield,
                rounds: SPIN_ROUNDS,
            }),
        }
    }

    /// Pushes `item`, which no one else holds or has on any stack.
    pub(crate) fn push(&self, item: u32, links: &impl Links) {
        self.push_chain(item, item, links);
    }

    /// Pops the top item, which the caller then holds alone.
    pub(crate) fn pop(&self, links: &impl Links) -> Option<u32> {
        let mut out = [NONE];
        let taken = self.pop_some(links, &mut out);
        let [item] = out;
        (taken != 0).then_some(item)
    }

    /// Pushes `items` (none on any stack, held by the caller alone) with one compare-and-swap,
    /// `items[0]` on top.
    pub(crate) fn push_all(&self, items: &[u32], links: &impl Links) {
        let Some((&first, rest)) = items.split_first() else { return };
        let mut last = first;
        for &next in rest {
            debug_assert_ne!(last, NONE);
            links.link(last).store(next, Ordering::Relaxed);
            last = next;
        }
        self.push_chain(first, last, links);
    }

    /// Pushes the chain from `first` to `last` with one compare-and-swap, `first` on top: items
    /// none on any stack, held by the caller alone, each linked to the next through `links`
    /// already (`last`'s link is set here).
    pub(crate) fn push_chain(&self, first: u32, last: u32, links: &impl Links) {
        debug_assert!(first != NONE && last != NONE);
        let link = links.link(last);
        let mut head = self.head.load(Ordering::Relaxed);
        loop {
            link.store(head, Ordering::Relaxed);
            // Release publishes the links and payloads of the entire chain.
            match self.head.compare_exchange_weak(
                head,
                first,
                Ordering::Release,
                Ordering::Relaxed,
            ) {
                Ok(_) => return,
                Err(now) => head = now,
            }
        }
    }

    /// Pops up to `out.len()` items from the top under one pop guard, top first, which
    /// the caller then holds alone. How many it popped.
    pub(crate) fn pop_some(&self, links: &impl Links, out: &mut [u32]) -> usize {
        let Some((first, rest)) = out.split_first_mut() else { return 0 };
        let _popper = self.popper.lock().unwrap_or_else(|stuck| {
            panic!("{} stalled after {} yields", stuck.name, stuck.rounds)
        });
        let mut head = self.head.load(Ordering::Acquire);
        loop {
            if head == NONE {
                return 0;
            }
            *first = head;
            let mut taken = 1;
            let mut next = links.link(head).load(Ordering::Relaxed);
            for slot in rest.iter_mut() {
                if next == NONE {
                    break;
                }
                *slot = next;
                taken += 1;
                next = links.link(next).load(Ordering::Relaxed);
            }
            match self.head.compare_exchange_weak(
                head,
                next,
                Ordering::Acquire,
                Ordering::Acquire,
            ) {
                Ok(_) => return taken,
                Err(now) => head = now,
            }
        }
    }

    /// Empties the stack and returns its top, the rest linked from it through `links` down to
    /// [`NONE`]: with `&mut`, no other thread pushes or pops, so no compare-and-swap.
    pub(crate) fn take_all(&mut self) -> u32 {
        core::mem::replace(self.head.get_mut(), NONE)
    }
}
