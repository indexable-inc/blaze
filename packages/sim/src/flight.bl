//! Answers in flight: what a simulated host keeps between an effect and its completion, the
//! piece every simulation re-implemented by hand. Which due answer comes next is a choice on the
//! tape, calm being the one asked first, so a calm run is the quiet sequential one and a seeded
//! run reaches every order; a kill drops them all.

#![blaze::sans_io]

use blaze_own::{DropWith, cap::Vec, replace_linear};

use crate::tape::Tape;

#[cfg(test)]
mod tests;

/// The label of `Flight::deliver`'s draw, which a failing case's report shows beside the choice.
const DELIVER: &str = "deliver";

/// Virtual nanoseconds.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct Nanos(pub u64);

/// A bug a control plants in `Flight::deliver`, for a test's oracle to catch.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// The delivered answer is taken out with `swap_remove`, which moves the last asked into
    /// its place.
    SwapRemove,
}

/// Answers asked for and not yet delivered: what a simulated host keeps between an effect and
/// its completion. Its answers live in the test root ([`crate::Root`]).
pub struct Flight<T> {
    /// Each answer with the time it is due, in the order asked.
    waiting: Vec<(Nanos, T)>,
    #[cfg(test)]
    plant: Plant,
}

impl<T> Drop for Flight<T> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.waiting, Vec::new()).drop_with(crate::root_alloc());
    }
}

impl<T> Flight<T> {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn new() -> Flight<T> {
        Flight {
            waiting: Vec::new(),
            #[cfg(test)]
            plant: Plant::None,
        }
    }

    /// `new` with a bug planted, for a control.
    #[cfg(test)]
    pub(crate) fn planted(plant: Plant) -> Flight<T> {
        Flight { waiting: Vec::new(), plant }
    }

    /// Due at once.
    #[blaze::nonblocking]
    pub fn ask(&mut self, answer: T) {
        self.ask_at(Nanos(0), answer);
    }

    /// Due at `due`: not delivered before it.
    #[blaze::nonblocking(trusted = "Vec::push uses usize RawParts for the in-memory queue and the test root for growth")]
    pub fn ask_at(&mut self, due: Nanos, answer: T) {
        with alloc = crate::root_alloc() {
            self.waiting.push((due, answer));
        }
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn len(&self) -> usize {
        self.waiting.len()
    }

    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn is_empty(&self) -> bool {
        self.waiting.is_empty()
    }

    /// The earliest time an answer is due.
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn earliest(&self) -> Option<Nanos> {
        let slice = crate::cap_slice(&self.waiting);
        let mut earliest: Option<Nanos> = None;
        let mut index = 0usize;
        while index < slice.len() {
            let due = slice[index].0;
            earliest = Some(match earliest {
                Some(at) if at <= due => at,
                Some(_) | None => due,
            });
            index += 1;
        }
        earliest
    }

    /// One of the answers due by `now`, chosen by the tape: calm is the one asked first. `None`
    /// (and no draw) when none is due.
    pub fn deliver(&mut self, tape: &Tape, now: Nanos) -> Option<T> {
        let due = self.waiting.iter().filter(|&&(at, _)| at <= now).count();
        if due == 0 {
            return None;
        }
        let nth = tape.index(due, DELIVER);
        let (place, _) = self
            .waiting
            .iter()
            .enumerate()
            .filter(|&(_, &(at, _))| at <= now)
            .nth(nth)?;
        #[cfg(test)]
        {
            if self.plant == Plant::SwapRemove {
                return Some(self.waiting.remove_swap(place).1);
            }
        }
        // `remove_shift`, not `remove_swap`: the others keep the order they were asked in.
        Some(self.waiting.remove_shift(place).1)
    }

    /// A kill: everything in flight is gone. How many were.
    /// Answers must drop without panicking, allocating, or blocking.
    #[blaze::nopanic(trusted = "Vec::clear truncates to 0 without underflow; in-flight elements do not panic on drop")]
    #[blaze::noalloc(trusted = "Vec::clear retains usize RawParts storage and requires in-flight answers to drop without allocation")]
    #[blaze::nonblocking(trusted = "Vec::clear updates usize RawParts in place and requires in-flight answers to drop without blocking")]
    pub fn kill(&mut self) -> usize {
        let gone = self.waiting.len();
        self.waiting.clear();
        gone
    }
}

impl<T> Default for Flight<T> {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn default() -> Flight<T> {
        Flight::new()
    }
}
