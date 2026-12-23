//! Active learning for the harness app, as plain state machines with no IO, clock or randomness of their own.
//!
//! What a person learns here is a [`Course`]: a path of short [`Lesson`]s, each a handful of [`Step`]s. A step either
//! tells one small idea ([`Step::Read`], a few sentences at most) or asks for it back ([`Step::Choice`],
//! [`Step::Fill`], [`Step::Order`]). The design follows what is known to make learning stick:
//!
//! - **Small steps, one idea each.** A lesson never tells more than a screen before it asks.
//! - **Retrieval, not rereading.** Most steps are questions; an idea is asked back right after it is told and again
//!   later.
//! - **Feedback at once.** Every answer is marked and explained (`why`) before the next step.
//! - **Miss it, meet it again.** A missed check comes back a few steps later in the same run, until it is answered
//!   right ([`Run`]).
//! - **Spacing.** Every check has a [`Memory`]: when it is next due, pushed further out each time it is recalled and
//!   pulled back in when it is missed ([`Memory::review`]). What is due is a review run ([`Progress::due`]).
//! - **Mastery is visible.** A lesson's and a course's share learned come from those memories ([`Progress::mastery`]).
//!
//! The host draws a [`Run`]'s [`View`], sends it [`Input`]s, and persists [`Progress`] and its [`Course`]s (plain data:
//! `blaze_data::ToValue` and `FromValue` in the JSON shape their old derive gave them; [`Progress`] is read with
//! `blaze_data::decode_lossy`, so one entry that does not read is kept aside, never the whole file lost). Days are
//! passed in as a count since any fixed epoch ([`Day`]), so nothing here reads a clock. Every type holds its text in
//! the allocator it was read or built in; nothing here allocates anywhere else.
#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

pub mod course;
pub mod intent;
pub mod memory;
pub mod run;
pub mod tutor;

pub use intent::Intent;
pub use course::{Course, CourseError, Lesson, Step};
pub use memory::{Day, Memory, Progress, Streak, Unread, UnreadEntries};
pub use run::{Input, Mark, Run, Summary, View};

use core::alloc::Allocator;
use blaze_own::{AllocFailure, CloneIn, DropWith, Erased, cap, replace_linear};

/// Independently movable course and progress lists. The owner releases partial
/// lists when an element fails to decode or clone.
pub struct OwnedVec<T, A: Allocator> {
    values: cap::Vec<T>,
    alloc: A,
}

impl<T, A: Allocator> OwnedVec<T, A> {
    pub fn new_in(alloc: A) -> Self {
        Self { values: cap::Vec::new(), alloc }
    }

    pub fn as_slice(&self) -> &[T] {
        self.values.as_slice()
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn get(&self, index: usize) -> Option<&T> {
        self.as_slice().get(index)
    }

    pub fn first(&self) -> Option<&T> {
        self.as_slice().first()
    }

    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    pub fn iter_mut(&mut self) -> core::slice::IterMut<'_, T> {
        self.values.as_mut_slice().iter_mut()
    }

    pub fn try_push(&mut self, value: T) -> Result<(), AllocFailure> {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.try_push(value) }.map_err(|r| r.why)
    }

    fn push(&mut self, value: T) {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.push(value) }
    }

    #[cfg(test)]
    fn from_array_in<const N: usize>(items: [T; N], alloc: A) -> Self {
        let mut out = Self::new_in(alloc);
        for item in items {
            out.push(item);
        }
        out
    }
}

impl<T, A: Allocator> Drop for OwnedVec<T, A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.values, cap::Vec::new()).drop_with(storage.handle());
    }
}

impl<T: CloneIn<B>, A: Allocator, B: Allocator + Copy> CloneIn<B> for OwnedVec<T, A> {
    type In = OwnedVec<T::In, B>;

    fn try_clone_in(&self, alloc: B) -> Result<Self::In, AllocFailure> {
        let storage = Erased::new(&alloc);
        let mut out = OwnedVec::new_in(alloc);
        with alloc = storage.handle() { out.values.try_reserve_exact(self.len()) }?;
        for item in self.iter() {
            out.try_push(item.try_clone_in(alloc)?)?;
        }
        Ok(out)
    }
}
