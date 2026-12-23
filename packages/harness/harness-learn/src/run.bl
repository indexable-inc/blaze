//! One sitting, as a state machine: a lesson walked step by step, or a review of what is due.
//!
//! The host shows [`Run::view`] and sends [`Input`]s. A check is answered, then marked (with its `why`), then left with
//! [`Input::Next`]; a missed one comes back [`AGAIN_AFTER`] steps later until it is answered right. Only a check's first
//! answer in a run is written to [`Progress`]: getting it right on the second look is not a recall.
//!
//! A run holds its own copy of the steps it walks (in the allocator it was started with), so the host may change its
//! courses while one is under way.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{Alloc, CloneIn, DropWith, Erased, LinearGuard, String, cap, replace_linear};

use crate::OwnedVec;

use crate::course::{Course, Lesson, STEPS_MAX, Step, check_key};
use crate::memory::{Day, Progress, count_f32};

/// How many steps later a missed check comes back.
pub const AGAIN_AFTER: usize = 3;

/// What the person did.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Input<'a> {
    /// Past a read step, or past a marked check. On an unmarked check with an answer in hand it submits.
    Next,
    /// Pick option `i` of a choice (again to change it), before it is marked.
    Choose(usize),
    /// The words typed so far into a fill (the run keeps its own copy).
    Type(&'a str),
    /// Move an order's item from one place to another.
    Move { from: usize, to: usize },
    /// Check the answer in hand.
    Submit,
}

/// How a check was answered.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mark {
    Right,
    Wrong,
}

/// What the host draws.
#[derive(Clone, Copy)]
pub struct View<'a, A: Allocator> {
    pub step: &'a Step<A>,
    /// The option picked (a choice), the words typed (a fill), the items as they are ordered now (an order: indexes
    /// into the step's `items`).
    pub picked: Option<usize>,
    pub typed: &'a str,
    pub order: &'a [usize],
    /// `None` until the check is submitted; a read step is never marked.
    pub mark: Option<Mark>,
    /// Whether [`Input::Submit`] would do anything now (an answer is in hand and unmarked).
    pub can_submit: bool,
    /// How far along the run is, 0 to 1: steps passed over steps in all (a missed check does not count until it is
    /// answered right).
    pub progress: f32,
    /// This check came back after a miss.
    pub again: bool,
}

/// How a finished run went.
pub struct Summary<A: Allocator> {
    /// Checks asked, and how many were right the first time.
    pub asked: usize,
    pub right_first: usize,
    /// The checks missed at least once, by key.
    pub missed: OwnedVec<String<A>, A>,
}

struct Item<A: Allocator> {
    lesson: String<A>,
    step: Step<A>,
    /// How its first answer in this run went.
    first: Option<Mark>,
    passed: bool,
    seen: u32,
}

/// What the run is of: a lesson (finished, it is marked so), or a review.
enum Of<A: Allocator> {
    Lesson(String<A>),
    Review,
}

pub struct Run<A: Allocator> {
    course: String<A>,
    of: Of<A>,
    items: cap::Vec<Item<A>>,
    queue: cap::VecDeque<usize>,
    picked: Option<usize>,
    typed: cap::String,
    order: cap::Vec<usize>,
    mark: Option<Mark>,
    seed: u64,
    summary: Option<Summary<A>>,
    alloc: A,
}

impl<A: Allocator> Drop for Run<A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.items, cap::Vec::new()).drop_with(storage.handle());
        replace_linear(&mut self.queue, cap::VecDeque::new()).drop_with(storage.handle());
        replace_linear(&mut self.order, cap::Vec::new()).drop_with(storage.handle());
        replace_linear(&mut self.typed, cap::String::new()).drop_with(storage.handle());
    }
}

/// The next value of a small deterministic generator (SplitMix64): the host passes the seed, so a run is a function of
/// its inputs.
fn next(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *seed;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// `out` set to `0..n` shuffled, never in order when `n > 1` (an order check shown already solved asks nothing).
fn shuffle_into(out: &mut cap::Vec<usize>, n: usize, seed: &mut u64) using alloc: Alloc<'_> {
    out.extend_from_iter(0..n);
    for i in (1..n).rev() {
        let width = u64::try_from(i + 1).unwrap_or(u64::MAX);
        let j = usize::try_from(next(seed) % width).unwrap_or(i);
        out.swap(i, j);
    }
    if n > 1 && out.iter().enumerate().all(|(i, &x)| i == x) {
        out.rotate_left(1);
    }
}

/// Whether a typed answer is `want`, as answers are compared: case ignored, blanks trimmed and runs of them one space.
/// Word by word and character by character, so nothing is copied.
fn same_answer(typed: &str, want: &str) -> bool {
    let mut a = typed.split_whitespace();
    let mut b = want.split_whitespace();
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) => {
                if !x.chars().flat_map(char::to_lowercase).eq(y.chars().flat_map(char::to_lowercase)) {
                    return false;
                }
            }
            (Some(_), None) | (None, Some(_)) => return false,
        }
    }
}

impl<A: Allocator + Copy> Run<A> {
    /// A run of `lesson`'s steps in order, held in `alloc`. `None` if its steps are not written yet.
    pub fn lesson(course: &Course<A>, lesson: &Lesson<A>, seed: u64, alloc: A) -> Option<Run<A>> {
        if lesson.steps.is_empty() {
            return None;
        }
        let mut run = Self::new(course, Of::Lesson(lesson.id.clone_in(alloc)), lesson.steps.len().min(STEPS_MAX), seed, alloc);
        for s in lesson.steps.iter() {
            run.enqueue(&lesson.id, s);
        }
        run.arrive();
        Some(run)
    }

    /// A review of `due` (from [`Progress::due`]): those checks alone, no reading, held in `alloc`. `None` when
    /// nothing is due.
    pub fn review(course: &Course<A>, due: &[(&str, &str)], seed: u64, alloc: A) -> Option<Run<A>> {
        let mut run = Self::new(course, Of::Review, due.len().min(256), seed, alloc);
        for &(l, c) in due {
            let Some(step) = course.lesson(l).and_then(|x| x.steps.iter().find(|s| s.check_id() == Some(c))) else { continue };
            run.enqueue(l, step);
        }
        if run.items.is_empty() {
            return None;
        }
        run.arrive();
        Some(run)
    }

    fn new(course: &Course<A>, of: Of<A>, capacity: usize, seed: u64, alloc: A) -> Run<A> {
        let storage = Erased::new(&alloc);
        let queue = with alloc = storage.handle() { cap::VecDeque::with_capacity(capacity) };
        // Cloning the id or allocating the items can unwind before Run owns the queue.
        let queue = LinearGuard::new(queue, |q| q.drop_with(storage.handle()));
        Run {
            course: course.id.clone_in(alloc),
            of,
            items: with alloc = storage.handle() { cap::Vec::with_capacity(capacity) },
            queue: LinearGuard::dismiss(queue),
            picked: None,
            typed: cap::String::new(),
            order: cap::Vec::new(),
            mark: None,
            seed,
            summary: None,
            alloc,
        }
    }

    fn enqueue(&mut self, lesson: &str, step: &Step<A>) {
        let lesson = String::from_str_in(lesson, self.alloc);
        let step = step.clone_in(self.alloc);
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() {
            self.queue.push_back(self.items.len());
            self.items.push(Item { lesson, step, first: None, passed: false, seen: 0 });
        }
    }

    /// The step at the front of the queue was just reached: its answer starts empty (an order's items shuffled).
    fn arrive(&mut self) {
        self.picked = None;
        self.typed.clear();
        self.mark = None;
        self.order.clear();
        if let Some(&i) = self.queue.front() {
            let Some(item) = self.items.get_mut(i) else { return };
            item.seen = item.seen.saturating_add(1);
            if let Step::Order { items, .. } = &item.step {
                let storage = Erased::new(&self.alloc);
                with alloc = storage.handle() { shuffle_into(&mut self.order, items.len(), &mut self.seed); }
            }
        }
    }

    /// Whether the answer in hand is the right one.
    fn right(&self, step: &Step<A>) -> bool {
        match step {
            Step::Read { .. } => true,
            Step::Choice { answer, .. } => self.picked == Some(*answer),
            Step::Fill { answer, accept, .. } => {
                core::iter::once(answer).chain(accept.iter()).any(|a| same_answer(&self.typed, a))
            }
            Step::Order { .. } => self.order.iter().enumerate().all(|(i, &x)| i == x),
        }
    }

    /// Take one input; `progress` is written when a check is first answered and when the run ends, as of `today`.
    /// An input that means nothing now (a choice on a read step, anything after the end) changes nothing.
    pub fn step(&mut self, input: Input<'_>, progress: &mut Progress<A>, today: Day) {
        let Some(&i) = self.queue.front() else { return };
        let Some(item) = self.items.get(i) else { return };
        let is_read = matches!(item.step, Step::Read { .. });
        match input {
            Input::Next if is_read || self.mark.is_some() => self.leave(i, progress, today),
            Input::Next | Input::Submit => self.submit(i, progress, today),
            Input::Choose(k) if self.mark.is_none() => {
                if let Step::Choice { options, .. } = &item.step {
                    if k < options.len() {
                        self.picked = Some(k);
                    }
                }
            }
            Input::Type(s) if self.mark.is_none() && matches!(item.step, Step::Fill { .. }) => {
                self.typed.clear();
                let storage = Erased::new(&self.alloc);
                with alloc = storage.handle() { self.typed.push_str(s); }
            }
            Input::Move { from, to } if self.mark.is_none() && from < self.order.len() && to < self.order.len() => {
                let x = self.order.remove_shift(from);
                let storage = Erased::new(&self.alloc);
                with alloc = storage.handle() { self.order.insert_shift(to, x); }
            }
            Input::Choose(_) | Input::Type(_) | Input::Move { .. } => {}
        }
    }

    fn submit(&mut self, i: usize, progress: &mut Progress<A>, today: Day) {
        let Some(view) = self.view().filter(|v| v.can_submit) else { return };
        let right = self.right(view.step);
        let Some(item) = self.items.get_mut(i) else { return };
        let mark = if right { Mark::Right } else { Mark::Wrong };
        self.mark = Some(mark);
        if item.first.is_none() {
            item.first = Some(mark);
            if let Some(id) = item.step.check_id() {
                progress.record(&check_key(&self.course, &item.lesson, id, self.alloc), right, today);
            }
        }
    }

    /// Leave the step at the front: passed if it was read or answered right, else back in the queue a few steps on.
    fn leave(&mut self, i: usize, progress: &mut Progress<A>, today: Day) {
        let Some(item) = self.items.get_mut(i) else { return };
        self.queue.pop_front();
        if self.mark == Some(Mark::Wrong) {
            // Reinsert the miss after at most AGAIN_AFTER steps, shifting only that prefix.
            let mut front = i;
            for slot in self.queue.iter_mut().take(AGAIN_AFTER).rev() {
                core::mem::swap(slot, &mut front);
            }
            let storage = Erased::new(&self.alloc);
            with alloc = storage.handle() { self.queue.push_front(front); }
        } else {
            item.passed = true;
        }
        if self.queue.is_empty() {
            let checks = || self.items.iter().filter(|it| it.step.check_id().is_some());
            let mut missed = OwnedVec::new_in(self.alloc);
            for it in checks().filter(|it| it.first == Some(Mark::Wrong)) {
                if let Some(id) = it.step.check_id() {
                    missed.push(check_key(&self.course, &it.lesson, id, self.alloc));
                }
            }
            let summary = Summary {
                asked: checks().count(),
                right_first: checks().filter(|it| it.first == Some(Mark::Right)).count(),
                missed,
            };
            match &self.of {
                Of::Lesson(lesson) => progress.finish_lesson(&self.course, lesson, today),
                Of::Review => progress.streak = progress.streak.after(today),
            }
            self.summary = Some(summary);
        }
        self.arrive();
    }
}

impl<A: Allocator> Run<A> {
    /// The lesson this run walks; `None` for a review.
    pub fn lesson_id(&self) -> Option<&str> {
        match &self.of {
            Of::Lesson(id) => Some(id.as_str()),
            Of::Review => None,
        }
    }

    pub fn course_id(&self) -> &str {
        &self.course
    }

    /// How it went, once it is over.
    pub fn summary(&self) -> Option<&Summary<A>> {
        self.summary.as_ref()
    }

    /// What to draw now; `None` once the run is over ([`Run::summary`] then says how it went).
    pub fn view(&self) -> Option<View<'_, A>> {
        let item = self.items.get(*self.queue.front()?)?;
        let passed = self.items.iter().filter(|i| i.passed).count();
        let has_answer = match &item.step {
            Step::Read { .. } => false,
            Step::Choice { .. } => self.picked.is_some(),
            Step::Fill { .. } => !self.typed.trim().is_empty(),
            Step::Order { .. } => true,
        };
        Some(View {
            step: &item.step,
            picked: self.picked,
            typed: &self.typed,
            order: &self.order,
            mark: self.mark,
            can_submit: has_answer && self.mark.is_none(),
            progress: count_f32(passed) / count_f32(self.items.len()),
            again: item.seen > 1,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::DefaultIn;
    use blaze_own::testing::TestHeap;
    use bstd::test::expect_ok;

    const H: TestHeap = TestHeap;

    fn s(text: &str) -> String<TestHeap> {
        String::from_str_in(text, H)
    }

    fn course() -> Course<TestHeap> {
        let steps = OwnedVec::from_array_in(
            [
                Step::Read { title: s("Idea"), body: s("One idea."), code: s("") },
                Step::Choice {
                    id: s("c"),
                    prompt: s("?"),
                    code: s(""),
                    options: OwnedVec::from_array_in([s("a"), s("b")], H),
                    answer: 1,
                    why: s("b"),
                },
                Step::Fill { id: s("f"), prompt: s("_"), answer: s("Mutable"), accept: OwnedVec::from_array_in([s("unique")], H), why: s("w") },
                Step::Order { id: s("o"), prompt: s("order"), items: OwnedVec::from_array_in([s("1"), s("2"), s("3")], H), why: s("w") },
            ],
            H,
        );
        Course {
            id: s("k"),
            title: s("K"),
            goal: s("g"),
            lessons: OwnedVec::from_array_in([Lesson { id: s("l"), title: s("L"), about: s("a"), steps }], H),
        }
    }

    /// Put an order's items right, one move at a time.
    fn sort(run: &mut Run<TestHeap>, p: &mut Progress<TestHeap>) -> Result<(), &'static str> {
        for want in 0..3 {
            let from = run.view().ok_or("missing step")?.order.iter().position(|&x| x == want).ok_or("missing order item")?;
            run.step(Input::Move { from, to: want }, p, 0);
        }
        Ok(())
    }

    #[test]
    fn a_lesson_walked_right_is_finished_with_every_check_recalled() -> Result<(), &'static str> {
        let c = course();
        let mut p = Progress::default_in(H);
        let mut run = Run::lesson(&c, c.lessons.first().ok_or("missing lesson")?, 7, H).ok_or("empty lesson")?;
        run.step(Input::Choose(0), &mut p, 0); // nothing to choose on a read step
        run.step(Input::Next, &mut p, 0);
        assert!(!run.view().ok_or("missing step")?.can_submit);
        run.step(Input::Submit, &mut p, 0); // nothing picked: nothing is marked
        assert!(run.view().ok_or("missing step")?.mark.is_none());
        run.step(Input::Choose(1), &mut p, 0);
        run.step(Input::Next, &mut p, 0); // an answer in hand: Next submits
        assert!(run.view().ok_or("missing step")?.mark == Some(Mark::Right));
        run.step(Input::Next, &mut p, 0);
        run.step(Input::Type("  mutable "), &mut p, 0);
        run.step(Input::Submit, &mut p, 0);
        assert!(run.view().ok_or("missing step")?.mark == Some(Mark::Right), "case and blanks do not matter");
        run.step(Input::Next, &mut p, 0);
        assert_ne!(run.view().ok_or("missing step")?.order, [0, 1, 2], "an order check is never shown solved");
        sort(&mut run, &mut p)?;
        run.step(Input::Submit, &mut p, 0);
        run.step(Input::Next, &mut p, 0);
        assert!(run.view().is_none());
        let summary = run.summary().ok_or("missing summary")?;
        assert!(summary.asked == 3 && summary.right_first == 3 && summary.missed.is_empty());
        assert!(p.finished("k", "l"));
        assert_eq!(p.checks.len(), 3);
        assert_eq!(p.streak.days, 1);
        Ok(())
    }

    #[test]
    fn a_missed_check_comes_back_and_only_its_first_answer_is_remembered() -> Result<(), &'static str> {
        let c = course();
        let mut p = Progress::default_in(H);
        let mut run = Run::lesson(&c, c.lessons.first().ok_or("missing lesson")?, 1, H).ok_or("empty lesson")?;
        run.step(Input::Next, &mut p, 3);
        run.step(Input::Choose(0), &mut p, 3);
        run.step(Input::Submit, &mut p, 3);
        assert!(run.view().ok_or("missing step")?.mark == Some(Mark::Wrong));
        run.step(Input::Choose(1), &mut p, 3); // marked: the answer cannot be changed
        assert_eq!(run.view().ok_or("missing step")?.picked, Some(0));
        run.step(Input::Next, &mut p, 3);
        // The fill and the order, then the choice again (it went to the end of a queue shorter than AGAIN_AFTER).
        run.step(Input::Type("unique"), &mut p, 3);
        run.step(Input::Submit, &mut p, 3);
        run.step(Input::Next, &mut p, 3);
        sort(&mut run, &mut p)?;
        run.step(Input::Submit, &mut p, 3);
        run.step(Input::Next, &mut p, 3);
        let v = run.view().ok_or("missing step")?;
        assert!(v.again && matches!(v.step, Step::Choice { .. }));
        assert!(v.progress < 1.0, "a missed check does not count until it is answered right");
        run.step(Input::Choose(1), &mut p, 3);
        run.step(Input::Submit, &mut p, 3);
        run.step(Input::Next, &mut p, 3);
        let missed = &run.summary().ok_or("missing summary")?.missed;
        assert!(matches!(missed.as_slice(), [key] if key == "k/l/c"));
        let m = p.checks.get("k/l/c").copied().ok_or("missing memory")?;
        assert_eq!((m.recalled, m.missed, m.due), (0, 1, 3), "right on the second look is not a recall");
        let heap = blaze_own::testing::heap().alloc();
        let due = with alloc = heap { expect_ok(p.due(&c, 3)) };
        let due = LinearGuard::new(due, |v| v.drop_with(heap));
        assert_eq!(due.len(), p.due_count(&c, 3));
        assert!(due.as_slice() == [("l", "c")]);
        Ok(())
    }

    #[test]
    fn a_refused_tutor_prompt_releases_the_ranked_checks_and_partial_text() -> Result<(), &'static str> {
        let c = course();
        let mut progress = Progress::default_in(H);
        progress.record("k/l/c", false, 0);
        let lesson = c.lessons.first().ok_or("missing lesson")?;
        let points = blaze_own::testing::every_failure(&H, |failing| {
            let storage = Erased::new(failing);
            let heap = storage.handle();
            let checks = with alloc = heap { progress.shaky(&c) }?;
            let checks = LinearGuard::new(checks, |v| v.drop_with(heap));
            assert!(checks.as_slice() == [("l", "c")]);
            let prompt = with alloc = heap { crate::tutor::steps(&c, lesson, &checks) }?;
            prompt.drop_with(heap);
            Ok::<(), blaze_own::AllocFailure>(())
        });
        assert!(expect_ok(points) > 0);
        Ok(())
    }

    #[test]
    fn a_review_asks_only_what_is_due() -> Result<(), &'static str> {
        let c = course();
        let mut p = Progress::default_in(H);
        p.finish_lesson("k", "l", 0);
        p.record("k/l/c", true, 0);
        p.record("k/l/f", true, 0);
        let heap = blaze_own::testing::heap().alloc();
        let checks = |day| {
            let due = with alloc = heap { expect_ok(p.due(&c, day)) };
            LinearGuard::new(due, |v| v.drop_with(heap))
        };
        assert!(Run::review(&c, &checks(0), 1, H).is_none(), "nothing is due the day it was learned");
        let due = checks(1);
        let mut run = Run::review(&c, &due, 1, H).ok_or("missing review")?;
        assert!(run.lesson_id().is_none());
        for _ in 0..2 {
            let input = match run.view().ok_or("missing step")?.step {
                Step::Choice { answer, .. } => Some(*answer),
                Step::Fill { .. } => None,
                Step::Read { .. } | Step::Order { .. } => return Err("unexpected review step"),
            };
            match input {
                Some(answer) => run.step(Input::Choose(answer), &mut p, 1),
                None => run.step(Input::Type("Mutable"), &mut p, 1),
            }
            run.step(Input::Submit, &mut p, 1);
            run.step(Input::Next, &mut p, 1);
        }
        assert!(run.view().is_none());
        assert_eq!(p.due_count(&c, 1), 0);
        assert_eq!(p.streak.days, 2);
        Ok(())
    }
}
