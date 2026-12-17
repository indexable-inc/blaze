//! What a person has learned, and when each piece is due again.
//!
//! [`Progress`] is what the host keeps between launches, as JSON in the shape its old derive gave it (the
//! fixture tests below hold it byte for byte). It is read lossily ([`blaze_data::decode_lossy`]): a key it does not
//! know is skipped and surfaced in [`blaze_data::Decoded::unknown`], a missing or null field defaults and is named in
//! [`blaze_data::Decoded::defaulted`], and one entry of `checks` or `finished` that does not read is kept as it was in
//! [`Progress::unread`] (named, with why) and written back unchanged, so one bad entry never loses the rest.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_data::{Cursor, Decoded, Fields, FromValue, FromValueLossy, Map, Shape, ShapeError, ToValue, Value};
use blaze_own::{Alloc, AllocFailure, BTreeMap, DefaultIn, DropWith, FixedString, LinearGuard, String, cap};
use crate::OwnedVec;
use blaze_text::{Writes, parse_all, text_in};

use crate::course::{Course, Lesson, check_key};

/// A day, as a count from any fixed epoch the host chooses (it only has to keep choosing the same one).
pub type Day = u32;

/// Counts used in progress ratios can span many lessons.
pub(crate) fn count_f32(mut n: usize) -> f32 {
    if let Ok(small) = u16::try_from(n) {
        return f32::from(small);
    }
    // Reduce wider counts to 32 bits so only the last addition can round.
    // Fold discarded bits into the low bit so values just above a tie round up.
    let mut scale = 1.0;
    while u32::try_from(n).is_err() {
        n = (n >> 1) | (n & 1);
        scale *= 2.0;
    }
    n.to_be_bytes().iter().fold(0.0, |acc, &byte| acc * 256.0 + f32::from(byte)) * scale
}

/// The first gap after a check is recalled, in days; each recall after multiplies it by [`GROW`].
pub const FIRST_GAP: f32 = 1.0;
/// How much a recalled check's gap grows.
pub const GROW: f32 = 2.6;
/// What is left of the gap after a miss.
pub const SHRINK: f32 = 0.35;
/// The longest gap: about four months.
pub const GAP_MAX: f32 = 120.0;
/// A check counts as learned once its gap reaches this many days (three recalls in a row from new).
pub const LEARNED_GAP: f32 = 6.0;

/// Round a successful review up at half-day boundaries. Malformed gaps retry tomorrow.
fn review_days(gap: f32) -> Day {
    if !gap.is_finite() {
        return 1;
    }
    let gap = gap.clamp(1.0, GAP_MAX);
    let days = (1..=u8::MAX).find(|&d| gap < f32::from(d) + 0.5).unwrap_or(u8::MAX);
    Day::from(days)
}

/// One check's memory: how long it lasts and when it is due.
#[derive(Clone, Copy, PartialEq)]
pub struct Memory {
    /// The gap, in days, the next recall is scheduled after.
    pub gap: f32,
    /// The day it is next due.
    pub due: Day,
    /// Times recalled, and times missed.
    pub recalled: u32,
    pub missed: u32,
}

impl Memory {
    /// The memory after a review on `today`: recalled first try (`right`), or missed.
    pub fn review(seen: Option<Memory>, right: bool, today: Day) -> Memory {
        let was = seen.unwrap_or(Memory { gap: 0.0, due: today, recalled: 0, missed: 0 });
        let gap = match (right, was.gap > 0.0) {
            // Recalled early (before it was due) grows the gap by the share of it that had passed, so cramming one check
            // ten times in a day does not push it out four months.
            (true, true) => {
                let remaining = usize::try_from(was.due.saturating_sub(today)).unwrap_or(usize::MAX);
                let waited = was.gap - count_f32(remaining);
                let share = (waited / was.gap).clamp(0.0, 1.0);
                (was.gap * (1.0 + (GROW - 1.0) * share)).min(GAP_MAX)
            }
            (true, false) => FIRST_GAP,
            (false, _) => was.gap * SHRINK,
        };
        // A missed check is due today again: it comes back in this run, and tomorrow's review has it.
        let due = if right { today.saturating_add(review_days(gap)) } else { today };
        Memory {
            gap,
            due,
            recalled: was.recalled.saturating_add(u32::from(right)),
            missed: was.missed.saturating_add(u32::from(!right)),
        }
    }

    pub fn learned(&self) -> bool {
        self.gap >= LEARNED_GAP
    }

    /// How well it is held, 0 to 1: the gap against the learned gap.
    pub fn strength(&self) -> f32 {
        (self.gap / LEARNED_GAP).clamp(0.0, 1.0)
    }
}

/// Days in a row with a finished run, and the last such day.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Streak {
    pub days: u32,
    pub last: Option<Day>,
}

impl Streak {
    /// The streak after a run finished on `today`.
    pub fn after(self, today: Day) -> Streak {
        let days = match self.last {
            Some(d) if d == today => self.days.max(1),
            Some(d) if d.checked_add(1) == Some(today) => self.days.saturating_add(1),
            Some(_) | None => 1,
        };
        Streak { days, last: Some(today) }
    }

    /// The streak as it stands on `today`: gone once a day was skipped.
    pub fn on(self, today: Day) -> u32 {
        match self.last {
            Some(d) if d.saturating_add(1) >= today => self.days,
            Some(_) | None => 0,
        }
    }
}

/// One entry of a saved map that did not read: its key, the value as it was, and why. Written back unchanged.
pub struct Unread<A: Allocator> {
    pub key: String<A>,
    pub raw: Value<A>,
    pub error: ShapeError<A>,
}

/// The entries of [`Progress::checks`] and [`Progress::finished`] that did not read, in the order they were read.
pub struct UnreadEntries<A: Allocator> {
    pub checks: OwnedVec<Unread<A>, A>,
    pub finished: OwnedVec<Unread<A>, A>,
}

impl<A: Allocator> UnreadEntries<A> {
    pub fn is_empty(&self) -> bool {
        self.checks.is_empty() && self.finished.is_empty()
    }
}

/// Everything remembered about one person's learning. Plain data: the host reads and writes it as JSON.
pub struct Progress<A: Allocator> {
    /// Each check's memory, by [`check_key`].
    pub checks: BTreeMap<String<A>, Memory, A>,
    /// The lessons finished, as `course/lesson`, and the day each was first finished.
    pub finished: BTreeMap<String<A>, Day, A>,
    pub streak: Streak,
    /// What did not read of the saved `checks` and `finished`, kept to be written back as it was (a newer answer to the
    /// same check or lesson replaces it).
    pub unread: UnreadEntries<A>,
}

impl<A: Allocator + Copy> DefaultIn<A> for Progress<A> {
    fn try_default_in(alloc: A) -> Result<Progress<A>, AllocFailure> {
        Ok(Progress {
            checks: BTreeMap::new_in(alloc),
            finished: BTreeMap::new_in(alloc),
            streak: Streak::default(),
            unread: UnreadEntries { checks: OwnedVec::new_in(alloc), finished: OwnedVec::new_in(alloc) },
        })
    }
}

/// `course/lesson`, a finished lesson's key.
fn lesson_key<A: Allocator>(course: &str, lesson: &str, alloc: A) -> String<A> {
    text_in(alloc, |o| o.str(course).char('/').str(lesson))
}

impl<A: Allocator + Copy> Progress<A> {
    /// The allocator its maps live in: keys made for a lookup are made there too.
    fn alloc(&self) -> A {
        *self.checks.allocator()
    }

    /// Record one answer to a check on `today`. Only a check's first answer in a run is recorded (the run says which).
    pub fn record(&mut self, key: &str, right: bool, today: Day) {
        let next = Memory::review(self.checks.get(key).copied(), right, today);
        self.unread.checks.values.retain_mut(|u| u.key != key);
        self.checks.insert(String::from_str_in(key, self.alloc()), next);
    }

    pub fn finish_lesson(&mut self, course: &str, lesson: &str, today: Day) {
        let key = lesson_key(course, lesson, self.alloc());
        self.unread.finished.values.retain_mut(|u| u.key != key);
        self.finished.entry(key).or_insert(today);
        self.streak = self.streak.after(today);
    }

    pub fn finished(&self, course: &str, lesson: &str) -> bool {
        self.finished.contains_key(lesson_key(course, lesson, self.alloc()).as_str())
    }

    /// The memory of check `check` of `lesson` of `course`, if it was ever answered.
    fn memory(&self, course: &str, lesson: &str, check: &str) -> Option<&Memory> {
        self.checks.get(check_key(course, lesson, check, self.alloc()).as_str())
    }

    /// The first lesson of `course` not finished yet: where "Continue" goes. `None` once all are.
    pub fn next_lesson<'c>(&self, course: &'c Course<A>) -> Option<&'c Lesson<A>> {
        course.lessons.iter().find(|l| !self.finished(&course.id, &l.id))
    }

    /// A lesson's mastery, 0 to 1: the mean strength of its checks (a check never answered counts as 0). A lesson whose
    /// steps are not written yet has none.
    pub fn lesson_mastery(&self, course: &str, lesson: &Lesson<A>) -> f32 {
        let (mut sum, mut n) = (0.0, 0);
        for id in lesson.checks() {
            sum += self.memory(course, &lesson.id, id).map_or(0.0, Memory::strength);
            n += 1;
        }
        if n == 0 { 0.0 } else { sum / count_f32(n) }
    }

    /// A course's mastery, 0 to 1: the share of its lessons finished, each weighted by how well its checks are held
    /// (a finished lesson counts half on finishing and half on its mastery, so progress shows at once and then deepens).
    pub fn mastery(&self, course: &Course<A>) -> f32 {
        if course.lessons.is_empty() {
            return 0.0;
        }
        let total: f32 = course
            .lessons
            .iter()
            .map(|l| if self.finished(&course.id, &l.id) { 0.5 + 0.5 * self.lesson_mastery(&course.id, l) } else { 0.0 })
            .sum();
        total / count_f32(course.lessons.len())
    }

    /// Count due checks without building or sorting a queue for each UI refresh.
    pub fn due_count(&self, course: &Course<A>, today: Day) -> usize {
        course.lessons.iter().filter(|l| self.finished(&course.id, &l.id)).map(|l| {
            l.checks().filter(|id| self.memory(&course.id, &l.id, id).is_some_and(|m| m.due <= today)).count()
        }).sum()
    }

    /// Finished lessons' due checks, most overdue first, as (lesson id, check id).
    pub fn due<'c>(&self, course: &'c Course<A>, today: Day) -> Result<cap::Vec<(&'c str, &'c str)>, AllocFailure>
    using alloc: Alloc<'_> {
        self.ranked_checks(course, |key| self.finished.contains_key(key), |m| (m.due <= today).then_some(m.due))
    }

    /// Earlier checks missed at least as often as recalled, weakest first.
    pub fn shaky<'c>(&self, course: &'c Course<A>) -> Result<cap::Vec<(&'c str, &'c str)>, AllocFailure>
    using alloc: Alloc<'_> {
        self.ranked_checks(course, |_| true, |m| {
            (m.missed > 0 && m.missed >= m.recalled).then_some(i64::from(m.recalled) - i64::from(m.missed))
        })
    }

    fn ranked_checks<'c, K: Ord>(
        &self,
        course: &'c Course<A>,
        include: impl Fn(&str) -> bool,
        rank: impl Fn(&Memory) -> Option<K>,
    ) -> Result<cap::Vec<(&'c str, &'c str)>, AllocFailure> using alloc: Alloc<'_> {
        let mut ranked = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        let mut key = LinearGuard::new(cap::String::new(), |s| s.drop_with(alloc));
        for lesson in course.lessons.iter() {
            key.clear();
            key.try_push_str(&course.id)?;
            key.try_push('/')?;
            key.try_push_str(&lesson.id)?;
            if include(key.as_str()) {
                key.try_push('/')?;
                let prefix = key.len();
                for id in lesson.checks() {
                    key.truncate(prefix);
                    key.try_push_str(id)?;
                    if let Some(score) = self.checks.get(key.as_str()).and_then(&rank) {
                        ranked.try_push((score, lesson.id.as_str(), id)).map_err(|r| r.why)?;
                    }
                }
            }
        }
        ranked.sort_unstable();
        let mut out = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        out.try_extend_from_iter(ranked.iter().map(|&(_, l, c)| (l, c)))?;
        Ok(LinearGuard::dismiss(out))
    }
}

// ---------------------------------------------------------------- the JSON shape

/// `x` as the double whose shortest form is `x`'s own shortest form (`2.6f32` as `2.6`, not `2.5999999046325684`):
/// the old JSON writer wrote an `f32` in its own shortest digits, and a JSON writer of doubles writes these the same.
fn wide(x: f32) -> f64 {
    let mut digits = FixedString::<32>::new();
    digits.float_debug(x);
    match parse_all::<f64>(digits.as_str()) {
        Ok(w) => w,
        // A caller can set the public gap directly. Preserve its value even if
        // the decimal parser rejects it, leaving nonfinite values to the writer.
        Err(_) => f64::from(x),
    }
}

/// The `f32` a double read from JSON stands for, as the old reader read it (the text's digits parsed as an `f32`, not the double
/// rounded twice); `None` past `f32`'s range.
fn narrow(x: f64) -> Option<f32> {
    let mut digits = FixedString::<32>::new();
    digits.float_debug(x);
    parse_all::<f32>(digits.as_str()).ok().filter(|n| n.is_finite())
}

/// A map read as a struct, skipping keys it does not take, as the old derive skipped them.
fn record<T, A: Allocator + Clone>(
    c: &Cursor<'_, '_, A>,
    read: impl FnOnce(&Fields<'_, '_, '_, A>) -> Result<T, ShapeError<A>>,
) -> Result<T, ShapeError<A>> {
    c.fields_allowing_extra(read).map(|(value, _skipped_as_before)| value)
}

/// One field into a map being written.
fn put<A: Allocator + Clone, T: ToValue<A> + ?Sized>(map: &mut Map<A>, key: &str, v: &T, alloc: A) {
    let value = v.to_value(alloc.clone());
    map.insert(String::from_str_in(key, alloc), value);
}

impl<B: Allocator + Clone> ToValue<B> for Memory {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut m = Map::new_in(alloc.clone());
        m.insert(String::from_str_in("gap", alloc.clone()), Value::Float(wide(self.gap)));
        put(&mut m, "due", &self.due, alloc.clone());
        put(&mut m, "recalled", &self.recalled, alloc.clone());
        put(&mut m, "missed", &self.missed, alloc);
        Value::Map(m)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Memory {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Memory, ShapeError<A>> {
        record(c, |f| {
            let gap = f.cursor("gap")?;
            let wide = gap.f64_or_int()?;
            Ok(Memory {
                gap: narrow(wide).ok_or_else(|| gap.error(Shape::OutOfRange { ty: "f32" }))?,
                due: f.take("due")?,
                recalled: f.take("recalled")?,
                missed: f.take("missed")?,
            })
        })
    }
}

impl<B: Allocator + Clone> ToValue<B> for Streak {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut m = Map::new_in(alloc.clone());
        put(&mut m, "days", &self.days, alloc.clone());
        put(&mut m, "last", &self.last, alloc);
        Value::Map(m)
    }
}

impl<A: Allocator + Clone> FromValue<A> for Streak {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Streak, ShapeError<A>> {
        // The old derive read a missing `Option` as `None`.
        record(c, |f| Ok(Streak { days: f.take("days")?, last: f.take_opt("last")? }))
    }
}

/// A map of keys to `T` read entry by entry: the entries that read, and those that did not (with why, kept as they
/// were). The map form of [`blaze_data::decode_list_isolated`], which blaze-data does not have yet.
struct Isolated<T, A: Allocator> {
    ok: BTreeMap<String<A>, T, A>,
    unread: OwnedVec<Unread<A>, A>,
}

impl<T, A: Allocator + Copy> Isolated<T, A> {
    fn empty(alloc: A) -> Isolated<T, A> {
        Isolated { ok: BTreeMap::new_in(alloc), unread: OwnedVec::new_in(alloc) }
    }
}

impl<T: FromValue<A>, A: Allocator + Copy> FromValue<A> for Isolated<T, A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Isolated<T, A>, ShapeError<A>> {
        let alloc = *c.alloc();
        let mut out = Isolated::empty(alloc);
        c.entries(|key, entry| {
            match entry.get::<T>() {
                Ok(value) => _ = out.ok.insert(String::from_str_in(key, alloc), value),
                Err(error) => {
                    out.unread.push(Unread { key: String::from_str_in(key, alloc), raw: entry.value().copy_in(alloc), error });
                }
            }
            Ok::<(), ShapeError<A>>(())
        })?;
        Ok(out)
    }
}

/// `ok` and `unread` as one map in key order (the old derive wrote a `BTreeMap`'s keys sorted); an unread entry whose key
/// `ok` has too is the older, and is left out.
fn merged<T: ToValue<B>, A: Allocator, B: Allocator + Clone>(
    ok: &BTreeMap<String<A>, T, A>,
    unread: &[Unread<A>],
    alloc: B,
) -> Value<B> {
    let mut sorted: BTreeMap<&str, Value<B>, B> = BTreeMap::new_in(alloc.clone());
    for u in unread {
        if !ok.contains_key(u.key.as_str()) {
            sorted.insert(u.key.as_str(), u.raw.copy_in(alloc.clone()));
        }
    }
    for (key, value) in ok.iter() {
        sorted.insert(key.as_str(), value.to_value(alloc.clone()));
    }
    let mut m = Map::with_capacity_in(sorted.len().min(256), alloc.clone());
    for (key, value) in sorted {
        m.insert(String::from_str_in(key, alloc.clone()), value);
    }
    Value::Map(m)
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Progress<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut m = Map::new_in(alloc.clone());
        m.insert(String::from_str_in("checks", alloc.clone()), merged(&self.checks, &self.unread.checks, alloc.clone()));
        m.insert(String::from_str_in("finished", alloc.clone()), merged(&self.finished, &self.unread.finished, alloc.clone()));
        put(&mut m, "streak", &self.streak, alloc);
        Value::Map(m)
    }
}

/// The one reader: every field defaults when missing or null (the old derive's `default`), and is named in
/// `defaulted`; the keys it does not take come back in `unknown`.
impl<A: Allocator + Copy> FromValueLossy<A> for Progress<A> {
    fn from_value_lossy(c: &Cursor<'_, '_, A>) -> Result<Decoded<Progress<A>, A>, ShapeError<A>> {
        let alloc = *c.alloc();
        c.fields_lossy(|f| {
            let checks: Isolated<Memory, A> = f.opt_or_default("checks", || Isolated::empty(alloc))?;
            let finished: Isolated<Day, A> = f.opt_or_default("finished", || Isolated::empty(alloc))?;
            let streak = f.opt_or_default("streak", Streak::default)?;
            Ok::<_, ShapeError<A>>(Progress {
                checks: checks.ok,
                finished: finished.ok,
                streak,
                unread: UnreadEntries { checks: checks.unread, finished: finished.unread },
            })
        })
    }
}

/// [`FromValueLossy`]'s value, its unknown keys skipped as the old derive skipped them.
impl<A: Allocator + Copy> FromValue<A> for Progress<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Progress<A>, ShapeError<A>> {
        Ok(Progress::from_value_lossy(c)?.value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_data::decode_lossy;
    use blaze_json::{KeyOrder, Limits, Style, WriteOptions};
    use blaze_own::testing::TestHeap;
    use bstd::test::assert_eq;

    const H: TestHeap = TestHeap;

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn large_progress_counts_round_once() {
        assert_eq!(count_f32(4_294_967_552), 4_294_967_296.0);
        assert_eq!(count_f32(4_294_967_553), 4_294_967_808.0);
    }

    #[test]
    fn recalls_on_time_space_out_and_a_miss_pulls_back() {
        let mut m = Memory::review(None, true, 10);
        assert_eq!((m.gap, m.due), (FIRST_GAP, 11));
        m = Memory::review(Some(m), true, 11);
        assert!((m.gap - 2.6).abs() < 1e-4 && m.due == 14);
        m = Memory::review(Some(m), true, 14);
        assert!(m.learned(), "three recalls in a row from new: learned");
        let before = m.gap;
        m = Memory::review(Some(m), false, m.due);
        assert!(m.gap < before * 0.5 && !m.learned());
        assert_eq!(m.missed, 1);
    }

    #[test]
    fn cramming_a_check_the_same_day_does_not_space_it_out() {
        let mut m = Memory::review(None, true, 0);
        m = Memory::review(Some(m), true, 1);
        let gap = m.gap;
        for _ in 0..10 {
            m = Memory::review(Some(m), true, 1);
        }
        assert!((m.gap - gap).abs() < 1e-4, "recalled again the day it was scheduled: nothing had passed");
    }

    #[test]
    fn a_streak_counts_days_in_a_row_and_ends_when_one_is_skipped() {
        let s = Streak::default().after(5).after(5).after(6);
        assert_eq!(s.days, 2);
        assert_eq!((s.on(6), s.on(7), s.on(8)), (2, 2, 0));
        assert_eq!(s.after(9).days, 1);
    }

    fn read(text: &str) -> Decoded<Progress<TestHeap>, TestHeap> {
        let value = match blaze_json::read_in(text.as_bytes(), Limits::SHIPPED, H) {
            Ok(v) => v,
            Err(e) => panic!("the fixture is JSON: {e}"),
        };
        match decode_lossy::<Progress<TestHeap>, TestHeap>(&Cursor::root(&value, H)) {
            Ok(d) => d,
            Err(e) => panic!("the fixture reads as progress: {e}"),
        }
    }

    fn write(p: &Progress<TestHeap>, style: Style) -> String<TestHeap> {
        let options = WriteOptions { style, keys: KeyOrder::Insertion, ..WriteOptions::COMPACT };
        match blaze_json::to_string_of_in(p, options, H) {
            Ok(text) => text,
            Err(e) => panic!("progress has a JSON form: {e}"),
        }
    }

    /// Progress as the old derive wrote it: maps by sorted key, every field, an `f32` in its own shortest digits.
    const SAVED: &str = r#"{"checks":{"k/l/c":{"gap":2.6,"due":14,"recalled":2,"missed":0},"k/l/f":{"gap":0.35,"due":3,"recalled":0,"missed":1},"k-2/a/o":{"gap":1.0,"due":1,"recalled":1,"missed":0}},"finished":{"k/l":0},"streak":{"days":2,"last":11}}"#;

    #[test]
    fn saved_progress_reads_and_writes_in_its_old_shape() {
        let d = read(SAVED);
        assert!(d.is_exact(), "every key known, nothing defaulted");
        let p = d.value;
        assert!(p.unread.is_empty());
        assert!(p.checks.get("k/l/c").is_some_and(|m| m.gap == 2.6 && m.due == 14));
        assert!(p.finished("k", "l"));
        // The old derive sorted the keys by bytes: "k-2/..." before "k/...".
        let want = r#"{"checks":{"k-2/a/o":{"gap":1.0,"due":1,"recalled":1,"missed":0},"k/l/c":{"gap":2.6,"due":14,"recalled":2,"missed":0},"k/l/f":{"gap":0.35,"due":3,"recalled":0,"missed":1}},"finished":{"k/l":0},"streak":{"days":2,"last":11}}"#;
        assert!(write(&p, Style::Compact) == want);
    }

    /// The old pretty writer's layout, which the app writes learn.json in: two spaces, `": "`, empty maps `{}`.
    #[test]
    fn empty_progress_writes_as_the_old_pretty_writer_wrote_it() {
        let p = Progress::default_in(H);
        let want = "{\n  \"checks\": {},\n  \"finished\": {},\n  \"streak\": {\n    \"days\": 0,\n    \"last\": null\n  }\n}";
        assert!(write(&p, Style::Pretty { indent: 2 }) == want);
    }

    #[test]
    fn one_bad_entry_is_kept_and_named_and_the_rest_reads() {
        let text = r#"{"checks":{"a/b/c":{"gap":"soon","due":1,"recalled":0,"missed":0},"a/b/d":{"gap":1,"due":2,"recalled":1,"missed":0}},"finished":{"a/b":-1,"a/x":4},"theme":"dark"}"#;
        let d = read(text);
        assert!(d.has_unknown() && d.unknown.contains_key("theme"));
        assert!(d.defaulted.len() == 1 && d.defaulted[0] == "streak");
        let mut p = d.value;
        assert!(p.checks.get("a/b/d").is_some_and(|m| m.gap == 1.0), "an integer gap reads as the float it is");
        assert!(p.unread.checks.len() == 1 && p.unread.checks[0].key == "a/b/c" && p.unread.checks[0].error.path == "checks.\"a/b/c\".gap");
        assert!(p.unread.finished.len() == 1 && p.unread.finished[0].key == "a/b" && p.finished("a", "x"));
        // Written back, the bad entries are there as they were, in key order.
        let want = r#"{"checks":{"a/b/c":{"gap":"soon","due":1,"recalled":0,"missed":0},"a/b/d":{"gap":1.0,"due":2,"recalled":1,"missed":0}},"finished":{"a/b":-1,"a/x":4},"streak":{"days":0,"last":null}}"#;
        assert!(write(&p, Style::Compact) == want);
        // A new answer to the bad check replaces it.
        p.record("a/b/c", true, 5);
        assert!(p.unread.checks.is_empty() && p.checks.get("a/b/c").is_some_and(|m| m.recalled == 1));
    }
}
