//! A course as data: what a tutor writes (as JSON) and what a run walks.
//!
//! Every type holds its text in the allocator `A` it was read or built in. The JSON shape is the one the derive these types had
//! before gave them, byte for byte (the fixture tests below hold it): a struct is a map with one key per field in
//! declaration order, every field always written; a [`Step`] is that map with `kind` first naming the variant in snake
//! case. Reading skips keys it does not know, as the old derive did, and reads a missing (or null) `code`, `accept` and
//! `steps` as empty.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_data::{Cursor, Fields, FromValue, Map, ShapeError, ToValue, Value};
use blaze_json::{FromJsonError, Limits};
use blaze_own::{AllocFailure, BTreeMap, CloneIn, String};
use crate::OwnedVec;
use blaze_text::{Put, PutDisplay, Show, Shown, Writes, text_in};

/// The most words a [`Step::Read`] may tell before the lesson must ask something: a screen, read in under half a minute.
pub const READ_WORDS_MAX: usize = 90;
/// The most options a [`Step::Choice`] offers, and the most items a [`Step::Order`] orders.
pub const OPTIONS_MAX: usize = 6;
/// A lesson's steps, at most: short enough to finish in a few minutes.
pub const STEPS_MAX: usize = 16;

/// A path of lessons toward one goal.
pub struct Course<A: Allocator> {
    /// Stable for the course's life: progress is keyed by it.
    pub id: String<A>,
    pub title: String<A>,
    /// What the person will be able to do at its end, one line.
    pub goal: String<A>,
    pub lessons: OwnedVec<Lesson<A>, A>,
}

/// One sitting: a few ideas told and asked back.
pub struct Lesson<A: Allocator> {
    /// Stable within its course.
    pub id: String<A>,
    pub title: String<A>,
    /// The one thing it teaches, one line (the course map shows it under the title).
    pub about: String<A>,
    /// Empty until the tutor has written it: a course's outline comes first, each lesson's steps when it is opened.
    pub steps: OwnedVec<Step<A>, A>,
}

/// One screen of a lesson.
pub enum Step<A: Allocator> {
    /// One small idea, told: a title and a few sentences of markdown (at most [`READ_WORDS_MAX`] words), with an
    /// optional block of code or a worked example under it.
    Read { title: String<A>, body: String<A>, code: String<A> },
    /// Pick one: a question (with optional code to read first), two to [`OPTIONS_MAX`] options, which one is right
    /// and why.
    Choice {
        /// Stable within its lesson: the check's memory is keyed by it.
        id: String<A>,
        prompt: String<A>,
        code: String<A>,
        options: OwnedVec<String<A>, A>,
        answer: usize,
        why: String<A>,
    },
    /// Type the missing word or short phrase. `accept` lists other spellings that count; matching ignores case and
    /// the blanks around it.
    Fill { id: String<A>, prompt: String<A>, answer: String<A>, accept: OwnedVec<String<A>, A>, why: String<A> },
    /// Put these in order. `items` is the right order; the run shows them shuffled.
    Order { id: String<A>, prompt: String<A>, items: OwnedVec<String<A>, A>, why: String<A> },
}

impl<A: Allocator> Step<A> {
    /// A check's id; `None` for a [`Step::Read`], which asks nothing.
    pub fn check_id(&self) -> Option<&str> {
        match self {
            Step::Read { .. } => None,
            Step::Choice { id, .. } | Step::Fill { id, .. } | Step::Order { id, .. } => Some(id.as_str()),
        }
    }

    /// Why the right answer is right; empty for a [`Step::Read`].
    pub fn why(&self) -> &str {
        match self {
            Step::Read { .. } => "",
            Step::Choice { why, .. } | Step::Fill { why, .. } | Step::Order { why, .. } => why.as_str(),
        }
    }
}

/// Why a course (or one lesson's steps) from a tutor is refused. Each names the thing it is about.
pub enum CourseError<A: Allocator> {
    /// Not the JSON of a course or of a lesson's steps: the text's own error (a byte offset) or the shape's (a path).
    Json { what: &'static str, error: FromJsonError<A> },
    Empty { what: &'static str, at: String<A> },
    DuplicateId { id: String<A>, at: String<A> },
    TooManySteps { lesson: String<A>, steps: usize },
    /// A lesson that only tells: it must ask at least once.
    NoCheck { lesson: String<A> },
    ReadTooLong { lesson: String<A>, title: String<A>, words: usize },
    Options { lesson: String<A>, id: String<A>, options: usize },
    AnswerOutOfRange { lesson: String<A>, id: String<A>, answer: usize, options: usize },
}

impl<A: Allocator> Show for CourseError<A> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match self {
            Self::Json { what, error } => _ = out.str("the tutor's ").str(what).str(" is not its JSON: ").put_display(error),
            Self::Empty { what, at } => _ = out.str(at).str(": its ").str(what).str(" is empty"),
            Self::DuplicateId { id, at } => _ = out.str(at).str(": the id ").escaped(id).str(" is used twice"),
            Self::TooManySteps { lesson, steps } => {
                out.str("lesson ").escaped(lesson).str(" has ").int(*steps).str(" steps, more than ").int(STEPS_MAX);
            }
            Self::NoCheck { lesson } => {
                out.str("lesson ").escaped(lesson).str(" asks nothing: a lesson must check what it tells");
            }
            Self::ReadTooLong { lesson, title, words } => {
                out.str("lesson ")
                    .escaped(lesson)
                    .str(": ")
                    .escaped(title)
                    .str(" tells ")
                    .int(*words)
                    .str(" words, more than ")
                    .int(READ_WORDS_MAX);
            }
            Self::Options { lesson, id, options } => {
                out.str("lesson ")
                    .escaped(lesson)
                    .str(": check ")
                    .escaped(id)
                    .str(" has ")
                    .int(*options)
                    .str(" options or items, not 2 to ")
                    .int(OPTIONS_MAX);
            }
            Self::AnswerOutOfRange { lesson, id, answer, options } => {
                out.str("lesson ")
                    .escaped(lesson)
                    .str(": check ")
                    .escaped(id)
                    .str(" says option ")
                    .int(*answer)
                    .str(" is right, of ")
                    .int(*options);
            }
        }
    }
}

/// The bridge `{}` and `core::error::Error` need; the text is [`Show`]'s.
impl<A: Allocator> core::fmt::Display for CourseError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

/// The `Debug` bound of `core::error::Error`: the same text. (Tests need none: `bstd::test::expect_ok` prints by
/// reflection.)
impl<A: Allocator> core::fmt::Debug for CourseError<A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

impl<A: Allocator> core::error::Error for CourseError<A> {}

/// The JSON object in `text`: a tutor's answer is often its JSON inside a fenced block or after a sentence, so this is
/// the span from its first `{` to its last `}`.
fn json_span(text: &str) -> &str {
    match (text.find('{'), text.rfind('}')) {
        (Some(a), Some(b)) if a < b => text.get(a..=b).unwrap_or(text),
        (Some(_), Some(_)) | (None, _) | (Some(_), None) => text,
    }
}

/// `"course \"<id>\""`, where a course's error is.
fn course_at<A: Allocator>(id: &str, alloc: A) -> String<A> {
    text_in(alloc, |o| o.str("course ").escaped(id))
}

/// `"lesson \"<id>\""`, where a lesson's error is.
fn lesson_at<A: Allocator>(id: &str, alloc: A) -> String<A> {
    text_in(alloc, |o| o.str("lesson ").escaped(id))
}

impl<A: Allocator + Copy> Course<A> {
    /// A course's outline from a tutor's answer: its title, goal and lessons (their steps may be empty, written later).
    pub fn parse(text: &str, alloc: A) -> Result<Course<A>, CourseError<A>> {
        let course: Course<A> = blaze_json::from_slice_in(json_span(text).as_bytes(), Limits::SHIPPED, alloc)
            .map_err(|error| CourseError::Json { what: "course", error })?;
        course.check()?;
        Ok(course)
    }

    /// Whether this course can be walked: named, with lessons whose ids differ, each well formed.
    pub fn check(&self) -> Result<(), CourseError<A>> {
        let alloc = *self.id.allocator();
        for (what, s) in [("id", &self.id), ("title", &self.title)] {
            if s.trim().is_empty() {
                return Err(CourseError::Empty { what, at: course_at(&self.id, alloc) });
            }
        }
        if self.lessons.is_empty() {
            return Err(CourseError::Empty { what: "list of lessons", at: course_at(&self.id, alloc) });
        }
        let mut ids = BTreeMap::new_in(alloc);
        for (i, l) in self.lessons.iter().enumerate() {
            if l.id.trim().is_empty() || l.title.trim().is_empty() {
                let at = text_in(alloc, |o| o.str("lesson ").int(i + 1).str(" of course ").escaped(&self.id));
                return Err(CourseError::Empty { what: "id or title", at });
            }
            if ids.insert(l.id.as_str(), ()).is_some() {
                return Err(CourseError::DuplicateId { id: l.id.clone_in(alloc), at: course_at(&self.id, alloc) });
            }
            if !l.steps.is_empty() {
                l.check()?;
            }
        }
        Ok(())
    }
}

impl<A: Allocator> Course<A> {
    pub fn lesson(&self, id: &str) -> Option<&Lesson<A>> {
        self.lessons.iter().find(|l| l.id == id)
    }
}

impl<A: Allocator + Copy> Lesson<A> {
    /// This lesson with the steps in a tutor's answer (`{"steps": [...]}`), checked; the copy in `alloc`.
    pub fn with_steps(&self, text: &str, alloc: A) -> Result<Lesson<A>, CourseError<A>> {
        let doc: StepsDoc<A> = blaze_json::from_slice_in(json_span(text).as_bytes(), Limits::SHIPPED, alloc)
            .map_err(|error| CourseError::Json { what: "lesson's steps", error })?;
        let lesson = Lesson {
            id: self.id.clone_in(alloc),
            title: self.title.clone_in(alloc),
            about: self.about.clone_in(alloc),
            steps: doc.steps,
        };
        lesson.check()?;
        Ok(lesson)
    }

    /// Whether its steps can be walked: short, asking at least once, every check answerable.
    pub fn check(&self) -> Result<(), CourseError<A>> {
        let alloc = *self.id.allocator();
        let lesson = || self.id.clone_in(alloc);
        if self.steps.len() > STEPS_MAX {
            return Err(CourseError::TooManySteps { lesson: lesson(), steps: self.steps.len() });
        }
        if !self.steps.iter().any(|s| s.check_id().is_some()) {
            return Err(CourseError::NoCheck { lesson: lesson() });
        }
        for (index, s) in self.steps.iter().enumerate() {
            if let Some(id) = s.check_id() {
                if id.trim().is_empty() {
                    return Err(CourseError::Empty { what: "check id", at: lesson_at(&self.id, alloc) });
                }
                if self.steps.iter().take(index).any(|previous| previous.check_id() == Some(id)) {
                    return Err(CourseError::DuplicateId { id: String::from_str_in(id, alloc), at: lesson_at(&self.id, alloc) });
                }
            }
            match s {
                Step::Read { title, body, .. } => {
                    let words = body.split_whitespace().count();
                    if words > READ_WORDS_MAX {
                        return Err(CourseError::ReadTooLong { lesson: lesson(), title: title.clone_in(alloc), words });
                    }
                    if body.trim().is_empty() {
                        let at = text_in(alloc, |o| o.str("lesson ").escaped(&self.id).str(": ").escaped(title));
                        return Err(CourseError::Empty { what: "body", at });
                    }
                }
                Step::Choice { id, options, answer, .. } => {
                    if !(2..=OPTIONS_MAX).contains(&options.len()) {
                        return Err(CourseError::Options { lesson: lesson(), id: id.clone_in(alloc), options: options.len() });
                    }
                    if *answer >= options.len() {
                        return Err(CourseError::AnswerOutOfRange {
                            lesson: lesson(),
                            id: id.clone_in(alloc),
                            answer: *answer,
                            options: options.len(),
                        });
                    }
                }
                Step::Fill { id, answer, .. } => {
                    if answer.trim().is_empty() {
                        let at = text_in(alloc, |o| o.str("lesson ").escaped(&self.id).str(": check ").escaped(id));
                        return Err(CourseError::Empty { what: "answer", at });
                    }
                }
                Step::Order { id, items, .. } => {
                    if !(2..=OPTIONS_MAX).contains(&items.len()) {
                        return Err(CourseError::Options { lesson: lesson(), id: id.clone_in(alloc), options: items.len() });
                    }
                }
            }
        }
        Ok(())
    }
}

impl<A: Allocator> Lesson<A> {
    /// The ids of its checks, in order.
    pub fn checks(&self) -> impl Iterator<Item = &str> {
        self.steps.iter().filter_map(Step::check_id)
    }
}

/// The key a check's memory is kept under: its course, lesson and own id (`course/lesson/check`).
pub fn check_key<A: Allocator>(course: &str, lesson: &str, check: &str, alloc: A) -> String<A> {
    text_in(alloc, |o| o.str(course).char('/').str(lesson).char('/').str(check))
}

// ---------------------------------------------------------------- copies

impl<A: Allocator, B: Allocator + Copy> CloneIn<B> for Step<A> {
    type In = Step<B>;

    fn try_clone_in(&self, alloc: B) -> Result<Step<B>, AllocFailure> {
        Ok(match self {
            Step::Read { title, body, code } => Step::Read {
                title: title.try_clone_in(alloc)?,
                body: body.try_clone_in(alloc)?,
                code: code.try_clone_in(alloc)?,
            },
            Step::Choice { id, prompt, code, options, answer, why } => Step::Choice {
                id: id.try_clone_in(alloc)?,
                prompt: prompt.try_clone_in(alloc)?,
                code: code.try_clone_in(alloc)?,
                options: options.try_clone_in(alloc)?,
                answer: *answer,
                why: why.try_clone_in(alloc)?,
            },
            Step::Fill { id, prompt, answer, accept, why } => Step::Fill {
                id: id.try_clone_in(alloc)?,
                prompt: prompt.try_clone_in(alloc)?,
                answer: answer.try_clone_in(alloc)?,
                accept: accept.try_clone_in(alloc)?,
                why: why.try_clone_in(alloc)?,
            },
            Step::Order { id, prompt, items, why } => Step::Order {
                id: id.try_clone_in(alloc)?,
                prompt: prompt.try_clone_in(alloc)?,
                items: items.try_clone_in(alloc)?,
                why: why.try_clone_in(alloc)?,
            },
        })
    }
}

impl<A: Allocator, B: Allocator + Copy> CloneIn<B> for Lesson<A> {
    type In = Lesson<B>;

    fn try_clone_in(&self, alloc: B) -> Result<Lesson<B>, AllocFailure> {
        Ok(Lesson {
            id: self.id.try_clone_in(alloc)?,
            title: self.title.try_clone_in(alloc)?,
            about: self.about.try_clone_in(alloc)?,
            steps: self.steps.try_clone_in(alloc)?,
        })
    }
}

impl<A: Allocator, B: Allocator + Copy> CloneIn<B> for Course<A> {
    type In = Course<B>;

    fn try_clone_in(&self, alloc: B) -> Result<Course<B>, AllocFailure> {
        Ok(Course {
            id: self.id.try_clone_in(alloc)?,
            title: self.title.try_clone_in(alloc)?,
            goal: self.goal.try_clone_in(alloc)?,
            lessons: self.lessons.try_clone_in(alloc)?,
        })
    }
}

// ---------------------------------------------------------------- the JSON shape

/// The variants of [`Step`] by their `kind`, in declaration order.
const KINDS: &[&str] = &["read", "choice", "fill", "order"];

/// A map read as a struct, skipping the keys `read` does not take, as the old derive skipped them (a newer tutor's or a
/// newer app's fields, and the `kind` tag a step's reader took already).
fn record<T, A: Allocator + Clone>(
    c: &Cursor<'_, '_, A>,
    read: impl FnOnce(&Fields<'_, '_, '_, A>) -> Result<T, ShapeError<A>>,
) -> Result<T, ShapeError<A>> {
    c.fields_allowing_extra(read).map(|(value, _skipped_as_before)| value)
}

/// The text field `key`, empty when missing or null (the old derive's `default` on a `String`).
fn text_or_empty<A: Allocator + Copy>(f: &Fields<'_, '_, '_, A>, key: &'static str, alloc: A) -> Result<String<A>, ShapeError<A>> {
    Ok(f.take_opt(key)?.unwrap_or_else(|| String::new_in(alloc)))
}

impl<T: FromValue<A>, A: Allocator + Copy> FromValue<A> for OwnedVec<T, A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let mut out = Self::new_in(*c.alloc());
        c.each(|item| {
            out.push(item.get()?);
            Ok::<(), ShapeError<A>>(())
        })?;
        Ok(out)
    }
}

impl<T: ToValue<B>, A: Allocator, B: Allocator + Clone> ToValue<B> for OwnedVec<T, A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        self.as_slice().to_value(alloc)
    }
}

/// The list field `key`, empty when missing or null (the old derive's `default` on a `Vec`).
fn list_or_empty<T: FromValue<A>, A: Allocator + Copy>(
    f: &Fields<'_, '_, '_, A>,
    key: &'static str,
    alloc: A,
) -> Result<OwnedVec<T, A>, ShapeError<A>> {
    Ok(f.take_opt(key)?.unwrap_or_else(|| OwnedVec::new_in(alloc)))
}

/// One field into a map being written.
fn put<A: Allocator + Clone, T: ToValue<A> + ?Sized>(map: &mut Map<A>, key: &str, v: &T, alloc: A) {
    let value = v.to_value(alloc.clone());
    map.insert(String::from_str_in(key, alloc), value);
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Step<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut m = Map::new_in(alloc.clone());
        let a = alloc;
        match self {
            Step::Read { title, body, code } => {
                put(&mut m, "kind", "read", a.clone());
                put(&mut m, "title", title, a.clone());
                put(&mut m, "body", body, a.clone());
                put(&mut m, "code", code, a);
            }
            Step::Choice { id, prompt, code, options, answer, why } => {
                put(&mut m, "kind", "choice", a.clone());
                put(&mut m, "id", id, a.clone());
                put(&mut m, "prompt", prompt, a.clone());
                put(&mut m, "code", code, a.clone());
                put(&mut m, "options", options, a.clone());
                put(&mut m, "answer", answer, a.clone());
                put(&mut m, "why", why, a);
            }
            Step::Fill { id, prompt, answer, accept, why } => {
                put(&mut m, "kind", "fill", a.clone());
                put(&mut m, "id", id, a.clone());
                put(&mut m, "prompt", prompt, a.clone());
                put(&mut m, "answer", answer, a.clone());
                put(&mut m, "accept", accept, a.clone());
                put(&mut m, "why", why, a);
            }
            Step::Order { id, prompt, items, why } => {
                put(&mut m, "kind", "order", a.clone());
                put(&mut m, "id", id, a.clone());
                put(&mut m, "prompt", prompt, a.clone());
                put(&mut m, "items", items, a.clone());
                put(&mut m, "why", why, a);
            }
        }
        Value::Map(m)
    }
}

impl<A: Allocator + Copy> FromValue<A> for Step<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Step<A>, ShapeError<A>> {
        let alloc = *c.alloc();
        match c.field("kind")?.one_of(KINDS)? {
            0 => record(c, |f| {
                Ok(Step::Read { title: f.take("title")?, body: f.take("body")?, code: text_or_empty(f, "code", alloc)? })
            }),
            1 => record(c, |f| {
                Ok(Step::Choice {
                    id: f.take("id")?,
                    prompt: f.take("prompt")?,
                    code: text_or_empty(f, "code", alloc)?,
                    options: f.take("options")?,
                    answer: f.take("answer")?,
                    why: f.take("why")?,
                })
            }),
            2 => record(c, |f| {
                Ok(Step::Fill {
                    id: f.take("id")?,
                    prompt: f.take("prompt")?,
                    answer: f.take("answer")?,
                    accept: list_or_empty(f, "accept", alloc)?,
                    why: f.take("why")?,
                })
            }),
            _ => record(c, |f| {
                Ok(Step::Order { id: f.take("id")?, prompt: f.take("prompt")?, items: f.take("items")?, why: f.take("why")? })
            }),
        }
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Lesson<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut m = Map::new_in(alloc.clone());
        put(&mut m, "id", &self.id, alloc.clone());
        put(&mut m, "title", &self.title, alloc.clone());
        put(&mut m, "about", &self.about, alloc.clone());
        put(&mut m, "steps", &self.steps, alloc);
        Value::Map(m)
    }
}

impl<A: Allocator + Copy> FromValue<A> for Lesson<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Lesson<A>, ShapeError<A>> {
        let alloc = *c.alloc();
        record(c, |f| {
            Ok(Lesson {
                id: f.take("id")?,
                title: f.take("title")?,
                about: f.take("about")?,
                steps: list_or_empty(f, "steps", alloc)?,
            })
        })
    }
}

impl<A: Allocator, B: Allocator + Clone> ToValue<B> for Course<A> {
    fn to_value(&self, alloc: B) -> Value<B> {
        let mut m = Map::new_in(alloc.clone());
        put(&mut m, "id", &self.id, alloc.clone());
        put(&mut m, "title", &self.title, alloc.clone());
        put(&mut m, "goal", &self.goal, alloc.clone());
        put(&mut m, "lessons", &self.lessons, alloc);
        Value::Map(m)
    }
}

impl<A: Allocator + Copy> FromValue<A> for Course<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Course<A>, ShapeError<A>> {
        record(c, |f| Ok(Course { id: f.take("id")?, title: f.take("title")?, goal: f.take("goal")?, lessons: f.take("lessons")? }))
    }
}

/// A lesson's steps as a tutor answers them: `{"steps": [...]}`.
struct StepsDoc<A: Allocator> {
    steps: OwnedVec<Step<A>, A>,
}

impl<A: Allocator + Copy> FromValue<A> for StepsDoc<A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<StepsDoc<A>, ShapeError<A>> {
        record(c, |f| Ok(StepsDoc { steps: f.take("steps")? }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_json::{KeyOrder, WriteOptions};
    use blaze_own::testing::TestHeap;
    use bstd::test::{assert_eq, expect_err, expect_ok};

    const H: TestHeap = TestHeap;

    const LESSON: &str = r#"Here you go:
```json
{"steps": [
  {"kind": "read", "title": "A borrow", "body": "A reference borrows a value without owning it."},
  {"kind": "choice", "id": "c1", "prompt": "Who owns `s` after `let r = &s;`?", "options": ["r", "s"], "answer": 1, "why": "A borrow never moves ownership."},
  {"kind": "fill", "id": "f1", "prompt": "A `&mut T` is a ___ borrow.", "answer": "mutable", "accept": ["unique", "exclusive"], "why": "Only one may exist at a time."},
  {"kind": "order", "id": "o1", "prompt": "Order of a value's life", "items": ["created", "borrowed", "dropped"], "why": "A borrow cannot outlive its value."}
]}
```"#;

    fn s(text: &str) -> String<TestHeap> {
        String::from_str_in(text, H)
    }

    fn outline() -> Lesson<TestHeap> {
        Lesson { id: s("l1"), title: s("Borrows"), about: s("What a reference is"), steps: OwnedVec::new_in(H) }
    }

    /// `v` as JSON in the old derive's layout: keys in the order written, compact.
    fn json<T: ToValue<TestHeap>>(v: &T) -> String<TestHeap> {
        let options = WriteOptions { keys: KeyOrder::Insertion, ..WriteOptions::COMPACT };
        match blaze_json::to_string_of_in(v, options, H) {
            Ok(text) => text,
            Err(e) => panic!("a course has a JSON form: {e}"),
        }
    }

    #[test]
    fn a_tutors_fenced_answer_parses_into_a_lesson() {
        let l = expect_ok(outline().with_steps(LESSON, H));
        assert_eq!(l.steps.len(), 4);
        let mut checks = l.checks();
        assert!(checks.next() == Some("c1") && checks.next() == Some("f1") && checks.next() == Some("o1") && checks.next().is_none());
    }

    #[test]
    fn a_lesson_that_asks_nothing_is_refused() {
        let text = r#"{"steps": [{"kind": "read", "title": "t", "body": "words"}]}"#;
        assert!(matches!(outline().with_steps(text, H), Err(CourseError::NoCheck { lesson }) if lesson == "l1"));
    }

    #[test]
    fn an_answer_past_the_options_is_refused_by_name() {
        let text = r#"{"steps": [{"kind": "choice", "id": "c", "prompt": "p", "options": ["a", "b"], "answer": 2, "why": "w"}]}"#;
        let e = expect_err(outline().with_steps(text, H));
        assert!(matches!(&e, CourseError::AnswerOutOfRange { lesson, id, answer: 2, options: 2 } if lesson == "l1" && id == "c"));
        assert!(text_in(H, |o| o.show(&e)).contains("\"c\""));
    }

    #[test]
    fn a_course_outline_needs_lessons_with_distinct_ids() {
        let text = r#"{"id": "rust-borrows", "title": "Borrowing", "goal": "Read borrow errors", "lessons": [
            {"id": "a", "title": "One", "about": "x"}, {"id": "a", "title": "Two", "about": "y"}]}"#;
        assert!(matches!(Course::parse(text, H), Err(CourseError::DuplicateId { .. })));
    }

    /// A course as the old derive wrote it into learn.json (every field written, `kind` first, defaults filled): read,
    /// then written back to the same bytes.
    #[test]
    fn a_saved_course_reads_and_writes_in_its_old_shape() {
        let saved = r#"{"id":"rust-borrows","title":"Borrowing","goal":"Read borrow errors","lessons":[{"id":"l1","title":"Borrows","about":"What a reference is","steps":[{"kind":"read","title":"A borrow","body":"A reference borrows a value.","code":""},{"kind":"choice","id":"c1","prompt":"Who owns `s`?","code":"let r = &s;","options":["r","s"],"answer":1,"why":"A borrow never moves ownership."},{"kind":"fill","id":"f1","prompt":"A `&mut T` is a ___ borrow.","answer":"mutable","accept":["unique"],"why":"One at a time."},{"kind":"order","id":"o1","prompt":"A value's life","items":["created","borrowed","dropped"],"why":"A borrow cannot outlive its value."}]},{"id":"l2","title":"Lifetimes","about":"How long a borrow lasts","steps":[]}]}"#;
        let course = expect_ok(Course::parse(saved, H));
        assert!(json(&course) == saved);
        let copy = expect_ok(course.try_clone_in(H));
        drop(course);
        assert!(json(&copy) == saved);
    }

    /// The tutor's outline leaves `steps` out of all but the first lesson, a read leaves out `code`, a fill `accept`;
    /// a key no field takes is skipped. Written back, every field is there.
    #[test]
    fn defaults_fill_what_a_tutor_left_out_and_unknown_keys_are_skipped() {
        let text = r#"{"id": "k", "title": "K", "goal": "g", "extra": 1, "lessons": [
            {"id": "a", "title": "A", "about": "x", "steps": [{"kind": "read", "title": "t", "body": "b", "note": "?"},
             {"kind": "fill", "id": "f", "prompt": "p", "answer": "x", "why": "w"}]},
            {"id": "b", "title": "B", "about": "y"}]}"#;
        let course = expect_ok(Course::parse(text, H));
        let want = r#"{"id":"k","title":"K","goal":"g","lessons":[{"id":"a","title":"A","about":"x","steps":[{"kind":"read","title":"t","body":"b","code":""},{"kind":"fill","id":"f","prompt":"p","answer":"x","accept":[],"why":"w"}]},{"id":"b","title":"B","about":"y","steps":[]}]}"#;
        assert!(json(&course) == want);
    }

    #[test]
    fn an_unknown_kind_of_step_is_refused_naming_it() {
        let text = r#"{"steps": [{"kind": "quiz", "id": "q"}]}"#;
        let e = expect_err(outline().with_steps(text, H));
        assert!(matches!(e, CourseError::Json { what: "lesson's steps", .. }));
        assert!(text_in(H, |o| o.show(&e)).contains("quiz"));
    }
}
