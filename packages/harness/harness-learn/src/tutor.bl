//! What a tutor (an agent) is asked, as plain text: a course's outline, then each lesson's steps when it is opened.
//!
//! The rules in [`steps`] are the design of the lessons: they are what makes a course here active (asked, not told),
//! short, and bent toward what this person keeps missing.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};
use blaze_text::{Put, Writes};

use crate::course::{Course, Lesson, OPTIONS_MAX, READ_WORDS_MAX, STEPS_MAX, Step};

// Put chains cannot return errors. Retain the first failure and stop growing the prompt.
struct Prompt<'s, 'a> {
    text: &'s mut cap::String,
    heap: Alloc<'a>,
    failure: Option<AllocFailure>,
}

impl Put for Prompt<'_, '_> {
    fn put_str(&mut self, text: &str) {
        if self.failure.is_none() {
            self.failure = with alloc = self.heap { self.text.try_push_str(text).err() };
        }
    }
}

fn prompt(write: impl FnOnce(&mut Prompt<'_, '_>)) -> Result<cap::String, AllocFailure> using alloc: Alloc<'_> {
    let mut text = LinearGuard::new(cap::String::new(), |s| s.drop_with(alloc));
    let mut out = Prompt { text: &mut text, heap: alloc, failure: None };
    write(&mut out);
    match out.failure {
        Some(why) => Err(why),
        None => Ok(LinearGuard::dismiss(text)),
    }
}

/// Ask for a course on `topic` with its first lesson written: its title, goal and three to six lessons, the first with
/// its steps, so the learner starts answering after one wait; the rest are written when opened ([`steps`]). The text
/// in `alloc`.
pub fn outline(topic: &str) -> Result<cap::String, AllocFailure> using alloc: Alloc<'_> {
    prompt(|o| {
        o.str("You are a tutor. A learner asked about:\n\n").str(topic).str(
            "\n\n\
Plan a short, active course for them: 3 to 6 lessons that build on each other, each teaching ONE idea that fits in \
about three minutes. The first lesson must stand alone: someone who stops after it has understood the heart of what \
they asked. Start where a newcomer to exactly this topic has to start, and end with them able to do something real.\n\n\
Write the FIRST lesson's steps now; the others get only a title and their one idea.\n\n",
        );
        rules(o);
        o.str(
            "\n\n\
Answer with JSON only, no other words:\n\
{\"id\": \"kebab-case-id\", \"title\": \"at most 5 words\", \"goal\": \"one line: what they can do at the end\", \
\"lessons\": [{\"id\": \"kebab-case\", \"title\": \"at most 5 words\", \"about\": \"one line: the one idea\", \
\"steps\": ",
        )
        .str(SHAPE)
        .str(
            "}, {\"id\": \"...\", \"title\": \"...\", \"about\": \"...\"}]}\n\
Every check's `id` is short and unique in the lesson. Do not use tools; answer from what you know.",
        );
    })
}

/// The shape of a lesson's steps in the JSON asked for: one of each kind.
const SHAPE: &str = "[\n\
  {\"kind\": \"read\", \"title\": \"...\", \"body\": \"...\", \"code\": \"\"},\n\
  {\"kind\": \"choice\", \"id\": \"c1\", \"prompt\": \"...\", \"code\": \"\", \"options\": [\"...\"], \"answer\": 0, \"why\": \"...\"},\n\
  {\"kind\": \"fill\", \"id\": \"f1\", \"prompt\": \"... ___ ...\", \"answer\": \"...\", \"accept\": [], \"why\": \"...\"},\n\
  {\"kind\": \"order\", \"id\": \"o1\", \"prompt\": \"...\", \"items\": [\"...\"], \"why\": \"...\"}\n\
]";

/// How a lesson is written, into `out`: the design of every lesson, in the tutor's words. People learn by answering,
/// not by reading.
fn rules<P: Put + ?Sized>(out: &mut P) {
    out.str(
        "Write a lesson as steps. People learn by answering, not by reading, so follow every rule:\n\
1. 8 to 12 steps (never more than ",
    )
    .int(STEPS_MAX)
    .str(
        "). Most are checks. Never two `read` steps in a row.\n\
2. A `read` tells ONE small idea in at most 60 words (hard limit ",
    )
    .int(READ_WORDS_MAX)
    .str(
        "), plain and concrete, with one tiny \
example. Put code in `code`, not in `body`.\n\
3. Every idea a `read` tells is asked back by the very next step, in a new example, so it takes thinking and not \
matching words.\n\
4. Checks get harder through the lesson: recall it, then apply it, then predict what happens or what breaks. The last \
two checks mix ideas from the whole lesson.\n\
5. `choice`: 3 or 4 options (at most ",
    )
    .int(OPTIONS_MAX)
    .str(
        "). The wrong options are the mistakes a learner really makes. \
`answer` is the 0-based index of the right one; vary where it is.\n\
6. `fill`: the answer is one word or one short token; list other spellings that should count in `accept`.\n\
7. `order`: 3 to 5 `items`, given in the correct order (they are shown shuffled).\n\
8. `why`: one or two sentences: why the right answer is right, and why the tempting wrong one is wrong.\n\
9. No trick questions, no \"all of the above\", no questions about wording.",
    );
}

/// The prompt of one earlier check the learner missed, as the tutor is told it.
fn missed_prompt<'c, A: Allocator>(course: &'c Course<A>, lesson: &str, check: &str) -> Option<&'c str> {
    let step = course.lesson(lesson)?.steps.iter().find(|s| s.check_id() == Some(check))?;
    match step {
        Step::Choice { prompt, .. } | Step::Fill { prompt, .. } | Step::Order { prompt, .. } => Some(prompt.as_str()),
        Step::Read { .. } => None,
    }
}

/// Ask for `lesson`'s steps, the text in `alloc`. `shaky` are earlier checks of `course` the learner keeps missing
/// ([`crate::Progress::shaky`]): the lesson asks each again in a new way, so the course bends toward them.
pub fn steps<A: Allocator>(
    course: &Course<A>,
    lesson: &Lesson<A>,
    shaky: &[(&str, &str)],
) -> Result<cap::String, AllocFailure> using alloc: Alloc<'_> {
    let at = course.lessons.iter().position(|l| l.id == lesson.id).map_or(0, |i| i + 1);
    let missed = || shaky.iter().take(4).filter_map(|&(l, c)| missed_prompt(course, l, c));
    prompt(|o| {
        o.str("You are a tutor writing one lesson of the course \"")
            .str(&course.title)
            .str("\" (goal: ")
            .str(&course.goal)
            .str(").\n\nLesson ")
            .int(at)
            .str(" of ")
            .int(course.lessons.len())
            .str(": \"")
            .str(&lesson.title)
            .str("\". Its one idea: ")
            .str(&lesson.about)
            .str("\n\nLessons the learner already finished:\n");
        let before = at.saturating_sub(1);
        for l in course.lessons.iter().take(before) {
            o.str("- ").str(&l.title).str(": ").str(&l.about).char('\n');
        }
        if before == 0 {
            o.str("(none: this is the first lesson)\n");
        }
        if missed().next().is_some() {
            o.str(
                "\nThe learner missed these earlier questions. Ask each idea again here in a NEW example (never the same \
wording), early in the lesson:\n",
            );
            for prompt in missed() {
                o.str("- ").str(prompt).char('\n');
            }
        }
        o.char('\n');
        rules(o);
        o.str("\n\nAnswer with JSON only, no other words:\n{\"steps\": ").str(SHAPE).str(
            "}\n\
Every check's `id` is short and unique in the lesson. Do not use tools; answer from what you know.",
        );
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::String;
    use crate::OwnedVec;
    use bstd::test::expect_ok;
    use blaze_own::testing::TestHeap;

    const H: TestHeap = TestHeap;

    fn s(text: &str) -> String<TestHeap> {
        String::from_str_in(text, H)
    }

    #[test]
    fn a_lessons_prompt_names_what_came_before_and_what_was_missed() -> Result<(), &'static str> {
        let fill = Step::Fill { id: s("f"), prompt: s("A value has one ___"), answer: s("owner"), accept: OwnedVec::new_in(H), why: s("w") };
        let first = Lesson { id: s("a"), title: s("Owning"), about: s("One owner"), steps: OwnedVec::from_array_in([fill], H) };
        let second = Lesson { id: s("b"), title: s("Borrowing"), about: s("References"), steps: OwnedVec::new_in(H) };
        let c = Course { id: s("c"), title: s("Ownership"), goal: s("Read errors"), lessons: OwnedVec::from_array_in([first, second], H) };
        let heap = blaze_own::testing::heap().alloc();
        let lesson = c.lessons.get(1).ok_or("missing lesson")?;
        let p = with alloc = heap { expect_ok(steps(&c, lesson, &[("a", "f")])) };
        let p = LinearGuard::new(p, |s| s.drop_with(heap));
        assert!(p.contains("Lesson 2 of 2: \"Borrowing\""));
        assert!(p.contains("- Owning: One owner"));
        assert!(p.contains("- A value has one ___"));
        let intro = with alloc = heap { expect_ok(outline("rust lifetimes")) };
        assert!(LinearGuard::new(intro, |s| s.drop_with(heap)).contains("rust lifetimes"));
        Ok(())
    }

    /// The first lesson's prompt says none came before, and asks for the JSON shape with each limit named.
    #[test]
    fn the_first_lessons_prompt_has_no_lessons_before_and_names_the_limits() -> Result<(), &'static str> {
        let first = Lesson { id: s("a"), title: s("Owning"), about: s("One owner"), steps: OwnedVec::new_in(H) };
        let c = Course { id: s("c"), title: s("Ownership"), goal: s("Read errors"), lessons: OwnedVec::from_array_in([first], H) };
        let heap = blaze_own::testing::heap().alloc();
        let lesson = c.lessons.get(0).ok_or("missing lesson")?;
        let p = with alloc = heap { expect_ok(steps(&c, lesson, &[])) };
        let p = LinearGuard::new(p, |s| s.drop_with(heap));
        assert!(p.contains("(none: this is the first lesson)\n\nWrite a lesson as steps."));
        assert!(!p.contains("missed these earlier questions"));
        assert!(p.contains("(never more than 16)") && p.contains("(hard limit 90)") && p.contains("(at most 6)"));
        assert!(p.ends_with("answer from what you know."));
        let intro = with alloc = heap { expect_ok(outline("x")) };
        assert!(LinearGuard::new(intro, |s| s.drop_with(heap)).contains("\"steps\": [\n  {\"kind\": \"read\""));
        Ok(())
    }
}
