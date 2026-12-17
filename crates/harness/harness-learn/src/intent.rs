//! What a person typed asks for: to understand something (a lesson) or to have something done (an agent's work).
//!
//! One field takes everything; nobody picks a mode. Asking to understand ("explain bloom filters", "how does TCP
//! congestion control work", "what is a monad", a bare topic like "bloom filters") is answered by a short lesson that
//! asks back, because a person keeps what they answer and loses what they only read. Asking for work ("fix the failing
//! test", "write a script that ...") goes to an agent.
//!
//! Every word looked for is ASCII, so the text is matched ignoring ASCII case in place: nothing is copied, and every
//! offset found is an offset of the text itself.
#![blaze::sans_io]

/// What a message asks for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Intent<'a> {
    /// To understand `topic` (a part of the message, or [`SURPRISE`]): taught as a lesson.
    Learn { topic: &'a str },
    /// Something done: an agent's work.
    Do,
}

/// The topic a learner who asks for "something" gets: the tutor picks.
pub const SURPRISE: &str = "one genuinely useful idea from computer science that most programmers never learned \
properly (your pick; name it in the course title)";

/// Openings that ask to be taught, and the words to drop after them to leave the topic.
const TEACH: [&str; 12] = [
    "teach me",
    "i want to learn",
    "i'd like to learn",
    "help me learn",
    "help me understand",
    "i want to understand",
    "explain to me",
    "explain",
    "eli5",
    "tell me about",
    "intro to",
    "introduction to",
];

/// Openings of a question about how something is: a lesson, unless the question is about the person's own work.
const QUESTION: [&str; 14] = [
    "what is",
    "what are",
    "what's",
    "whats",
    "what does",
    "how does",
    "how do",
    "how is",
    "how are",
    "why does",
    "why do",
    "why is",
    "why are",
    "difference between",
];

/// Words that make a message about work in front of the person (their code, a file, a run): an agent's, not a lesson.
const WORK: [&str; 31] = [
    "fix", "build", "make", "write", "create", "add", "run", "deploy", "install", "set up", "setup", "open", "find",
    "check", "update", "refactor", "debug", "rename", "delete", "remove", "commit", "push", "merge", "review",
    "implement", "change", "move", "test", "my ", "this ", "our ",
];

/// Whether `text` starts with `prefix`, ASCII case ignored (`prefix` is lower case ASCII).
fn starts(text: &str, prefix: &str) -> bool {
    text.as_bytes().get(..prefix.len()).is_some_and(|head| head.eq_ignore_ascii_case(prefix.as_bytes()))
}

/// Where `needle` (lower case ASCII) first is in `text`, ASCII case ignored: always at a char boundary of `text`, as
/// `needle` starts with an ASCII byte.
fn find(text: &str, needle: &str) -> Option<usize> {
    let (hay, n) = (text.as_bytes(), needle.as_bytes());
    if n.is_empty() {
        return Some(0);
    }
    hay.windows(n.len()).position(|w| w.eq_ignore_ascii_case(n))
}

fn contains(text: &str, needle: &str) -> bool {
    find(text, needle).is_some()
}

/// What `message` asks for.
#[must_use]
pub fn of(message: &str) -> Intent<'_> {
    let text = message.trim();
    // A path, a URL or code is about something in front of the person.
    if text.contains(['/', '`', '{', '\n']) || contains(text, "http") {
        return teach(text).map_or(Intent::Do, |topic| Intent::Learn { topic });
    }
    if let Some(topic) = teach(text) {
        return Intent::Learn { topic };
    }
    let words = text.split_whitespace().count();
    let polite = text.get("please ".len()..).filter(|_| starts(text, "please "));
    let starts_work = WORK.iter().any(|w| starts(text, w) || polite.is_some_and(|rest| starts(rest, w)));
    let about_mine = [" my ", " this ", " our ", " the repo", " the build", " the test"].iter().any(|w| contains(text, w));
    if let Some(q) = QUESTION.iter().find(|q| starts(text, q)) {
        if !about_mine {
            return text.get(q.len()..).map_or(Intent::Do, |rest| Intent::Learn { topic: clean(rest) });
        }
        return Intent::Do;
    }
    // A bare topic: a few words with no verb of work and no question of another kind ("bloom filters").
    if words <= 5 && !starts_work && !about_mine && !text.ends_with('?') && text.chars().any(char::is_alphabetic) {
        return Intent::Learn { topic: clean(text) };
    }
    Intent::Do
}

/// The topic after an opening that asks to be taught anywhere in `text` ("hello, teach me something"), if one does.
fn teach(text: &str) -> Option<&str> {
    let (at, len) = TEACH.iter().filter_map(|k| find(text, k).map(|i| (i, k.len()))).min_by_key(|&(i, _)| i)?;
    // "explain" only opens a request at the start ("can you explain" too): mid-sentence it is a word ("this doesn't
    // explain the crash").
    let opening = text.get(..at)?.trim();
    let polite = ["can you", "could you", "please", "hey", "hi", "hello", "pls"];
    if !opening.is_empty() && !polite.iter().any(|p| ends_ci(opening.trim_end_matches([',', '!']), p)) {
        return None;
    }
    let rest = clean(text.get(at.checked_add(len)?..)?);
    let rest = ["about ", "how to ", "how ", "to ", "me ", "what "]
        .iter()
        .find_map(|p| rest.strip_prefix(p))
        .unwrap_or(rest)
        .trim();
    let vague = rest.chars().filter(|c| c.is_alphanumeric()).count() < 3
        || ["something", "somthing", "anything", "a thing", "stuff"].iter().any(|v| starts(rest, v));
    Some(if vague { SURPRISE } else { rest })
}

/// Whether `text` ends with `suffix` (lower case ASCII), ASCII case ignored.
fn ends_ci(text: &str, suffix: &str) -> bool {
    let (t, s) = (text.as_bytes(), suffix.as_bytes());
    t.get(t.len().saturating_sub(s.len())..).is_some_and(|tail| tail.eq_ignore_ascii_case(s))
}

/// A topic without the punctuation and filler around it ("bloom filters work?" is "bloom filters").
fn clean(s: &str) -> &str {
    let s = s.trim().trim_start_matches([',', ':', '-']).trim().trim_end_matches(['?', '.', '!']).trim();
    [" work", " works", " actually work", " really work"].iter().rev().find_map(|w| s.strip_suffix(w)).unwrap_or(s).trim()
}

#[cfg(test)]
mod tests {
    use super::*;
    use bstd::test::assert_eq;

    fn learns(m: &str) -> &str {
        match of(m) {
            Intent::Learn { topic } => topic,
            Intent::Do => panic!("{m:?} was taken as work"),
        }
    }

    #[test]
    fn asking_to_understand_is_a_lesson() {
        assert_eq!(learns("explain bloom filters"), "bloom filters");
        assert_eq!(learns("Explain how bloom filters work?"), "bloom filters");
        assert_eq!(learns("how does TCP congestion control work"), "TCP congestion control");
        assert_eq!(learns("what is a monad?"), "a monad");
        assert_eq!(learns("bloom filters"), "bloom filters");
        assert_eq!(learns("can you explain raft"), "raft");
        assert_eq!(learns("teach me about lifetimes"), "lifetimes");
        assert_eq!(learns("hello teach me somthing?"), SURPRISE);
        assert_eq!(learns("Teach me about Ünicode"), "Ünicode", "the topic is the text's own, case and all");
    }

    #[test]
    fn asking_for_work_is_an_agents() {
        for m in [
            "fix the failing test in crates/harness",
            "write a script that renames my photos",
            "why does my build fail",
            "what is wrong with this function",
            "deploy the site",
            "this doesn't explain the crash, look again at the logs please",
            "Please Fix the build",
        ] {
            assert!(of(m) == Intent::Do, "{m:?}");
        }
    }
}
