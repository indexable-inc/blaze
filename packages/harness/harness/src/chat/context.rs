//! What a chat's context holds, part by part: the `parts` and `last` of a `context` event (harness-proto's
//! `Body::Context`), the chat footer meter's popover. Each part says whether it is the agent's own count or an estimate
//! of harness's, and which:
//!
//! - claude answers a `get_context_usage` control request (its `/context`) with its categories (system prompt, system
//!   and MCP tools, MCP server instructions, memory files, skills, messages) and a split of the messages (user,
//!   assistant, tool calls, tool results), each counted with Anthropic's `count_tokens` endpoint; those are claude's
//!   counts ([`claude_parts`]). Counted one part at a time, they add up to a little more than the call's exact input.
//! - codex says only its exact total and its split (input, cached, output, reasoning). Harness counts what it can see
//!   itself with the o200k_base tokenizer ([`Ledger`]): its system note's topics, and the messages that went by. The rest
//!   (codex's own prompt and tool definitions, a resumed thread's history, a compaction's summary) is the exact total
//!   less those, named as such.
//! - The harness note's topics (`profiles::SYSTEM_NOTE_PARTS`, one file each under `system_note/`) are always counted by
//!   harness with o200k_base ([`note_parts`]): neither agent splits its system prompt. o200k_base is OpenAI's tokenizer
//!   (GPT-5's); Claude's is not public, so for claude its counts are labelled estimates.
//!
//! Pure functions of what the adapters read; no IO. Every part is built in the allocator handed in.
#![blaze::sans_io]

use super::ContextPart;
use crate::json::{self, J};
use crate::proto::{self, Body, H, List};
use harness_proto::event::{ContextCall, Kind};

const O200K: &str = ContextPart::O200K;
const REST: &str = ContextPart::REST;

/// `text`'s tokens under o200k_base.
#[must_use]
pub fn count(text: &str, _a: H) -> u64 {
    u64::try_from(tiktoken_rs::o200k_base_singleton().encode_ordinary(text).len()).unwrap_or(u64::MAX)
}

/// The harness note's topics, each a split of the part `of` (claude's `system_prompt`, codex's `note`), in `a`.
#[must_use]
pub fn note_parts(of: &str, a: H) -> List<ContextPart> {
    let topics = crate::profiles::SYSTEM_NOTE_PARTS;
    let mut out = List::with_capacity_in(topics.len(), a);
    for (topic, text) in topics.iter() {
        out.push(ContextPart {
            id: proto::text(&format!("note.{topic}"), a),
            name: proto::text(&format!("{topic}.md"), a),
            tokens: count(text.trim(), a),
            of: proto::text(of, a),
            estimate: proto::text(O200K, a),
        });
    }
    out
}

fn part(id: &str, name: &str, tokens: u64, of: &str, estimate: &str, a: H) -> ContextPart {
    ContextPart {
        id: proto::text(id, a),
        name: proto::text(name, a),
        tokens,
        of: proto::text(of, a),
        estimate: proto::text(estimate, a),
    }
}

/// The parts of claude's `get_context_usage` answer (`detail: "full"`): its used categories in its order, the harness
/// note's topics under its system prompt, and its split of the messages under them. Claude leaves out the messages
/// category when the split is all it has (after a turn, as 2.1.319 does): then the split's sum stands for it.
///
/// Its messages category is exact (2.1.319: the call's total less the other categories), its split is not: it counts
/// every entry of its transcript, and its `attachmentTokens` sums every attachment there, the memory files, skill and
/// deferred-tool listings that the categories already count among them, so it can pass the messages it is said to be a
/// part of (a popover read "Reminders 9.2k" under "Messages 1.1k" of a 7.3k context). It is never shown. What the
/// messages hold past the split's user, assistant, tool call and tool result counts (the reminders a turn carries: the
/// date, a listing that changed) is the messages less those, `messages.other`, so the rows under it add up to it. The
/// parts are in `a`.
#[must_use]
pub fn claude_parts(answer: J<'_>, a: H) -> List<ContextPart> {
    let mut out = List::new_in(a);
    let mut messages = None;
    for c in answer.k("categories").items().filter(|c| c.k("kind").is("used")) {
        let (Some(id), Some(tokens)) = (c.k("id").str(), c.k("tokens").u64()) else { continue };
        out.push(part(id, c.k("name").str().unwrap_or(id), tokens, "", "", a));
        if id == "system_prompt" {
            out.extend(note_parts("system_prompt", a));
        }
        if id == "messages" {
            messages = Some(tokens);
        }
    }
    let b = answer.k("messageBreakdown");
    let n = |k: &str| b.k(k).u64().unwrap_or(0);
    let split = [
        ("messages.user", "User", n("userMessageTokens")),
        ("messages.assistant", "Assistant", n("assistantMessageTokens")),
        ("messages.tool_calls", "Tool calls", n("toolCallTokens")),
        ("messages.tool_results", "Tool results", n("toolResultTokens")),
    ];
    let said = split.iter().map(|s| s.2).fold(0, u64::saturating_add);
    if messages.is_none() && said > 0 {
        out.push(part("messages", "Messages", said, "", "", a));
    }
    if messages.is_some() || said > 0 {
        out.extend(split.iter().filter(|s| s.2 > 0).map(|&(id, name, t)| part(id, name, t, "messages", "", a)));
    }
    if let Some(other) = messages.map(|m| m.saturating_sub(said)).filter(|o| *o > 0) {
        out.push(part("messages.other", "Reminders and other", other, "messages", "", a));
    }
    out
}

/// Claude's last call's split, from its usage (`input_tokens`, `cache_read_input_tokens`, `cache_creation_input_tokens`,
/// `output_tokens`), with the turn's thinking (`thinking`, from the turn's `result`).
#[must_use]
pub fn claude_call(u: J<'_>, thinking: Option<u64>) -> ContextCall {
    let n = |k: &str| u.k(k).u64().unwrap_or(0);
    ContextCall {
        input: n("input_tokens"),
        cache_read: n("cache_read_input_tokens"),
        cache_write: n("cache_creation_input_tokens"),
        output: n("output_tokens"),
        thinking,
    }
}

/// Codex's last call's split, from `thread/tokenUsage/updated`'s `last` (`inputTokens` counts the cached ones too).
#[must_use]
pub fn codex_call(last: J<'_>) -> ContextCall {
    let n = |k: &str| last.k(k).u64().unwrap_or(0);
    ContextCall {
        input: n("inputTokens").saturating_sub(n("cachedInputTokens")),
        cache_read: n("cachedInputTokens"),
        cache_write: 0,
        output: n("outputTokens"),
        thinking: last.k("reasoningOutputTokens").u64(),
    }
}

/// The messages of a conversation as they went by, counted with o200k_base: what harness can say of an agent that
/// splits nothing (codex). Only whole forms count (a block, a call, a result, a user message), never partials.
#[derive(Default)]
pub struct Ledger {
    user: u64,
    assistant: u64,
    /// The thinking harness saw: codex's summaries (its reasoning itself is encrypted, and not counted here).
    thinking: u64,
    calls: u64,
    results: u64,
}

impl Ledger {
    /// The person's message.
    pub fn user(&mut self, text: &str, a: H) {
        self.user += count(text, a);
    }

    /// An event the agent's adapter made; its text measured in `a`.
    pub fn see(&mut self, b: &Body, a: H) {
        match b {
            Body::Block { kind: Kind::Text, text, .. } => self.assistant += count(text, a),
            Body::Block { kind: Kind::Thinking, text, .. } => self.thinking += count(text, a),
            // The input's compact JSON text, keys sorted (as serde_json wrote it before the input was blaze-data's).
            Body::ToolCall { name, input, .. } => self.calls += count(name, a) + count(&json::line(input, a), a),
            Body::ToolResult { text, .. } => self.results += count(text, a),
            Body::Session { .. }
            | Body::Models { .. }
            | Body::Choice { .. }
            | Body::Context(_)
            | Body::Plan { .. }
            | Body::User { .. }
            | Body::Busy { .. }
            | Body::BlockStart { .. }
            | Body::Delta { .. }
            | Body::ToolStart { .. }
            | Body::ToolDelta { .. }
            | Body::ToolDetail(_)
            | Body::Note { .. }
            | Body::Error { .. }
            | Body::TurnEnd { .. } => {}
        }
    }

    /// The context was compacted: what it held of the messages is a summary now, part of the rest.
    pub fn compacted(&mut self) {
        *self = Self::default();
    }

    /// The parts of a context of `used` tokens (the agent's exact total): the harness note and its topics, the messages
    /// and their split, then the rest, `rest` naming what it is; in `a`.
    #[must_use]
    pub fn parts(&self, used: u64, rest: &str, a: H) -> List<ContextPart> {
        let topics = note_parts("note", a);
        let note: u64 = topics.iter().map(|p| p.tokens).sum();
        let split = [
            ("messages.user", "User", self.user),
            ("messages.assistant", "Assistant", self.assistant),
            ("messages.thinking", "Thinking summaries", self.thinking),
            ("messages.tool_calls", "Tool calls", self.calls),
            ("messages.tool_results", "Tool results", self.results),
        ];
        let messages: u64 = split.iter().map(|s| s.2).sum();
        let mut out = List::with_capacity_in(topics.len() + split.len() + 3, a);
        out.push(part("note", "Harness note", note, "", O200K, a));
        out.extend(topics);
        if messages > 0 {
            out.push(part("messages", "Messages", messages, "", O200K, a));
            out.extend(split.iter().filter(|s| s.2 > 0).map(|&(id, name, t)| part(id, name, t, "messages", O200K, a)));
        }
        out.push(part("rest", rest, used.saturating_sub(note + messages), "", REST, a));
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_data::value;

    fn h() -> H {
        blaze_own::testing::heap().shared()
    }

    /// Claude's answer as 2.1.319 gives it after a turn: no messages category, the split stands for it, the note's topics
    /// under the system prompt, nothing of claude's labelled an estimate.
    #[test]
    fn claude_answer_after_a_turn() {
        let a = value!(in h(); {
            "categories": [
                {"id": "system_prompt", "name": "System prompt", "tokens": 3796, "kind": "used"},
                {"id": "mcp_tools", "name": "MCP tools", "tokens": 6201, "kind": "used"},
                {"id": "autocompact_buffer", "name": "Autocompact buffer", "tokens": 33000, "kind": "buffer"},
                {"id": "free_space", "name": "Free space", "tokens": 234830, "kind": "free"},
            ],
            "messageBreakdown": {"toolCallTokens": 0, "toolResultTokens": 0, "attachmentTokens": 33240,
                "assistantMessageTokens": 11, "userMessageTokens": 11},
        });
        let p = claude_parts(J::of(&a), h());
        let ids: Vec<&str> = p.iter().map(|p| p.id.as_str()).collect();
        let topics = crate::profiles::SYSTEM_NOTE_PARTS.len();
        assert_eq!(ids[0], "system_prompt");
        assert!(ids[1..=topics].iter().all(|i| i.starts_with("note.")));
        assert!(p.iter().any(|p| p.id == "note.goals" && p.tokens > 0), "the always-on objective policy is visible in launch context accounting");
        assert_eq!(&ids[topics + 1..], ["mcp_tools", "messages", "messages.user", "messages.assistant"]);
        assert_eq!(p.iter().find(|p| p.id == "messages").map(|p| p.tokens), Some(22));
        assert!(p.iter().filter(|p| !p.id.starts_with("note.")).all(|p| p.estimate.is_empty()));
        assert!(p.iter().filter(|p| p.id.starts_with("note.")).all(|p| p.estimate == O200K && p.of == "system_prompt"));
    }

    /// The answer that read "Reminders 9.2k" under "Messages 1.1k" of a 7.3k context: claude's transcript-wide attachment
    /// count is not shown; the messages' rows are claude's split and what the messages hold past it, and add up to them.
    #[test]
    fn claude_messages_split_adds_up() {
        let a = value!(in h(); {
            "categories": [
                {"id": "system_prompt", "name": "System prompt", "tokens": 3796, "kind": "used"},
                {"id": "mcp_tools", "name": "MCP tools", "tokens": 2400, "kind": "used"},
                {"id": "messages", "name": "Messages", "tokens": 1100, "kind": "used"},
            ],
            "messageBreakdown": {"toolCallTokens": 120, "toolResultTokens": 80, "attachmentTokens": 9200,
                "assistantMessageTokens": 300, "userMessageTokens": 400},
        });
        let p = claude_parts(J::of(&a), h());
        let under: Vec<(&str, u64)> = p.iter().filter(|p| p.of == "messages").map(|p| (p.id.as_str(), p.tokens)).collect();
        assert_eq!(
            under,
            [
                ("messages.user", 400),
                ("messages.assistant", 300),
                ("messages.tool_calls", 120),
                ("messages.tool_results", 80),
                ("messages.other", 200)
            ]
        );
        assert_eq!(under.iter().map(|u| u.1).sum::<u64>(), 1100);
        assert!(p.iter().all(|p| p.tokens != 9200));
    }

    /// Codex's parts add up to its exact total: the rest is what harness's counts leave.
    #[test]
    fn codex_parts_add_up() {
        let mut l = Ledger::default();
        l.user("count the files in src", h());
        let (a, t) = (h(), |s: &str| proto::text(s, h()));
        l.see(&Body::ToolCall { block: t("c"), name: t("ts"), input: value!(in a; {"code": "await glob('src/*')"}) }, a);
        l.see(&Body::ToolResult { block: t("c"), text: t("a.rs\nb.rs\nc.rs"), error: false }, a);
        l.see(&Body::Block { block: t("m"), kind: Kind::Text, text: t("3 files.") }, a);
        let used = 20_000;
        let p = l.parts(used, "Codex's prompt and tools", a);
        let whole: u64 = p.iter().filter(|p| p.of.is_empty()).map(|p| p.tokens).sum();
        assert_eq!(whole, used);
        assert_eq!(p.last().map(|p| p.estimate.as_str()), Some(REST));
        l.compacted();
        assert!(l.parts(used, "rest", a).iter().all(|p| !p.id.starts_with("messages")));
    }
}
