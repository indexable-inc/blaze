//! The transcript's tool calls as a reader takes them in, derived from the reduced items (never stored): a run of calls
//! with no words of the agent's between them is one [`Run`], summed up in plain words ("Read 2 files, ran 1 shell
//! command") the way Claude Code's terminal does. The words come from each step's own outcome: a step that went well
//! counts as what it did, one that failed as what it could not do ("Searched once, couldn't fetch 1 page"), so a cell
//! whose search worked and whose fetch failed never reads as a failed search; each failure carries one plain sentence
//! ([`Call::why`]). Every call starts folded; fold state a person set lives in the app, by call id. Agent-neutral:
//! Claude's, Codex's and the harness REPL's calls alike.
//!
//! A view of a transcript, made in the allocator its caller hands (a frame's, as it is rebuilt each draw); the words are
//! written straight into the one string each summary is, nothing counted or named is allocated on the way.
use core::alloc::Allocator;

use blaze_data::Value;
use blaze_own::String;
use harness_proto::OwnedVec;
use blaze_text::{Put, Writes, text_in};

use crate::{Detail, Item, Transcript};

/// What one step of a call did, for counting in a run's summary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Act {
    Shell,
    Read,
    Edit,
    Write,
    Delete,
    Search,
    /// A directory listing or file walk (the REPL's ls, glob, du).
    List,
    /// A build, lint or test followed to a digest (the REPL's follow, cargo.*).
    Build,
    Fetch,
    Query,
    Spawn,
    /// Waiting for an earlier cell (the REPL's wait): bookkeeping, said only when it is all a run did.
    Wait,
    /// A skill's instructions loaded (the REPL's skill(name)).
    Skill,
    /// A harness REPL cell that stepped nowhere outside the REPL.
    Cell,
    Other,
}

/// How many kinds of act there are.
const ACTS: usize = 15;

impl Act {
    /// Every act, by [`Act::rank`]: what a run's words say first, first.
    const BY_RANK: [Act; ACTS] = [
        Act::Edit,
        Act::Write,
        Act::Delete,
        Act::Build,
        Act::Shell,
        Act::Spawn,
        Act::Query,
        Act::Fetch,
        Act::Search,
        Act::Cell,
        Act::Other,
        Act::Read,
        Act::List,
        Act::Skill,
        Act::Wait,
    ];

    /// Its verb (past and plain) and what it counts (one, many).
    fn parts(self) -> (&'static str, &'static str, &'static str, &'static str) {
        match self {
            Act::Shell => ("ran", "run", "shell command", "shell commands"),
            Act::Read => ("read", "read", "file", "files"),
            Act::Edit => ("edited", "edit", "file", "files"),
            Act::Write => ("wrote", "write", "file", "files"),
            Act::Delete => ("deleted", "delete", "file", "files"),
            Act::Search => ("searched", "search", "", ""),
            Act::List => ("listed", "list", "folder", "folders"),
            Act::Build => ("ran", "run", "build", "builds"),
            Act::Fetch => ("fetched", "fetch", "page", "pages"),
            Act::Query => ("ran", "run", "query", "queries"),
            Act::Spawn => ("started", "start", "session", "sessions"),
            Act::Wait => ("waited for", "wait for", "cell", "cells"),
            Act::Skill => ("read", "read", "skill", "skills"),
            Act::Cell => ("ran", "run", "cell", "cells"),
            Act::Other => ("used", "use", "tool", "tools"),
        }
    }

    /// `n` of this act in words, lower case, in `alloc`: "ran 3 shell commands", "searched once".
    #[must_use]
    pub fn words<A: Allocator>(self, n: usize, alloc: A) -> String<A> {
        text_in(alloc, |out| {
            self.put_words(n, out);
            out
        })
    }

    /// [`Act::words`], written to `out`.
    fn put_words<P: Put + ?Sized>(self, n: usize, out: &mut P) {
        let (past, _, one, many) = self.parts();
        match self {
            Act::Search if n == 1 => _ = out.str("searched once"),
            Act::Search => _ = out.str("searched ").int(n).str(" times"),
            Act::Edit | Act::Write | Act::Delete | Act::Build | Act::Shell | Act::Spawn | Act::Query | Act::Fetch
            | Act::Cell | Act::Other | Act::Read | Act::List | Act::Skill | Act::Wait => {
                out.str(past).char(' ').int(n).char(' ').str(if n == 1 { one } else { many });
            }
        }
    }

    /// `n` of this act that failed, in words, lower case, in `alloc`: "couldn't fetch 1 page", "couldn't search".
    #[must_use]
    pub fn failed_words<A: Allocator>(self, n: usize, alloc: A) -> String<A> {
        text_in(alloc, |out| {
            self.put_failed_words(n, out);
            out
        })
    }

    /// [`Act::failed_words`], written to `out`.
    fn put_failed_words<P: Put + ?Sized>(self, n: usize, out: &mut P) {
        let (_, base, one, many) = self.parts();
        match self {
            Act::Search if n == 1 => _ = out.str("couldn't search"),
            Act::Search => _ = out.str("couldn't search ").int(n).str(" times"),
            Act::Edit | Act::Write | Act::Delete | Act::Build | Act::Shell | Act::Spawn | Act::Query | Act::Fetch
            | Act::Cell | Act::Other | Act::Read | Act::List | Act::Skill | Act::Wait => {
                out.str("couldn't ").str(base).char(' ').int(n).char(' ').str(if n == 1 { one } else { many });
            }
        }
    }

    /// A harness REPL step's kind (mcp/src/effects.ts).
    #[must_use]
    pub fn of_effect(kind: &str) -> Act {
        match kind {
            "exec" => Act::Shell,
            "read" => Act::Read,
            "write" => Act::Write,
            "delete" => Act::Delete,
            "net" => Act::Fetch,
            "search" => Act::Search,
            "list" => Act::List,
            "build" => Act::Build,
            "sql" => Act::Query,
            "spawn" => Act::Spawn,
            "wait" => Act::Wait,
            "skill" => Act::Skill,
            _ => Act::Other,
        }
    }

    /// A plain tool call's act by its name: Claude Code's tools, Codex's items (harness/src/chat/codex.rs), any case.
    #[must_use]
    pub fn of_tool(name: &str) -> Act {
        let is = |k: &str| name.eq_ignore_ascii_case(k);
        if ["bash", "shell", "local_shell", "exec_command", "bashoutput"].into_iter().any(is) {
            Act::Shell
        } else if ["read", "notebookread", "view"].into_iter().any(is) {
            Act::Read
        } else if ["edit", "multiedit", "notebookedit", "apply_patch", "str_replace"].into_iter().any(is) {
            Act::Edit
        } else if is("write") {
            Act::Write
        } else if ["grep", "glob", "ls", "websearch", "web_search", "toolsearch"].into_iter().any(is) {
            Act::Search
        } else if ["webfetch", "fetch"].into_iter().any(is) {
            Act::Fetch
        } else if ["task", "agent"].into_iter().any(is) {
            Act::Spawn
        } else {
            Act::Other
        }
    }

    /// Where it comes in a run's words, what matters first: what changed (edits, writes, deletes), then what ran
    /// (builds, commands, sessions, queries), then what was looked at; waiting last. Its place in [`Act::BY_RANK`].
    fn rank(self) -> usize {
        match self {
            Act::Edit => 0,
            Act::Write => 1,
            Act::Delete => 2,
            Act::Build => 3,
            Act::Shell => 4,
            Act::Spawn => 5,
            Act::Query => 6,
            Act::Fetch => 7,
            Act::Search => 8,
            Act::Cell => 9,
            Act::Other => 10,
            Act::Read => 11,
            Act::List => 12,
            Act::Skill => 13,
            Act::Wait => 14,
        }
    }

    /// Only looking (a file read, a folder listed, a skill loaded, a wait): not worth saying beside anything else.
    fn looks(self) -> bool {
        matches!(self, Act::Read | Act::List | Act::Skill | Act::Wait)
    }
}

/// Acts counted by kind, by [`Act::rank`] (each count's index is its act's rank).
fn counted(acts: impl IntoIterator<Item = Act>) -> [usize; ACTS] {
    let mut counts = [0usize; ACTS];
    for a in acts {
        if let Some(count) = counts.get_mut(a.rank()) {
            *count = count.saturating_add(1);
        }
    }
    counts
}

/// The kinds counted, what matters first: `(act, n)` for each that came.
fn kinds(counts: &[usize; ACTS]) -> impl Iterator<Item = (Act, usize)> + Clone + '_ {
    Act::BY_RANK.into_iter().zip(counts.iter().copied()).filter(|&(_, n)| n > 0)
}

/// The most names one kind of act says before counting the rest.
const NAMED: usize = 3;

/// One kind of act in words, by name where every one of them has one: "edited chat.rs and tokens.flecs", "ran cargo
/// test", past three "edited a.rs, b.rs and 4 more files"; else counted, "edited 2 files". `names` are what each act
/// that went well was done to, in order (a name said twice counts once).
fn named_words<'n, P: Put + ?Sized>(act: Act, n: usize, names: impl Iterator<Item = (Act, &'n str)>, out: &mut P) {
    // Its first distinct names, up to as many as are ever said: what decides whether it is said by name needs no more.
    let mut mine = [""; NAMED];
    let mut distinct = 0;
    for (_, name) in names.filter(|&(a, _)| a == act) {
        if !mine.iter().take(distinct).any(|&seen| seen == name) {
            let Some(slot) = mine.get_mut(distinct) else { break };
            *slot = name;
            distinct += 1;
            if distinct == NAMED {
                break;
            }
        }
    }
    let (past, _, one, many) = act.parts();
    let named = distinct.min(n);
    let Some(shown) = mine.get(..named).filter(|s| !s.is_empty() && (named == n || named == NAMED)) else {
        act.put_words(n, out);
        return;
    };
    let rest = n - shown.len();
    out.str(past).char(' ');
    match (shown, rest) {
        ([a], 0) => _ = out.str(a),
        ([init @ .., last], 0) => _ = out.join(init.iter(), ", ").str(" and ").str(last),
        _ => _ = out.join(shown.iter(), ", ").str(" and ").int(rest).str(" more ").str(if rest == 1 { one } else { many }),
    }
}

/// Acts in words, counted by kind, what matters first, capitalised, in `alloc`: "Edited 2 files, ran 1 build".
#[must_use]
pub fn summary<A: Allocator>(acts: impl IntoIterator<Item = Act>, alloc: A) -> String<A> {
    told(acts, [], alloc)
}

/// What went well and what failed, in words, in `alloc`: the acts that went well counted by kind, what changed first,
/// then those that failed ("Edited 2 files, couldn't run 1 build"), capitalised. Looking (reads, listings, skills, waits)
/// is said only when nothing that went well did more than look: the person cares what changed, not what was read on the
/// way.
#[must_use]
pub fn told<A: Allocator>(ok: impl IntoIterator<Item = Act>, failed: impl IntoIterator<Item = Act>, alloc: A) -> String<A> {
    told_named(ok, [], failed, alloc)
}

/// [`told`], each kind that went well said by what it was done to where its names are known ([`named_words`]):
/// "Edited chat.rs and tokens.flecs, ran cargo test". `names`: what each act that went well was done to, in order (a
/// [`Call::names`], or a run's calls' in turn); walked once for each kind that went well.
#[must_use]
pub fn told_named<'n, A: Allocator, N>(ok: impl IntoIterator<Item = Act>, names: N, failed: impl IntoIterator<Item = Act>, alloc: A) -> String<A>
where
    N: IntoIterator<Item = (Act, &'n str)>,
    N::IntoIter: Clone,
{
    let names = names.into_iter();
    let (ok, failed) = (counted(ok), counted(failed));
    let did = kinds(&ok).any(|(a, _)| !a.looks());
    let busy = kinds(&ok).chain(kinds(&failed)).any(|(a, _)| a != Act::Wait);
    let keep_ok = |a: Act| if did { !a.looks() } else { !busy || a != Act::Wait };
    let keep_failed = |a: Act| !busy || a != Act::Wait;
    let mut out = String::new_in(alloc);
    let mut first = true;
    let mut sep = |out: &mut String<A>| {
        if !first {
            out.str(", ");
        }
        first = false;
    };
    for (a, n) in kinds(&ok).filter(|&(a, _)| keep_ok(a)) {
        sep(&mut out);
        named_words(a, n, names.clone(), &mut out);
    }
    for (a, n) in kinds(&failed).filter(|&(a, _)| keep_failed(a)) {
        sep(&mut out);
        a.put_failed_words(n, &mut out);
    }
    // Every piece starts with one of the verbs above or "couldn't": ASCII, so its first letter is one byte.
    if let Some(head) = out.as_mut_str().get_mut(..1) {
        head.make_ascii_uppercase();
    }
    out
}

/// One plain sentence for a failure (for the person: the model reads the whole error elsewhere), in `alloc`: its first
/// line, its first sentence, no trailing stop, at most [`WHY_CHARS`] characters; a command's "exit 2" as words.
#[must_use]
pub fn plain<A: Allocator>(s: &str, alloc: A) -> String<A> {
    let line = s.lines().map(str::trim).find(|l| !l.is_empty()).unwrap_or("");
    if let Some(code) = line.strip_prefix("exit ").filter(|c| c.parse::<i64>().is_ok()) {
        return text_in(alloc, |out| out.str("Exited with code ").str(code));
    }
    let one = line.split_once(". ").map_or(line, |(first, _)| first).trim_end_matches('.');
    cut(one, WHY_CHARS, alloc)
}

/// `s` in `alloc`, cut to `n` characters with an ellipsis when it is longer.
fn cut<A: Allocator>(s: &str, n: usize, alloc: A) -> String<A> {
    match s.char_indices().nth(n).and_then(|(i, _)| s.get(..i)) {
        Some(prefix) => text_in(alloc, |out| out.str(prefix).char('\u{2026}')),
        None => String::from_str_in(s, alloc),
    }
}

/// The most characters a failure's sentence keeps.
pub const WHY_CHARS: usize = 140;

/// One tool call as the grouping sees it.
#[derive(Clone, PartialEq, Eq)]
pub struct Call<A: Allocator> {
    /// The call's block id: the key its fold state is kept by.
    pub block: String<A>,
    /// What it did, one act per step that went well or still runs (a call that edited three files is three edits).
    pub acts: OwnedVec<Act, A>,
    /// What it could not do: one act per step that failed (a cell that threw with no step of its own: one Cell).
    pub fails: OwnedVec<Act, A>,
    /// What each act that went well was done to, where it names one ([`name_of`]: a file, a command, a host), in order:
    /// what a run's words say instead of a bare count.
    pub names: OwnedVec<(Act, String<A>), A>,
    /// Each failure in one plain sentence ([`plain`]), in order.
    pub why: OwnedVec<String<A>, A>,
    /// It failed: an error result, a cell that threw, a step that failed (a command's non-zero exit).
    pub failed: bool,
    /// Still running.
    pub running: bool,
    /// It draws a view (a harness REPL cell's generated UI): the view is the point of the call, so it never folds away
    /// and never joins a run.
    pub draws: bool,
}

impl<A: Allocator> Call<A> {
    /// A shell call: a command (Claude's Bash, Codex's shell) or a cell that ran one.
    #[must_use]
    pub fn shell(&self) -> bool {
        self.acts.as_slice().contains(&Act::Shell) || self.fails.as_slice().contains(&Act::Shell)
    }

    /// Its names as [`told_named`] takes them.
    fn named(&self) -> impl Iterator<Item = (Act, &str)> + Clone {
        self.names.iter().map(|(a, n)| (*a, n.as_str()))
    }

    /// What it did, in words, in `alloc` ([`told`]).
    #[must_use]
    pub fn summary<B: Allocator>(&self, alloc: B) -> String<B> {
        told_named(self.acts.iter().copied(), self.named(), self.fails.iter().copied(), alloc)
    }
}

/// Deepest UI list nesting inspected for drawable nodes (matches JSON's shipped depth limit).
const MAX_UI_DEPTH: usize = 128;

/// Whether a shown value or genui tree has something to draw (not null, not an empty list of views).
fn draws<A: Allocator>(ui: &Value<A>) -> bool {
    draws_at(ui, MAX_UI_DEPTH)
}

fn draws_at<A: Allocator>(ui: &Value<A>, left: usize) -> bool {
    match ui {
        Value::List(a) => left > 0 && a.iter().any(|child| draws_at(child, left - 1)),
        Value::Map(o) => o.contains_key("type"),
        Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Text(_) | Value::Bytes(_) => false,
    }
}

/// Item `i` of `t` as a call, if it is one, in `alloc`.
#[must_use]
pub fn call<A: Allocator + Copy, B: Allocator + Copy>(t: &Transcript<A>, i: usize, alloc: B) -> Option<Call<B>> {
    let Item::Tool { block, name, input, result, done, .. } = t.items.get(i)? else { return None };
    let detail: Option<&Detail<A>> = t.details.get(block.as_str());
    let (mut acts, mut fails, mut why, mut names) = (OwnedVec::new_in(alloc), OwnedVec::new_in(alloc), OwnedVec::new_in(alloc), OwnedVec::new_in(alloc));
    match detail {
        Some(d) => {
            for e in d.effects.iter() {
                let a = Act::of_effect(&e.kind);
                if e.status == "error" {
                    fails.push(a);
                    why.push(plain(&e.detail, alloc));
                } else {
                    acts.push(a);
                    names.extend(name_of(a, &e.target, alloc).map(|n| (a, n)));
                }
            }
            if d.status == "error" {
                // A cell that threw: its own error, said once (a step's failure it rethrew is said already).
                let msg = plain(d.value.get("message").and_then(Value::as_str).unwrap_or(""), alloc);
                if !msg.is_empty() && !why.as_slice().contains(&msg) {
                    why.push(msg);
                }
                if fails.is_empty() {
                    fails.push(Act::Cell);
                }
            } else if d.effects.is_empty() {
                acts.push(Act::Cell);
            }
        }
        None => {
            // A Codex patch names every file it changed.
            let n = if name == "apply_patch" { input.get("paths").and_then(Value::as_list).map_or(1, |p| p.len().max(1)) } else { 1 };
            let a = Act::of_tool(name);
            match result {
                Some(r) if r.error => {
                    fails.extend(core::iter::repeat(a).take(n));
                    why.push(plain(&r.text, alloc));
                }
                Some(_) | None => {
                    acts.extend(core::iter::repeat(a).take(n));
                    names.extend(tool_targets(name, input).filter_map(|t| name_of(a, t, alloc)).map(|n| (a, n)));
                }
            }
        }
    }
    why.retain(|w| !w.is_empty());
    let failed = !fails.is_empty();
    let running = match detail {
        Some(d) => d.status == "running",
        None => result.is_none() && (!done || t.busy),
    };
    let draws = detail.is_some_and(|d| draws(&d.ui));
    Some(Call { block: block.clone_in(alloc), acts, fails, names, why, failed, running, draws })
}

/// The keys a plain tool call's input names what it was done to under, the first one present taken.
const TARGET_KEYS: [&str; 7] = ["file_path", "notebook_path", "path", "command", "cmd", "url", "description"];

/// What a plain tool call (Claude Code's, Codex's) was done to, from its input: a file's path, a patch's paths, a
/// command, a page, a sub-agent's description.
fn tool_targets<'v, A: Allocator>(name: &str, input: &'v Value<A>) -> impl Iterator<Item = &'v str> {
    let patch = name == "apply_patch";
    let paths: &'v [Value<A>] = if patch { input.get("paths").and_then(Value::as_list).unwrap_or(&[]) } else { &[] };
    let one = if patch { None } else { TARGET_KEYS.iter().find_map(|k| input.get(k).and_then(Value::as_str)) };
    paths.iter().filter_map(Value::as_str).chain(one)
}

/// The name a run's words give what `act` was done to (`target`: a path, a command, a URL), in `alloc`: a file by its
/// name, a command by its first words, a page by its host, a session by what it was asked; None for what has no useful
/// name (a search, a wait, a cell).
fn name_of<A: Allocator>(act: Act, target: &str, alloc: A) -> Option<String<A>> {
    let t = target.lines().map(str::trim).find(|l| !l.is_empty())?;
    match act {
        Act::Read | Act::Edit | Act::Write | Act::Delete | Act::List => {
            let name = t.trim_end_matches('/').rsplit('/').next().unwrap_or(t);
            (!name.is_empty()).then(|| String::from_str_in(name, alloc))
        }
        Act::Shell | Act::Build => {
            // Past `cd <dir> &&` and leading VAR=value: the program and its first words.
            let mut rest = t;
            while let Some(after) = rest.strip_prefix("cd ") {
                match after.split_once("&&") {
                    Some((_, command)) => rest = command.trim_start(),
                    None => break,
                }
            }
            let mut words = rest
                .split_whitespace()
                .skip_while(|w| w.split_once('=').is_some_and(|(k, _)| !k.is_empty() && k.chars().all(|c| c == '_' || c.is_ascii_alphanumeric())))
                .take(3)
                .map(|w| if w.starts_with('/') { w.rsplit('/').next().unwrap_or(w) } else { w })
                .peekable();
            words.peek()?;
            let mut s = text_in(alloc, |out| out.join(words, " "));
            if let Some((i, _)) = s.char_indices().nth(32) {
                s.truncate(i);
                s.push('\u{2026}');
            }
            Some(s)
        }
        Act::Fetch => t
            .split("://")
            .nth(1)
            .and_then(|r| r.split(['/', '?', '#']).next())
            .filter(|host| !host.is_empty())
            .map(|host| String::from_str_in(host, alloc)),
        Act::Spawn => Some(cut(t, 32, alloc)),
        Act::Query | Act::Search | Act::Cell | Act::Other | Act::Skill | Act::Wait => None,
    }
}

/// Calls in a row, with what came between them that is not the agent's words (its reasoning, a text block not yet
/// written to): a run's members in order.
#[derive(Clone, PartialEq, Eq)]
pub struct Run<A: Allocator> {
    /// Item indices from the run's first call to its last, the reasoning between them included.
    pub items: OwnedVec<usize, A>,
    /// Its calls (item index and call), in order.
    pub calls: OwnedVec<(usize, Call<A>), A>,
}

impl<A: Allocator> Run<A> {
    /// The key a run's own fold state is kept by, in `alloc`: its first call's id (a run only grows at its end).
    #[must_use]
    pub fn key<B: Allocator>(&self, alloc: B) -> String<B> {
        let first = self.calls.first().map_or("", |(_, c)| c.block.as_str());
        text_in(alloc, |out| out.str("run:").str(first))
    }

    /// What its calls did, in words, in `alloc`, what matters first: "Read 2 files, ran 1 shell command"; what failed
    /// after, as what could not be done ([`told`]).
    #[must_use]
    pub fn summary<B: Allocator>(&self, alloc: B) -> String<B> {
        let names = self.calls.iter().flat_map(|(_, c)| c.named());
        told_named(self.calls.iter().flat_map(|(_, c)| c.acts.iter().copied()), names, self.calls.iter().flat_map(|(_, c)| c.fails.iter().copied()), alloc)
    }

    /// How many of its calls failed.
    #[must_use]
    pub fn failed(&self) -> usize {
        self.calls.iter().filter(|(_, c)| c.failed).count()
    }

    /// Its failures, one plain sentence each, in order, each said once (borrowed from its calls; the list in `alloc`).
    #[must_use]
    pub fn why<B: Allocator>(&self, alloc: B) -> OwnedVec<&str, B> {
        let mut out = OwnedVec::new_in(alloc);
        for w in self.calls.iter().flat_map(|(_, c)| c.why.iter()) {
            if !out.as_slice().contains(&w.as_str()) {
                out.push(w.as_str());
            }
        }
        out
    }

    /// One of its calls is still running.
    #[must_use]
    pub fn running(&self) -> bool {
        self.calls.iter().any(|(_, c)| c.running)
    }
}

/// A stretch of the transcript as drawn: one item, or a run of calls.
#[derive(Clone, PartialEq, Eq)]
pub enum Piece<A: Allocator> {
    Item(usize),
    Run(Run<A>),
}

/// The transcript's items as pieces.
#[derive(Clone, PartialEq, Eq)]
pub struct Grouped<A: Allocator> {
    pub pieces: OwnedVec<Piece<A>, A>,
}

/// An item that draws nothing (a block not yet written to, reasoning with no words) or only reasoning: it neither ends a
/// run nor counts in one.
fn quiet<A: Allocator>(it: &Item<A>) -> bool {
    match it {
        Item::Text { text, .. } => text.trim().is_empty(),
        Item::Thinking { .. } => true,
        Item::Tool { .. } | Item::User { .. } | Item::Note { .. } | Item::Error { .. } | Item::TurnEnd { .. } => false,
    }
}

/// The calls (and quiet items after each) gathered since the last thing that ends a run, as pieces: a run when there
/// are two calls or more (the quiet items before its first call and after its last outside it: nothing came after
/// those yet), else each an item. Leaves the call list empty.
fn flush<B: Allocator + Copy>(pending: core::ops::Range<usize>, calls: &mut OwnedVec<(usize, Call<B>), B>, pieces: &mut OwnedVec<Piece<B>, B>, alloc: B) {
    if let [(first, _), .., (last, _)] = calls.as_slice() {
        let (first, last) = (*first, *last);
        pieces.extend((pending.start..first).map(Piece::Item));
        let mut inside = OwnedVec::new_in(alloc);
        inside.extend(first..=last);
        let calls = core::mem::replace(calls, OwnedVec::new_in(alloc));
        pieces.push(Piece::Run(Run { items: inside, calls }));
        pieces.extend((last + 1..pending.end).map(Piece::Item));
    } else {
        pieces.extend(pending.map(Piece::Item));
    }
    calls.clear();
}

impl<B: Allocator + Copy> Grouped<B> {
    /// Group a transcript's items, in `alloc`.
    #[must_use]
    pub fn of<A: Allocator + Copy>(t: &Transcript<A>, alloc: B) -> Self {
        let mut pieces = OwnedVec::new_in(alloc);
        let mut start = 0;
        let mut calls = OwnedVec::new_in(alloc);
        for (i, it) in t.items.iter().enumerate() {
            match call(t, i, alloc) {
                Some(c) if !c.draws => calls.push((i, c)),
                None if quiet(it) => {}
                Some(_) | None => {
                    flush(start..i, &mut calls, &mut pieces, alloc);
                    pieces.push(Piece::Item(i));
                    start = i + 1;
                }
            }
        }
        flush(start..t.items.len(), &mut calls, &mut pieces, alloc);
        Grouped { pieces }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_data::value;
    use blaze_own::testing::TestHeap;
    use harness_proto::event::Event;

    const H: TestHeap = TestHeap;

    fn transcript(groups: &[&[Value<TestHeap>]]) -> Transcript<TestHeap> {
        let mut t = Transcript::new_in(H);
        for l in groups.iter().copied().flatten() {
            t.apply(&bstd::test::expect_ok(Event::from_json(l, H).ok_or("invalid event fixture")));
        }
        t
    }

    fn tool(id: &str, name: &str, input: Value<TestHeap>, out: &str, error: bool) -> [Value<TestHeap>; 2] {
        [
            value!(in H; {"ev": "tool_call", "block": id, "name": name, "input": input}),
            value!(in H; {"ev": "tool_result", "block": id, "text": out, "error": error}),
        ]
    }

    fn runs(g: &Grouped<TestHeap>) -> impl Iterator<Item = &Run<TestHeap>> {
        g.pieces.iter().filter_map(|p| if let Piece::Run(r) = p { Some(r) } else { None })
    }

    /// Calls with only reasoning between them are one run, summed up in words by kind in the order each came, what
    /// failed said as what could not be done; prose ends a run; a lone call is no run.
    #[test]
    fn runs_group_and_say_what_failed() -> Result<(), &'static str> {
        let t = transcript(&[
            &[value!(in H; {"ev": "user", "text": "go"})],
            &tool("a", "Read", value!(in H; {"file_path": "x"}), "x", false),
            &[value!(in H; {"ev": "block", "block": "th", "kind": "thinking", "text": "hmm"})],
            &tool("b", "Bash", value!(in H; {"command": "false"}), "boom. more", true),
            &tool("c", "Read", value!(in H; {"file_path": "y"}), "y", false),
            &[value!(in H; {"ev": "block", "block": "m", "kind": "text", "text": "Now searching."})],
            &tool("d", "Grep", value!(in H; {"pattern": "p"}), "", false),
            &[value!(in H; {"ev": "block", "block": "m2", "kind": "text", "text": "And:"})],
            &tool("e", "apply_patch", value!(in H; {"paths": ["a", "b"]}), "completed", false),
            &tool("f", "shell", value!(in H; {"command": "ls"}), "a b", false),
            &[value!(in H; {"ev": "turn_end", "ok": true, "stop": "end_turn"})],
        ]);
        let g = Grouped::of(&t, H);
        let mut rs = runs(&g);
        let (r0, r1) = (rs.next().ok_or("missing first run")?, rs.next().ok_or("missing second run")?);
        assert!(rs.next().is_none(), "two runs");
        assert_eq!(r0.summary(H), "Read x and y, couldn't run 1 shell command", "what it was done to, by name");
        assert!(r0.why(H) == ["boom"]);
        assert!(r0.items == [1, 2, 3, 4], "the reasoning between its calls is inside it");
        assert_eq!(r0.failed(), 1);
        assert_eq!(r0.key(H), "run:a");
        assert_eq!(r1.summary(H), "Edited a and b, ran ls");
        // The lone Grep between two prose blocks is an item of its own.
        assert!(g.pieces.as_slice().contains(&Piece::Item(6)));
        Ok(())
    }

    /// A harness REPL cell counts its steps by how each went; one that draws a view stands alone, between runs, and
    /// never folds into one; a wait is said only when it is all that was done.
    #[test]
    fn cells_count_steps_by_outcome_and_views_stand_alone() -> Result<(), &'static str> {
        let cell = |id: &str, effects: Value<TestHeap>, ui: Value<TestHeap>| {
            let [made, returned] = tool(id, "ts", value!(in H; {"code": "x"}), "", false);
            let detail = value!(in H; {"ev": "tool_detail", "block": id, "status": "done", "ms": 3, "code": "x",
                "effects": effects, "value": null, "ui": ui});
            [made, returned, detail]
        };
        let exec = |code: u8| {
            let status = if code == 0 { "ok" } else { "error" };
            let detail = text_in(H, |o| o.str("exit ").int(code));
            value!(in H; {"kind": "exec", "done": "Ran x", "status": status, "detail": detail})
        };
        let t = transcript(&[
            &[value!(in H; {"ev": "user", "text": "go"})],
            &cell("a", value!(in H; [exec(0), exec(0)]), Value::Null),
            &cell("b", value!(in H; [exec(1)]), Value::Null),
            &cell("v", value!(in H; []), value!(in H; {"type": "Text", "props": {}, "children": []})),
            &cell("c", value!(in H; []), Value::Null),
            &cell(
                "d",
                value!(in H; [
                    {"kind": "search", "done": "Searched", "status": "ok"},
                    {"kind": "net", "done": "Fetched localhost", "status": "error", "detail": "No browser is connected"},
                    {"kind": "wait", "done": "Waited", "status": "ok"}
                ]),
                Value::Null,
            ),
        ]);
        let g = Grouped::of(&t, H);
        let mut rs = runs(&g);
        let (r0, r1) = (rs.next().ok_or("missing first run")?, rs.next().ok_or("missing second run")?);
        assert!(rs.next().is_none(), "two runs");
        assert_eq!(r0.summary(H), "Ran 2 shell commands, couldn't run 1 shell command");
        assert!(r0.why(H) == ["Exited with code 1"]);
        assert!(g.pieces.as_slice().contains(&Piece::Item(3)), "the view stands alone");
        assert_eq!(r1.summary(H), "Searched once, ran 1 cell, couldn't fetch 1 page");
        assert!(r1.why(H) == ["No browser is connected"]);
        assert_eq!(told([Act::Wait], [], H), "Waited for 1 cell");
        Ok(())
    }

    /// The REPL's typed calls count as what they did: reads, searches, listings and builds, never shell commands; what
    /// ran leads, and the looking on the way is left unsaid beside it.
    #[test]
    fn typed_calls_sum_up_in_words() {
        let kinds = ["skill", "read", "read", "search", "read", "list", "search", "build"];
        assert_eq!(summary(kinds.map(Act::of_effect), H), "Ran 1 build, searched 2 times");
        let looked = ["read", "list", "read", "skill"];
        assert_eq!(summary(looked.map(Act::of_effect), H), "Read 2 files, listed 1 folder, read 1 skill", "only looking is said when it is all");
        let edits = ["a.rs", "b.rs", "c.rs", "d.rs", "e.rs"].map(|n| (Act::Edit, n));
        let said = text_in(H, |o| {
            named_words(Act::Edit, 5, edits.into_iter(), o);
            o
        });
        assert_eq!(said, "edited a.rs, b.rs, c.rs and 2 more files", "past three, the rest counted");
        let said = text_in(H, |o| {
            named_words(Act::Shell, 1, [(Act::Shell, "cargo test")].into_iter(), o);
            o
        });
        assert_eq!(said, "ran cargo test");
        assert_eq!(Act::of_tool("MultiEdit"), Act::Edit, "any case");
    }

    #[test]
    fn deep_ui_nesting_is_bounded_and_empty_fetch_host_is_counted() {
        let mut ui = value!(in H; {"type": "Text"});
        assert!(draws(&ui));
        for _ in 0..=MAX_UI_DEPTH {
            let mut list = blaze_own::Vec::new_in(H);
            list.push(ui);
            ui = Value::List(list);
        }
        assert!(!draws(&ui));
        assert!(name_of(Act::Fetch, "https://", H).is_none());
        assert!(name_of(Act::Fetch, "https:///path", H).is_none());
        assert!(name_of(Act::Fetch, "https://?q=1", H).is_none());
        assert!(name_of(Act::Fetch, "https://#frag", H).is_none());
        assert_eq!(name_of(Act::Fetch, "https://example.com/a", H).as_ref().map(String::as_str), Some("example.com"));
        assert_eq!(name_of(Act::Fetch, "https://example.com?q=1", H).as_ref().map(String::as_str), Some("example.com"));
        assert_eq!(name_of(Act::Fetch, "https://example.com#sec", H).as_ref().map(String::as_str), Some("example.com"));
    }
}
