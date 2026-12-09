#![blaze::sans_io]

use blaze_script::json;

use super::lang::{NodeSpec, globs_overlap};

#[derive(Clone, Debug)]
pub(super) struct Fact {
    pub(super) id: u64,
    pub(super) ts_ms: u64,
    pub(super) author: String,
    pub(super) kind: String,
    pub(super) args: Vec<String>,
    pub(super) summary: String,
}

#[derive(Clone, Debug)]
pub(super) struct ForbidRule {
    pub(super) id: u64,
    pub(super) key: String,
    pub(super) mode: String,
    pub(super) author: String,
    pub(super) ts_ms: u64,
    pub(super) reason: String,
}

#[derive(Clone, Debug)]
pub(super) struct Lease {
    pub(super) id: u64,
    pub(super) pattern: String,
    pub(super) holder: String,
    pub(super) acquired_ms: u64,
    pub(super) worktree: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PeerMessageKind {
    Steer,
    Interrupt,
    Fact,
    Done,
}

#[derive(Clone, Debug)]
pub(super) struct PeerMessage {
    pub(super) id: u64,
    pub(super) ts_ms: u64,
    pub(super) from: String,
    pub(super) to: String,
    pub(super) kind: PeerMessageKind,
    pub(super) body: String,
}

#[derive(Default)]
pub(super) struct Board {
    next_id: u64,
    pub(super) facts: Vec<Fact>,
    pub(super) forbids: Vec<ForbidRule>,
    pub(super) leases: Vec<Lease>,
    pub(super) messages: Vec<PeerMessage>,
}

impl Board {
    fn id(&mut self) -> u64 {
        self.next_id += 1;
        self.next_id
    }

    pub(super) fn post_fact(
        &mut self,
        ts_ms: u64,
        author: &str,
        kind: &str,
        args: Vec<String>,
        summary: &str,
    ) -> u64 {
        let id = self.id();
        if kind == "forbid"
            && let Some(key) = args.first().filter(|key| !key.is_empty())
        {
            let mode = args.get(1).map_or("", String::as_str);
            self.add_forbid(ts_ms, author, key, mode, summary);
        }
        self.facts.push(Fact {
            id,
            ts_ms,
            author: author.to_owned(),
            kind: kind.to_owned(),
            args,
            summary: summary.to_owned(),
        });
        id
    }

    pub(super) fn add_forbid(
        &mut self,
        ts_ms: u64,
        author: &str,
        key: &str,
        mode: &str,
        reason: &str,
    ) -> u64 {
        let id = self.id();
        self.forbids.push(ForbidRule {
            id,
            key: key.to_owned(),
            mode: mode.to_owned(),
            author: author.to_owned(),
            ts_ms,
            reason: reason.to_owned(),
        });
        id
    }

    pub(super) fn matching_forbid(&self, node: &NodeSpec) -> Option<&ForbidRule> {
        self.forbids.iter().find(|rule| matches_forbid(node, &rule.key, &rule.mode))
    }

    pub(super) fn can_acquire_leases(
        &self,
        holder: &str,
        patterns: &[&str],
        auto_worktree: bool,
    ) -> bool {
        auto_worktree || self.conflicting_lease(holder, patterns, None).is_none()
    }

    fn conflicting_lease(
        &self,
        holder: &str,
        patterns: &[&str],
        worktree: Option<&str>,
    ) -> Option<&Lease> {
        self.leases.iter().find(|active| {
            active.holder != holder
                && active.worktree.as_deref() == worktree
                && patterns.iter().any(|pattern| globs_overlap(&active.pattern, pattern))
        })
    }

    pub(super) fn acquire_leases(
        &mut self,
        ts_ms: u64,
        holder: &str,
        patterns: &[&str],
        worktree: Option<String>,
    ) -> Result<Vec<Lease>, String> {
        if let Some(active) = self.conflicting_lease(holder, patterns, worktree.as_deref()) {
            return Err(format!("{} is held by {}", active.pattern, active.holder));
        }

        let mut acquired = Vec::new();
        for &pattern in patterns {
            if acquired.iter().any(|lease: &Lease| lease.pattern == pattern) {
                continue;
            }
            if let Some(lease) = self.leases.iter().find(|lease| {
                lease.holder == holder && lease.pattern == pattern && lease.worktree == worktree
            }) {
                acquired.push(lease.clone());
                continue;
            }
            let lease = Lease {
                id: self.id(),
                pattern: pattern.to_owned(),
                holder: holder.to_owned(),
                acquired_ms: ts_ms,
                worktree: worktree.clone(),
            };
            self.leases.push(lease.clone());
            acquired.push(lease);
        }
        Ok(acquired)
    }

    pub(super) fn release_leases(&mut self, holder: &str) -> usize {
        let count = self.leases.len();
        self.leases.retain(|lease| lease.holder != holder);
        count - self.leases.len()
    }

    pub(super) fn post_message(
        &mut self,
        ts_ms: u64,
        from: &str,
        to: &str,
        kind: PeerMessageKind,
        body: &str,
    ) -> u64 {
        let id = self.id();
        self.messages.push(PeerMessage {
            id,
            ts_ms,
            from: from.to_owned(),
            to: to.to_owned(),
            kind,
            body: body.to_owned(),
        });
        id
    }

    pub(super) fn snapshot(&self) -> json::Value {
        let facts = self.facts.iter().map(|fact| {
            json::object([
                ("id", json::of(&fact.id)),
                ("ts_ms", json::of(&fact.ts_ms)),
                ("author", json::text(&fact.author)),
                ("kind", json::text(&fact.kind)),
                ("args", json::of(&fact.args)),
                ("summary", json::text(&fact.summary)),
            ])
        });
        let forbids = self.forbids.iter().map(|rule| {
            json::object([
                ("id", json::of(&rule.id)),
                ("ts_ms", json::of(&rule.ts_ms)),
                ("key", json::text(&rule.key)),
                ("mode", json::text(&rule.mode)),
                ("author", json::text(&rule.author)),
                ("reason", json::text(&rule.reason)),
            ])
        });
        let leases = self.leases.iter().map(|lease| {
            json::object([
                ("id", json::of(&lease.id)),
                ("pattern", json::text(&lease.pattern)),
                ("holder", json::text(&lease.holder)),
                ("acquired_ms", json::of(&lease.acquired_ms)),
                ("worktree", json::of(&lease.worktree)),
            ])
        });
        let messages = self.messages.iter().map(|message| {
            let kind = match message.kind {
                PeerMessageKind::Steer => "steer",
                PeerMessageKind::Interrupt => "interrupt",
                PeerMessageKind::Fact => "fact",
                PeerMessageKind::Done => "done",
            };
            json::object([
                ("id", json::of(&message.id)),
                ("ts_ms", json::of(&message.ts_ms)),
                ("from", json::text(&message.from)),
                ("to", json::text(&message.to)),
                ("kind", json::text(kind)),
                ("body", json::text(&message.body)),
            ])
        });
        json::object([
            ("facts", json::list(facts)),
            ("forbids", json::list(forbids)),
            ("leases", json::list(leases)),
            ("messages", json::list(messages)),
        ])
    }
}

pub(super) fn matches_forbid(node: &NodeSpec, key: &str, mode: &str) -> bool {
    if key.is_empty() {
        return false;
    }
    let text = [
        node.id.as_str(),
        node.cmd.as_deref().unwrap_or_default(),
        node.prompt.as_deref().unwrap_or_default(),
        node.engine.as_str(),
    ];
    let key = key.to_lowercase();
    let mode = mode.to_lowercase();
    text.into_iter().chain(node.write_patterns()).any(|value| value.to_lowercase().contains(&key))
        && (mode.is_empty()
            || mode == "*"
            || text
                .into_iter()
                .chain(node.uses.map(|uses| uses.as_str()))
                .any(|value| value.to_lowercase().contains(&mode)))
}
