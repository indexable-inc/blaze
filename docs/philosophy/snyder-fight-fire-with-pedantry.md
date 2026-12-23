---
status: record
summary: "Agents tolerate rules people hate, so make the language far stricter, starting from Rust."
date: 2026-12-23
url: https://commaok.xyz/ai/llm-language/
author: Josh Bleecher Snyder
year: 2026
principles: [2, 3, 9]
stance: partly
---
# Fight fire with pedantry

Languages guide people by making bad choices a little annoying. Agents barely notice. A language for
them could demand much more: docs everywhere, checked contracts, and marks for functions that panic
or allocate. The author also says that a model writes best what it has seen, so a new language is
pointless and stricter checks on Go or Rust are the way to try this.

Blaze took that route first. Its [effects](../plan/design/effects.md), contracts and linear values
are attributes on ordinary Rust, and AGENTS.md rules are backed by [counts that should
shrink](../../tools/ratchets/casts.txt).

The edition goes against the second half. It bets that a small distance from Rust costs less than it
gains. Blaze also asks for fewer written marks than the author does, since a written one can be
noise.
