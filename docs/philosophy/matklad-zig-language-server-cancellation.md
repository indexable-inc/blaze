---
status: record
summary: "Start a language server from its data model; accept edits at once and answer from two snapshots."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2023/05/06/zig-language-server-and-cancellation.html
author: Alex Kladov (matklad)
year: 2023
principles: [5, 7]
stance: partly
-->
# Zig Language Server And Cancellation

An edit must not wait for analysis that is already running. The server can copy its state, cancel
the old work, or keep a finished snapshot beside a pending syntax tree and combine them. The author
likes the last for Zig, and accepts that answers are sometimes stale or missing.

Blaze has the same shape in [memory](../../packages/mem/src/lib.rs): the next revision is built while
readers keep the current one, and the old one is freed when nobody holds it.

Blaze does not accept a quietly stale answer. An agent acts on what it is told and does not look
again a second later, so an answer that is not current has to say so ([principle
7](../philosophy.md#7-fail-loudly-and-tell-the-truth)).
