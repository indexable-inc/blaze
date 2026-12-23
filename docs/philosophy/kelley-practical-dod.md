---
status: record
summary: "Memory is slow, so shrink the struct you have most of, using five repeatable tricks."
date: 2026-12-23
---
<!--
url: https://podcast.josherich.me/podcast/andrew-kelley-practical-data-oriented-design-dod
author: Andrew Kelley
year: 2021
principles: [5]
stance: partly
-->
# A Practical Guide to Applying Data-Oriented Design

This is a transcript of a talk. A processor waits far longer for memory than for arithmetic, so the
aim is fewer cache misses. Find the struct with the most copies and make it smaller: indexes for
pointers, a separate array for each value of a flag, one array for each field, rare data in a table,
and an encoding chosen from what the data really looks like.

Blaze's records are [columns read in place](../plan/design/columns.md), and its tables use [dense
32-bit ids](../../crates/blaze-ids/src/lib.rs).

The talk warns that plain integers lose the type check that pointers had. Blaze does not accept that
loss, so each index names the kind of thing it points at. It also has a [vector of
columns](../../crates/blaze-own/src/soa.rs) whose rows read like a struct, so the layout can change
without rewriting each use.
