---
status: record
summary: "With enough users, everything a program observably does becomes something somebody relies on."
date: 2026-12-23
---
<!--
url: https://www.hyrumslaw.com/
author: Hyrum Wright
year: 2026
principles: [1, 2]
stance: partly
-->
# Hyrum's Law

The promises of an interface stop mattering once it has many users. They come to rely on its speed,
its order of results and its bugs, usually without knowing it. The implementation has then become
the interface, and any change breaks somebody. Tests can reveal this but cannot prevent it.

Blaze takes this literally for old code: on a Rust edition, any difference from rustc is [a bug in
Blaze](../philosophy.md#2-rust-always-works-and-blaze-is-its-own-language), whether or not anyone
promised it.

For its own code Blaze hopes to escape, because it can [change every caller in one
commit](../philosophy.md#1-choose-the-design-you-would-want-in-twenty-years). The law comes from
work on one company's shared libraries, where even the simplest change broke distant systems.
Finding callers is not enough; their hidden reliance must be tested too.
