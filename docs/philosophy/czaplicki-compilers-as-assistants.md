---
status: record
summary: "An error message should show only what matters and suggest the likely repair."
date: 2026-12-23
---
<!--
url: https://elm-lang.org/news/compilers-as-assistants
author: Evan Czaplicki
year: 2015
principles: [3, 7, 9]
stance: partly
-->
# Compilers as Assistants

A compiler should help its user understand, rather than only refuse. Elm shows just the part of two
types that differs, adds hints for common mistakes, and does not report errors that follow from an
earlier one. The release also removed a second spelling of `if`, since one way to write something
makes good messages easier.

[Structured output](../plan/design/structured-output.md) has the same parts: a headline, the facts,
and a fix. Blaze also wants [one way to say each
thing](../philosophy.md#3-write-for-a-reader-who-can-see-only-this-function).

Elm writes for a person who is learning. Many of Blaze's readers are programs, so a message is a
record first and its text is drawn from that. A friendly tone helps nobody there, but the evidence
and a fix that a tool can apply do.
