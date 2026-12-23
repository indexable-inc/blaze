---
status: record
summary: "Let a method say which fields it touches, so two calls on disjoint fields do not conflict."
date: 2026-12-23
---
<!--
url: https://smallcultfollowing.com/babysteps/blog/2021/11/05/view-types/
author: Niko Matsakis
year: 2021
principles: [3]
stance: agree
-->
# View types for Rust

The checker looks at one function at a time, so a method on `&self` seems to use every field. The
author proposes a type that names the fields a reference may reach. Callers can then hold other
fields. The open problems are private field names in public signatures and lists that repeat.

Blaze plans this as [`&self.{a, b}`](../../../compiler/design/edition.md#selected-language-rules), with the
same aim of keeping the check local to one signature.

Blaze infers the view of a private method and asks for it in a public one, since narrowing it is a
promise to callers. The author wants named groups for public use; Blaze has no answer to that yet.
