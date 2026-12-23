---
status: record
summary: "Agents do not mind boilerplate, so ask them for written signatures and stronger guarantees."
date: 2026-12-23
---
<!--
url: https://dashbit.co/blog/evolving-ai-era
author: José Valim
year: 2026
principles: [3, 6, 9]
stance: partly
-->
# Evolving programming languages in the AI era

A language that sells itself to agents through short syntax is built around today's limits. What
matters is guarantees, from types, proofs, the runtime and tests together. Inferring signatures
saves people effort that agents do not feel, and it limits what a type system can check. Tools
should let an agent query the program as a database instead of moving a cursor around it.

Blaze agrees on guarantees and on queries: [errors are records](../plan/design/structured-output.md)
and context comes from [an index](../plan/design/ctx.md), not from opening files.

Blaze lets a `pub` function [leave out types](../plan/design/edition.md#omitted-types) and effects,
which this article argues against. The reply is that a repeated fact goes stale and costs reading,
and one command prints it. The article is right that a written signature is also a check on the
body.
