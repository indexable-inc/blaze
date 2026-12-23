---
status: record
summary: "Object capabilities can be confined and revoked, and access lists cannot replace them."
date: 2026-12-23
---
<!--
url: https://papers.agoric.com/assets/pdf/papers/capability-myths-demolished.pdf
author: Mark S. Miller, Ka-Ping Yee and Jonathan Shapiro
year: 2003
principles: [8]
stance: agree
-->
# Capability Myths Demolished

The paper answers three common claims against capabilities. They differ from access lists, because
the thing that names a resource also grants it. They can be confined, because a program can pass
power only to something it can already reach. They can be revoked, by handing out a forwarder that
its owner can later cut.

A runtime `Dir` is such a value: it [names a directory and grants
it](/packages/runtime/std.md#capabilities), and nothing can be opened without one.
[Trust](/compiler/src/project/trust.md) plans the same for dependencies.

The paper's revocation costs one extra step on each use. The runtime [puts revocation
off](/packages/runtime/std.md#decided) and offers narrowing instead, such as a read-only directory. So
a power that has been given lasts as long as its value does.
