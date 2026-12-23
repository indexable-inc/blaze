---
status: record
summary: "Build errors through named functions, so the reporting format can change without its callers."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2026/02/16/diagnostics-factory.html
author: Alex Kladov (matklad)
year: 2026
principles: [7, 9]
stance: partly
-->
# Diagnostics Factory

Code that finds a problem should call a function such as `add_long_line` with what it has at hand.
It should not build an enum variant. The producer stays simple, one place lists every error, and the
same calls can print to a terminal or collect into a buffer for tests.

Blaze also separates finding a problem from showing it: a finding becomes one `Report`, which a
single renderer draws as text or JSON ([structured output](/packages/report/structured-output.md)).

The author keeps the shape of an error private and avoids a large type of all errors. Blaze makes
the record public on purpose, because agents and tools read it and apply its fixes.
