---
status: record
summary: "Write one short map of the code, naming what rarely changes and what is deliberately absent."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2021/02/06/ARCHITECTURE.md.html
author: Alex Kladov (matklad)
year: 2021
principles: [7, 9]
stance: partly
-->
# ARCHITECTURE.md

A newcomer needs about twice as long to write a patch, but ten times as long to find where it goes.
A short map fixes that. It should say where things are, which boundaries exist, and which rules show
only as something missing. The author advises against links, which go stale, and against keeping it
in step with the code.

An agent is a newcomer in every session, so Blaze keeps such a map in [AGENTS.md](../../../AGENTS.md)
and a list of the [one home for each concept](../../../compiler/tools/dev/homes.txt).

Blaze disagrees that the map must be allowed to drift. Each fact in [know.md](../../../compiler/know.md)
names text that must exist in a file, and links in current documents are checked in CI, so a stale
claim fails.
