---
status: record
summary: "Stop new cases first with a check and a list of old ones, then shorten the list."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2024/01/03/of-rats-and-ratchets.html
author: Alex Kladov (matklad)
year: 2024
principles: [7, 9]
stance: agree
-->
# Of Rats and Ratchets

Fixing a problem once does not keep it fixed. First add a test that finds every case and compares it
with a stored list of known offenders. New cases then fail at once, and the old list can shrink one
entry at a time. What cannot be automated should be written down as it is, not as it should be.

Blaze keeps a [list of older plans without a phase](https://github.com/indexable-inc/blaze/blob/5ccb41d43586426e09495e40d6749dcb6789e493/compiler/tools/dev/plan-frontmatter.txt).
New plans must name a phase, so the list can only shrink.

Blaze ranks written advice lower than the author does. A rule in a document is the [last
choice](philosophy.md#9-design-for-many-agents-at-once), because every new session has to read it
again.
