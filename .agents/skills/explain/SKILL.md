---
name: explain
description: "Produce a clear, deeply precise, standalone interactive HTML visual report to explain a complex codebase issue, performance bottleneck, architectural trade-off, or system design. Uses measured evidence, clickable 5-Whys root-cause chains, interactive before/after or scenario comparisons, a signal-vs-false-suspects matrix, and a ranked action playbook, then presents it as a user-facing HTML artifact."
---

# Explain

Turn a complex engineering question, bottleneck diagnosis, or architectural analysis into a self-contained, interactive visual HTML report that is effortless to scan visually yet rigorously precise.

Load `generative_ui` before writing the HTML artifact so theming, CSP, and layout rules stay exact.

## When to Use

- The user asks for a visual report, article, or interactive explanation of codebase issues, slow iteration, system architecture, trade-offs, or root causes.
- Plain prose or a static markdown table would hide causal structure, comparative timelines, or multi-factor trade-offs.

## Method

1. **Ground every claim in evidence first.** Gather real measurements, profiles, diffs, timings, or code facts before drafting. Never fabricate numbers or speculate without labeling estimates as bounded estimates.
2. **Separate real causes from false suspects.** Directly answer the user's intuition (e.g., "is it the language, the runtime, the architecture, or missing tooling?") with a crisp verdict backed by concrete contrasts.
3. **Trace each major issue with a 5-Whys chain.** Move from the observable symptom to the structural root cause and the class-level fix — never stop at a surface symptom or point patch.
4. **Build a standalone interactive HTML artifact** (`<artifact_dir>/<topic>-report.html`) with `ArtifactMetadata { UserFacing: true, RequestFeedback: false }`:
   - Include `<script src="https://www.gstatic.com/antigravity/web/dev/tailwindcss.min.js"></script>` (the sole allowlisted CDN).
   - Use semantic theme variables (`bg-[var(--background)]`, `bg-[var(--card)]`, `border-[var(--border)]`, `text-[var(--foreground)]`, `text-[var(--muted-foreground)]`, `--primary`, `--success`, `--warning`, `--error`, `--chart-1..6`) so both light and dark modes stay crisp. Never hardcode theme colors or override `:root`.
   - Keep body typography >= `12px` (`text-xs` minimum), generous whitespace, scannable hierarchy, and zero clutter.

## Required Sections

Structure the HTML article as five cohesive visual blocks:

1. **Verdict Strip (3 cards):** Direct answer to the user's core question, the #1 bottleneck right now, and the #1 structural lever next.
2. **Interactive Visual Comparison / Simulator:** Tabs or toggles switching between states (e.g., Before / Current / Target, or competing designs) with animated proportional breakdown bars showing where time, memory, or complexity actually goes.
3. **Interactive 5-Whys Explorer:** A selectable list of the 3–6 biggest issues on the left paired with the clicked issue's vertical `W1 → W2 → W3 → W4 → FIX` causal chain on the right, each tagged by severity and status.
4. **Signal vs. False Suspects Matrix (3 columns):** What is *not* the bottleneck (keep), what *is* a genuine structural tax, and what is simply a fixable tooling/process gap.
5. **Measured Evidence Table + Ranked Action Playbook:** Exact observed figures with root causes and statuses, followed by ranked next steps ordered by leverage per unit of effort using unitless effort bars (`[██░░░░░░░░]`).

## Delivery

- Write the standalone `.html` artifact directly with `write_file` (setting `UserFacing: true, RequestFeedback: false`).
- In the chat reply, link directly to the artifact (`[report.html](file:///...)`) with a 2–3 line orientation — do not duplicate the article's contents in chat.
