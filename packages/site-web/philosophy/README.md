---
status: current
summary: "The articles behind packages/site-web/philosophy/philosophy.md: what each one argues, what Blaze takes from it, where Blaze differs, and how to query them by principle and by stance."
---
# The articles behind the philosophy

Each file here is one article: what it argues, what Blaze takes from it and where that shows, and
where Blaze differs. The numbers are the sections of [philosophy.md](philosophy.md). The
[goal](philosophy.md#the-goal) stands above them and has no number: the fewest bits of intent in, the
best machine code out.

## Ask

```sh
rg -l '^principles:.*\b5\b' packages/site-web/philosophy    # every article that bears on section 5
rg -l '^stance: disagree' packages/site-web/philosophy      # agree, partly or disagree
rg -N '^summary:' packages/site-web/philosophy              # one line for each article
```

## Add one

1. Open the article and read it. Do not write from memory.
2. Copy the front matter of a file here into `<author>-<short-slug>.md`. For a page with no date,
   `year` is the year it was read.
3. Write at most 12 lines: what it argues in your own words, what Blaze takes with a link to a place
   that exists, and where Blaze differs and why. Quote no more than a dozen words.

An article earns its place by changing a decision or by arguing against one. Remove one that does not.
