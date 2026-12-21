---
name: authoring-prompts
description: Load when writing instructions, briefing a worker or preventing a repeated agent mistake.
---

# Decide where the fix belongs

Find the decision where the agent lacked information. Check sibling cases for the same gap.
If a type can exclude the mistake, change the type. If a tool knows the missing fact,
return it with the result that needs it.
Put checkable repository facts in the [knowledge file](../must_read_blaze/SKILL.md).

Keep task-specific instructions in one skill. Name the task in its description.
Reserve always-loaded guidance for actions that apply across tasks.
Replace duplicate rules with links. Check incoming links before renaming a heading.
Verify commands against their parsers and file names against the checkout.

## Brief a worker

Specify the files the worker may change and what to leave alone.
Agree on shared signatures and invariants before splitting callers from implementations.
Name the check that demonstrates success and who runs it.
Ask for changed paths, evidence and unresolved questions.
