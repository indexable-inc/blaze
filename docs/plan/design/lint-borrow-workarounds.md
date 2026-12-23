---
status: plan
summary: "Suggest a simpler borrow only after checking the edit and preserving observable behavior."
date: 2026-11-02
phase: unstarted
---
# Borrow-checker workarounds

A loan returned on one branch can be dead on another. Code that has to convince
a less precise checker may look up a key twice or copy a value just to end the loan.

Try the direct form on the same body. Offer the edit only when its types and loans
check and it preserves effects, panic paths and drop order. Check the edited crate
before writing. Keep fixes that need a stronger checker opt-in so published crates
can still build with stable Rust.

Start with a presence test followed by a second lookup. Bind the result once.
Prove that the key and collection are unchanged, no intervening effect moves and
the omitted probe has no observable effect. A guard with a destructor can change
when a lock is released.

The same check could remove a copy with no observable work, replace an index loop
with a cursor when the index is in range, or borrow a field in place of taking it
and putting it back. The last rewrite needs a proof that nothing can panic while
the field is absent.
