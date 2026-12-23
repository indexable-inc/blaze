---
status: plan
phase: unstarted
summary: Lower packed field accesses to integer operations once after borrow checking.
date: 2026-11-02
---
# Bit-packed structs

A field uses its type's value width. A boolean takes one bit and a `u3` takes three.
Give the struct the ABI of its backing integer. Diagnose an invalid field or a backing
integer too small to hold the fields at the definition.

Keep ordinary field places through borrow checking and drop elaboration. Reject
references to fields as for packed structs (E0793), copy fields out in derives and
stop closure capture at the struct. Then lower all field accesses once so constant
evaluation and code generation agree and every remaining place has an address.

- Add offsets for nested fields. Shift and mask on read, then sign-extend signed
  fields from their value width. Read enums through their tags.
- Replace only the field's bits on write. For a call or yield into a field, receive
  into a temporary and store it in the successor block.
- Zero unused bits in literals and ignore them in constant patterns. Interpret
  field offsets in bits when displaying or checking the validity of constants.

An open choice is whether reflection lets a library supply the layout. Converting
raw bits back to a struct must check enum tags or require a proof of validity.
