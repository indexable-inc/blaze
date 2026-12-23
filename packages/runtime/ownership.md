# Counting shares at compile time

## Today

[Fractional ownership](/packages/reach/src/shares/extended.bl)
needs the type of a join to carry `N + M`. A caller that splits and rejoins the
same allocation should recover the original type without a runtime counter.
The [native front end](/compiler/src/rust/extensions.md) lists generic
constant expressions as pending.

## Equality with unknown arguments

Evaluate concrete arguments. For generic integers, compare polynomials over
parameters and named constants. Combine like terms and discard zero coefficients.
Limit this to literals, addition, subtraction and multiplication. Compare other
operations, including division, casts and shifts, by identity.

Normalize comparisons as differences against zero. Flatten, sort and deduplicate
conjunctions and disjunctions for equality. Keep evaluation order for actual calls.

Equality over integers holds only where both expressions evaluate. Check each
original expression for overflow or panic at instantiation, even if normalization
canceled it out. Report ambiguity when only the sum is known and the individual
arguments cannot be inferred.
