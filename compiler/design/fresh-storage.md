# Writing fresh storage

The zero-fill row mixed two problems. Existing storage may have dead writes.
Fresh storage needs an owner for values that exist so far. Neither requires new syntax.

In the joined tree, `rg 'MaybeUninit|set_len|from_raw_parts' packages` found 678
lines including documentation. A raw slice can view existing data. Counting it as a
fill would distort the result. For a reproducible narrower audit use
`rg '\.set_len\(' packages -g '*.bl'` on the base before conversion.

| Calls | Meaning | Mechanism |
|---:|---|---|
| 11 | file, socket and event completions in core | trusted initialized prefix |
| 7 | literal, sequence and compressed output in own/lz77 | producer cursor |
| 3 | radix scatter and cleanup | separate live ranges per bucket |
| 18 | column slab lengths | metadata |
| 8 | tree node lengths | metadata |
| 2 | heap test | artificial lengths |
| 9 | file resize | file operation |

None of those 58 calls initializes zeros. The remaining search hits have no
measured split. Removing a redundant store cannot establish validity for a
type with no zero value, or skip a destructor with observable effects.

For example, given a user type `Job`, generate job i directly in reserved
room. The existing `OutSlice` guard owns the new prefix until success.
An error from `try_fill_with`, an early exit with the guard live, or unwinding
drops exactly that prefix. Even the generator's captures end before transfer.
On abort no cleanup runs. After transfer the recipient owns the values.
An ordinary slice of initialized values must never cover the spare tail.

For a short read only the source can attest which bytes it wrote. A safe
callback returning a count could lie. Keep the system call behind a sealed
source, check its count against the loan, then publish that prefix. An async
request must keep its allocation alive and stable through completion.

The local optimizer follows a contiguous overwrite of a scalar at the same
address in one block. It can cross calls already proved movable. An unknown
call, possible alias, read of the old bytes or gap loses the proof. A loop or
an opaque writer needs separate proof of coverage and absence of observers
on every path, including failures. No speedup for such cases is assumed.
