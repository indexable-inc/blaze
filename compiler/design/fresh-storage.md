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

None of those 58 calls initializes zeros. Count occurrences rather than lines
with `rg -o --no-filename 'MaybeUninit|set_len|from_raw_parts' packages -g '*.bl' | sort | uniq -c`.
The 686 matches on 676 source lines break down as follows.

* 99 `set_len` matches include the 58 calls above. The other 41 include
  definitions, comments, file operations and longer names like `offset_len`.
* 329 `from_raw_parts` matches include 195 slice references, 105 raw slice
  pointers, 5 other metadata pointers, 6 ownership transfers and 18 noncalls.
  A view may participate in a fill but constructs no new elements itself.
* 258 `MaybeUninit` matches include 39 in comments, 144 other references,
  13 direct `new`, 7 `zeroed` and 55 `uninit` constructors. One zeroed
  constructor promises zeros and six prepare system or codec records.
  No complete overwrite was proved for those six.

Of the 55 explicit uninitialized constructors, 7 compute layout offsets,
10 are test fixtures, 6 back event, read or I/O vector arrays, 3 are foreign
records, 2 are opaque fields, 5 are scratch, 4 are inline lists, 2 hold format
blocks, 1 holds a row, 1 a reclaim box and 14 hold deferred state. These are
source counts, not estimates of bytes saved. Search for initialized arrays
and copies separately to find actual redundant fills.

Removing a redundant store cannot establish validity for a
type with no zero value, or skip a destructor with observable effects.

For example, given a user type `Job`, generate job i directly in reserved
room. The existing `OutSlice` guard owns the new prefix until success.
An error from `try_fill_with`, an early exit with the guard live, or unwinding
drops exactly that prefix. Even the generator's captures end before transfer.
On abort no cleanup runs. After transfer the recipient owns the values.
An ordinary slice of initialized values must never cover the spare tail.

Use `Vec::try_build_in(n, |i| Job::new(i), alloc)` for a fresh vector and
`jobs.try_extend_with(n, |i| Job::new(i))` to append. Both reserve before
generation. The index starts at zero for each batch. On failure the existing
values and length survive even if the allocation moved.

For a short read only the source can attest which bytes it wrote. A safe
callback returning a count could lie. Keep the system call behind a sealed
source, check its count against the loan, then publish that prefix. An async
request must keep its allocation alive and stable through completion.

The local optimizer follows a contiguous overwrite of a scalar at the same
address in one block. It can cross calls already proved movable. An unknown
call, possible alias, read of the old bytes or gap loses the proof. A loop or
an opaque writer needs separate proof of coverage and absence of observers
on every path, including failures. No speedup for such cases is assumed.
