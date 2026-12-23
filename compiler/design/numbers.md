# Numbers have a range. An index belongs to its list.

## Evidence from 200 uses

Twenty per file under `packages/P/src/F.bl`. Each line number selects one integer type, suffix, conversion or
subscript, ×k selects k. W and D are the inclusive maxima of usize and u32. N is the relevant length.
Costs describe source obligations before optimization. A range after validation need not hold at entry.

| P/F and lines | Meaning and range | Evidence and cost today |
|---|---|---|
| parser/cook 37,42,123,124,172,173 | diagnostic cuts 0…token length | character and escape spans, fallible narrowing to D |
| 56,57,62,64,192×2 | token and prefix cuts 0…N | lexer metadata, conversion and get, validate raw prefix |
| 93,100,108 | hash count 0…255 | lexer byte, widen |
| 162,163 | delimiters together ≤ N | checked subtraction and get |
| 224,226,227 | CR cuts 0…N | search, slice checks and report beyond D |
| foldhash/lib 76–79,111,112 | half words 0…D | truncate or shift then cast |
| 125,163,167,168,172 | seed slots 1…4 | literals in six, static |
| 128,129,131×2,132×2 | first and last 8 or 4 bytes | length guards, checked slices, word conversion and unwrap |
| 134–136 | first, middle, last < N | N positive, subscripts |
| syntax-tree/cursor 55 | live references 0…D | clone and drop, overflow abort |
| 58,61,67,131 | lazy node < file node count | part creation, map lookup |
| 87,165,175,187×2,196×2,207,223,384,390 | slot < local node count | traversal or caller, owner lost at part switch |
| 347×2,315,446 | part or FILE and slot, sibling ordinal < sibling count, span length ≤ D | cursor pairing unchecked, lookup loses proof, widen length |
| base64/lib 72,86,91,182 | table slots <256,64,256 and sextet <64 | byte, mask or lookup, widen and split/get |
| 90,240,246,249 | error offset < N | decoder cursor, plain word |
| 157,225,306,317,404 | output count ≤ capacity or capacity ≤ W | buffer checks |
| 223,320,243,285×2,297×2 | byte counts 0…W | caller sizes, checked encode product and sum, W sentinel on overflow, decode ≤ input by division |
| union-find/lib 57,67×2,69,71,164×2,207×2 | graph vertex < node count | insertion, undo log or checked key, widen and get |
| 106,122,139 | count ≤ MOST | guard and narrow |
| 78,95,80,94,131 | owner 1…W or zero, depth 0…D | checked atomic increment and checked nesting, invalid snapshot on overflow |
| 79,364,414 | snapshot cut 0…log length | saved at open, recheck on close |
| trace/ring 67,69,72,74,100,107×2 | 8 words, 7 payload, 12 ops, 4096 lanes, frontier 2, slot 4 or 8, payload slot−1 | constants and shape assertions |
| 133,136,143,144,218,225,230 | address 0…W, valid below 8 × lines | caller contract, two gets despite remainder <8 |
| 196,199,212,252,257,262 | count ≤ lane and signed byte caps, bytes = 64 × count, address ≤ W | reject to empty, saturating base plus 0/1/2 |
| mem/arena 66,68×3,72 | block 65536, B = CHUNK / block, small 8192 | constants, narrowing stop |
| 77×2,83×2,85×2,93 | chunk ID or NONE, cursor 0…B, link < chunk count | packed invariant, byte conversions, delegated lookup |
| 149,154,231,162,420 | allocated bytes 0…W, request 1…B blocks | atomic accounting, size cap, try_from and debug assertion |
| 339,357,455 | byte offset 0…W, used 0…65536, elements 0…W | caller and null abort, checked end, layout check |
| sort/search 18,31,59b,36 | gap 0…N, base < N | halving and empty guard, get or unsafe read |
| 44,52,20,107 | flags 0/1 and bit images 0…D | boolean conversions and size dispatch, keep representation |
| 59a,70,83,88,97,124,125,135,145,184 | hit < N | comparison or enumeration, Result/Option loses proof |
| 142,160 | lanes >0, vector 0…3 | instantiation and permutation, chunk sizing and get |
| text/edit 22×2,35×2,51,52,91,92 | limit 0…W, distance ≤ limit | caller and cutoff, None beyond |
| 79 | sigma start ≤ bytes−2 | char_indices and equality, two slices also need UTF-8 boundaries |
| 140×3,143×4 | mismatch 0/1 and six input slots < respective lengths | conversion and subscripts despite band and predecessor guards |
| 141×3,146 | row slots < 3 × width | rotation and j < width, subscripts |
| gpu/layout 211,217,235×2 | tensor extents 0…D, coordinates below extents | tile layout, offset then get |
| 325,326,335×2,340×2,346×2 | shape, stride, coordinate 0…D, product ≤ W | construction or try_from, checked multiply |
| 318,399,420,428 | rank 0…8 | fixed buffer, get_mut and conversions |
| 438,446,456,457 | index 0…W, 64 offsets ≤ D, count 0…64 | split and nonempty tail, caller guarantee, invalid transaction beyond 64 |

## Form proposed for blaze-2027

Use [refinements](/compiler/design/refined-values.md) for all three of a table slot, an allocation size and a
protocol field. Write `0..64` or `1..=100` as a type. A count `0..` reaches the target's largest addressable
count. Infer singletons, intervals from comparisons, masks and remainders, and unions at joins. Compute mathematical
bounds before choosing storage. Widen freely. At a constrained assignment or return prove inclusion or report the
operation, known interval, source and missing inequality. Never silently wrap or assume arbitrary precision.
Keep `u32` where layout is observable (wire, ABI, atomics, bit operations). `wrapping_add` on that representation
asks for reduction modulo 2³². Decode an outside word once, branch on membership and return a typed error on failure.

`i: 0..xs.len()` records the inequality against the resolved place and its current measure. A gap admits equality.
Enumeration introduces that fact. A checked push proves old length ≤ new length, even across reallocation.
A shrink, replacement or unknown write through any alias kills the old proof. Recheck the number to use it again.
A slot certifies addressability only. Sorting can change the element. An outstanding reference still obeys borrowing.
`requires(xs.len() == ys.len())` transfers a slot to ys by substitution. A push to xs loses equality but preserves
the direction ys → xs. Use the same checked measure and effect contracts on a user's buffer. Never infer purity
from a method name. At joins keep common implications. Charge the existing proof fuel and report exhaustion.

[Ada](https://www.adaic.com/resources/add_content/standards/22rm/rm-final.pdf#page=78) constrains scalar subtypes.
[Zig](https://ziglang.org/documentation/) offers arbitrary bit widths, so u6 covers sextets but cannot express 0…59 exactly.
[Dafny](https://dafny.org/dafny/DafnyRef/out/DafnyRef.pdf#page=82) proves subset predicates and
[Liquid Haskell](https://ucsd-progsys.github.io/liquidhaskell-tutorial/Tutorial_04_Polymorphism.html) relates indices to measures.
Bound the search here. [Dex](https://github.com/google-research/dex-lang) types array index sets and
[Rust brands](https://docs.rs/indexing/latest/indexing/struct.Index.html) tie an index to a scope.
A length relation also handles two independently created buffers after a single equality test.

## Five proposed bodies

Keep the original interfaces where the caller can supply invalid input. The proposed fixed-length slice rule gives
a slice with proven extent K the expected array value type when elements can be copied. No reinterpretation.

```
fn symbol(self, v: u8) -> u8 { self.symbols[v & 0x3f] }

fn word(self, at: 0..) -> Option<&AtomicU64> {
    Some(&self.lines.as_slice().get(at / LINE)?.0[at % LINE])
}

const fn const_get<T>(slice: &[T], index: 0..) -> Option<&T> {
    if index < slice.len() { Some(&slice[index]) } else { None }
}

fn root(self, mut at: u32) -> Option<u32> {
    for _ in 0..self.nodes.len() {
        let parent = self.nodes.get(at)?.parent
        if parent == at { return Some(at) }
        at = parent
    }
    None
}

fn hash_bytes_short(bytes: &[u8], accumulator: u64, seeds: &[u64; 6]) -> u64 {
    let n = bytes.len()
    let mut a = accumulator
    let mut b = seeds[1]
    if n >= 8 {
        a ^= u64::from_ne_bytes(bytes[0..8])
        b ^= u64::from_ne_bytes(bytes[n - 8..])
    } else if n >= 4 {
        a ^= u32::from_ne_bytes(bytes[0..4])
        b ^= u32::from_ne_bytes(bytes[n - 4..])
    } else if n > 0 {
        a ^= bytes[0]
        b ^= (bytes[n - 1] as u64) << 8 | bytes[n / 2]
    }
    folded_multiply(a, b)
}
```

| Source | Tokens | Checks removed | Panic sites removed |
|---|---:|---:|---:|
| base64 symbol | 37 → 21 | 1 | 0 |
| trace word | 42 → 44 | 1 | 0 |
| gpu const_get | 71 → 49 | 1 | 0 |
| union-find root | 69 → 60 | 0 | 0 |
| foldhash hash_bytes_short | 221 → 155 | 11 | 11 |

Count signatures and bodies without attributes or comments, one token per word, operator or delimiter.
Count lookup, slice, subscript and length-conversion tests once per site. Exclude literal seed slots, arithmetic
and payload branches. A split and tail test become one guard. Four unwraps and seven subscripts in the hash
could panic by API but none can fail here. These are projected source savings, not emitted branch counts.

## One upgrade over resolved trees

* Implemented `countRangeFix` on a file type pattern with a single-token primitive usize base and integer-led
  range. Delete the base and `is` separately, preserving comments. Refuse expansions. Only 2027 diagnoses it.
  Lower to the same pattern and calling mode. The printer retains the range. Explicit layout refinements remain.
* Next, replace a count type path by `0..` only after full-domain representation equivalence. Substitute
  `0..xs.len()` only with a dominating proof for that place. Give equal-length parameters a shared requirement
  only when proved at all callers. Keep an external guard, or synthesize it from a split and empty-tail match.
* Rewrite a proved lookup and its success projection to a subscript only with matching resolved contracts,
  effects and borrowing. Drop lossless conversions under the same test. Preserve modular calls and storage.
  Refuse unknown owners, changed evaluation order and unresolved calls. Recheck the entire edit together.
* Release SSA now uses existing upper bounds for unsigned comparisons and constant-divisor remainders.
  Next carry checked measure relations to SSA with mutation epochs. Test grow, shrink, aliasing and zero length.
* A lexical screen of 4,088 copied .bl and .rs files found zero literal `usize is` range candidates.
  The solve/structural mention is a comment. No resolved package conversion or refusal list was run.
