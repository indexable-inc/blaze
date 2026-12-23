# Syntax without habits

## Decided

What a language made today, for a reader without habits, would not have. Programs move by a rewriter over the syntax tree with
resolved names. No model rewrites files by hand. All rules run in one move.

| Goes | Comes | Why |
|---|---|---|
| `;` at the end of a line (572,000) | the line ends the statement | The formatter prints one statement on a line, so the mark says nothing. A line goes on inside brackets, or when the next one begins with `.` or an operator that needs a left side. `-`, `*`, `&`, `(` and `[` never go on. `;` stays between two statements on one line. |
| a last `;` that turns a value into nothing | an unused value is an error, `_ = f()` drops it | One small mark changed what a function returns. |
| `Ok(x)`, `Ok(())`, `return Err(e)` (50,000) | `x`, nothing, `fail e` in a function `-> T ! E` | The type already says that it may fail. `Result` stays as a value for those who store one. |
| `Shape::Circle(..)` where a `Shape` is expected | `.Circle(..)` | The place gives the type. |
| `if let P = v`, `while let`, `matches!(v, P)`, `let P = v else` | `v is P`, and `v is P else { .. }` as a statement | One way to ask, and it reads from the value on. |
| `f::<T>(x)` | `f<T>(x)` | A chain of comparisons is an error here, so nothing else can be meant. |
| `#[test] fn name()` | `test name { }` | It is no function that anyone calls. |
| `#[inline]`, derived comparison, hash and printing, `pub`, `use`, `mod` | nothing | Measured, structural, open, or found by name. |
| `name!(..)` (95,000) | a call | Named arguments and compile time functions do what macros were for. |
| a comma before a closing bracket on the same line | nothing | One separator between elements. |

Kept, against the review: `let`. `x := 1` saves a word, but a pattern still needs `let`, and one thing would have two forms.
Kept, with the review: `match v { }`, `::` beside `.`, `fn(T) -> U`.

## Below the syntax

These are larger than any mark. Each is a habit of machines or of text files.

- **Numbers have a range, not a width.** `u32` says how to store it. `0..=65535` says what it is, the compiler picks the storage,
  and overflow is asked where it can happen. Widths stay for formats and hardware.
- **An index belongs to its list.** A position taken from `xs` is good for `xs` and needs no check and no panic. `usize` goes.
- **How a list lies in memory is no part of its type.** Rows, columns or packed is chosen from how it is used, and can be asked for.
- **Order means something only where effects meet.** Two lines that touch nothing in common have no order, so they can run at once.
- **A definition is its content, a name is a label.** Renaming and moving changes no program and rebuilds nothing.
- **A claim stands by the code and has a state**: proven, tested, open or broken, with the input that breaks it.
- **One instance of a trait for a type.** Another order is a function that gives the key (`.sort(-.time)`), and another meaning is a
  type around the value. The rule about whose package may write the instance is there for strangers, and all packages are in one
  repository.

## The review

The counts and rules behind it, by an agent that did not see the decisions above.

|Rank and meaning|Package screen × tokens saved → gross|Read today · edit · overlap|Blaze proposal and parser decisions removed|
|---|---:|---|---|
|1 Qualify a case|249,046 × 1 → 249,046|Path local, expected type for omission · rename every arm · inferred path|Infer the owner, distinguish rows by syntax (+2)|
|2 Introduce a local|174,635 + 40,309 × 1 each → 214,944|Leading keyword · local · same binding with a type|Use one binding operator (+0)|
|3 End a binding|206,317 × 1 → 206,317|Read to separator · local · next statement may already force the cut|Keep only necessary separators (+1)|
|4 Relate borrowed storage|40,942 × 3 → 122,826|Local brackets, signature for relation · touches binder and uses · elision|Elide uniquely implied regions (+0)|
|5 Pass by loan|49,023 + 35,423 + 21,672 + 12,529 × 1 each → 118,647|Peek for mutability · signature and callers · parameter modes|Use the modes at call boundaries (+0)|
|6 Expose a name|65,928 × 1 + 10,497 × 4 → 107,916|Peek inside parentheses · subtree · open by default|Drop redundant visibility (+1)|
|7 Request inlining|16,696 × 4 or 7 → 73,957|Read payload · local · optimizer policy|Remove hints after measurement (+0)|
|8 Declare a test|11,355 × 6 → 68,130|Read attribute and function · rewrite header · runner registration|Make a test an item (+0)|
|9 Derive field operations|9,187 × variable → 54,670|Read list and fields · repeat on new types · structural implementation|Infer only structural operations (+0)|
|10 End a list|50,889 × 1 → 50,889|Peek at closer · appending changes previous line · optional comma|One separator between elements (+1)|
|11 Attach metadata|20,964 × 2 → 41,928|Peek for inner marker · local · bracketed wrapper|Use a prefix on remaining outer metadata (+1)|
|12 Exit a function|28,621 × 1 → 28,621|Need enclosing tail · move across block boundary · implicit statement end|Drop a redundant separator (+0)|
|13 Supply type arguments|18,515 × 1 → 18,515|Path mode and compound punctuation · edit both ends · type-path arguments|Dedicated brackets (+3)|
|14 Test and bind|16,813 × 1 → 16,813|Pattern before value · swap halves to narrow · `is`|One condition form (+1)|
|15 Name fields|77,154 candidates × 0 → 0 before shorthand cost|May scan a group · change both ends · named call|Round declarations, values and patterns (+3)|

Proposal for Blaze only. The first edit I would ship is **15**. It makes the grammar cheaper to change before the large migrations. The first saving I would verify is **1**. A qualified name often repeats the type of a single scrutinee across dozens of arms.

## How to read the numbers

At `c1a83db840`, take the 3,162 files from `git ls-files 'packages/*.bl'` excluding basenames `package.bl` and `project.bl`. Include tests, generated source and macro bodies once, before expansion. This measures migration work across Blaze versions. Exclude Rust and manifest data.
Count nonoverlapping token windows per row per file, skipping whitespace, line and nested block comments and replacing literals by atoms. Use ASCII word runs, one token per name, lifetime, literal, delimiter or longest operator including `::`, `>>` and proposed `:=`. A negative number adds a minus. These are lexical estimates, not model-token measurements or checked trees. Unicode, suffixes, macro inputs and split angle tokens can skew them.
Rank by gross tokens plus one point per named parser decision eliminated in Blaze. This deliberately breaks token ties in favor of simpler parsing without assigning an invented retry rate. Keep today's rule on an exact tie. Scores screen independent changes. Never add the rows. Some signatures need extra marks, and a match in text need not qualify for migration.
For a release, count successful typed rewrites, re-tokenize the complete diff with the consuming model, and charge diagnostics, repairs and expanded qualifications too. Reject a win that changes behavior, safety, resource bounds or emitted work. No upgrade or performance results are claimed here.

To repeat a screen, join tokens with one space, pad both ends, and count matches without consuming the final space. For example, these JavaScript patterns reproduce the windows for 1, 3 and 15 after replacing literal atoms with `0`. Case is only a sampling proxy. No proposed rule depends on case.
```js
const owner = / [A-Z]\w* :: [A-Z]\w*(?= )/g
const binding = / let (?:(?![;{}])\S+ )+;(?= )/g
const fields = / [A-Z]\w* \{ \w+ (?=[:,}])/g
```

## Fifteen migration rules

Examples are fragments from [actors](/packages/actors/src/lib.bl) (A), [algebra](/packages/algebra/src/lib.bl) (L) and [diff](/packages/algebra/src/diff.bl) (D). Each starts from the original independently.
Follow [one Blaze](one-blaze.md). Resolve first, rewrite syntax nodes, preserve comments, recheck bindings, inferred signatures, evaluation order, drops and effects. Stop on disagreement. Retire a conflicting spelling a release before reusing it. Rust and opaque token trees keep their grammar.

1. A `ActorError::ScopeCancelled =>` → `.ScopeCancelled =>`. Screen capital-initial word pairs around `::` (20,339 direct arrow candidates). Only shorten when the already known scrutinee or destination picks exactly that definition. Associated items, aliases and unconstrained constructors inflate the count.
   Reserve leading dot for inferred paths even for lowercase cases. Rewrite implicit row projections to `_.field` in their original closure scope. This removes Unicode case classification and the peek past the name in `expr.rowField`. It costs one per implicit row root. Refuse unresolved receivers and keep qualification where removing context would lose identity.
2. D `let val = self.val / rhs.val;` → `val := self.val / rhs.val;`. A `let mut actor_scope =` → `mut actor_scope :=`. Count `let word =` and `let mut word =`. Only statement bindings introduce names this way. Assignment stays `=`. One token of lookahead now distinguishes binding from use. Require a separator before a following binding if the old initializer could absorb its first token.
   For destructuring or annotations, retain a leading pattern introducer where expression parsing would require backtracking. Keep uninitialized declarations and refutable bindings explicit. A binding changed into a tuple thus costs an extra leading edit. Keep shadowing and initialization order unchanged.
3. D `let n = g.root_len(root)?;` → `let n = g.root_len(root)?` before `let storage`. Screen from `let` to the next semicolon without intervening braces. Drop it only where the next token cannot continue the initializer and starts a statement or closes the block. Remove the unconditional terminator check in `stmts.statement`.
   Whitespace stays inert. Before `(`, `[`, a possible operator or `else`, preserve the separator. A later edit to the next statement can require inserting it again. Reparse adjacent statements together. Keep expression discards explicit.
4. A `send<'a>(self, conn: ConnHandle, bytes: &'a [u8]) -> TcpSendReq<'a>` → `send(self, conn: ConnHandle, bytes: &[u8]) -> TcpSendReq`. Count isolated angle lists containing one lifetime, including 14,027 `<'_>`. Extra reference ticks saved are unscored.
   Remove a binder and its uses together only when the same quantified signature is reconstructed, including receiver rules. Keep competing sources, stored relationships, higher-ranked bounds and static promises explicit. Adding a second source can restore several marks. Print the relation in the inferred signature.
5. A `body(&mut actor_scope)` → `body(mut actor_scope)`, `fn clone(&self)` → `fn clone(self)` under look-by-default. Screen a single word loan after an opening parenthesis or comma before comma or close, counting receivers separately. Map shared to look and unique to change only at a known mode boundary.
   Rewrite owned inputs to `move` where necessary, including old consuming receivers. Recheck reborrows and trait dispatch. Stored references, pointer slots, raw access and returned loans still need `&` or `&mut`. A mode scopes over the whole operand, so a borrowed subexpression cannot be blindly stripped.
6. A `pub program_id: u64` → `program_id: u64`. Screen bare public marks and single-scope restrictions. Delete redundant exports under the open default. Preserve narrower access with an explicit scope clause such as `visible(crate)`, charging its full cost back. Keep construction restrictions on sealed types.
   Compare the exported set including previously private siblings. Never silently publish one. A scope word always takes a group, eliminating the tuple-field peek in `attrs.vis`. Restricted names may save nothing.
7. A `#[inline] pub const fn new` → `pub const fn new`. Sum plain and single-word hints. Delete only once cross-package code availability, call sites, hot paths and size budgets compare acceptably. A lost specialization or a required no-inline boundary blocks removal. No parser credit for removing library metadata.
8. A `#[test] fn layout_and_capability_invariants()` → `test layout_and_capability_invariants`. Eight tokens become two. Convert only runner-only zero-argument unit functions. Preserve test identity, conditional compilation, expected failures and grants. A callable helper or a non-unit harness needs an explicit adapter. This adds an item production.
9. A `#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]` → `#[derive(Clone, Copy)]`. In flat derive lists remove the comparison, ordering, debug and hash entries, recount separators and delete empty attributes. Keep copy and clone explicit because they affect moves and cost.
   Require a generic field implementation with identical bounds, order and output. Compare the whole trait set. New blanket implementations can overlap custom ones or expose data. Without a way to preserve exclusions, leave the opt-in. No compiler recognition of trait names.
10. A `pub instance_id: u64,` → `pub instance_id: u64` before the closing brace. Count commas immediately before closing braces or square brackets. Delete only optional final separators in lists. Eliminate the trailing-empty-element branch there. Macro matchers and singleton tuples can give the comma meaning. Appending now touches the previous line.
11. A `#[blaze::handle]` → `@blaze::handle`. Screen outer word-headed attributes except inline, derive, test and must_use. Move the resolved path and a balanced argument group intact. Normalize assignment payloads to a group only with a known schema. Inner policy stays explicitly scoped.
   Prefix position separates this from infix pattern capture. A following parenthesized item can look like arguments. Require adjacency for the payload and insert a space before the target. Removes the outer square wrapper check but adds that spacing rule. Preserve unsafe wrappers and order.
12. A `return Err(TimerError::ZeroPeriod);` → `return Err(TimerError::ZeroPeriod)`. Count returns with no intervening brace or semicolon before `; }`. Remove just the semicolon at a block end if the enclosing type and drops agree. This is a formatting restriction on two accepted shapes.
    That example is inside an `if`. Dropping `return` would continue into timer setup or fail to type-check. Even at a function tail, changing coercion or temporary scope is a reason to stop.
13. A `size_of::<ActorId>()` → `size_of⟦ActorId⟧()`. Count `::<`. Replace generic parameter and argument delimiters throughout, including associated bindings and qualified projections. Treat each mathematical bracket as one delimiter. Remove the expression prefix, splitting of compound openers and splitting of compound closers in `paths`. Leave `a[i]` for indexing.
    Plain square brackets make `f[T](x)` a call through an index unless resolution decides the grammar. Dedicated delimiters cost input support and potentially multiple model tokens. Reverse the angle decision only if full-corpus tokenization wins. Even one extra token per ordinary generic pair could swamp this saving.
14. D `if let Some(slot) = cache.get_mut(idx)` → `if cache.get_mut(idx) is Some(slot)`. Move each pattern after its input, including 1,829 `while let` sites. Group lower-precedence inputs and alternatives. Remove the condition-only binding atom. A longer chain can now grow after the value.
    Keep short-circuit order, temporary scope and successful-edge bindings. A bare name can resolve to a constant. Never turn an irrefutable binding into a comparison. Do not reorder a chain across a mutation.
15. D `struct Dual { pub val: f64, pub deriv: f64, }` → `struct Dual(pub val: f64, pub deriv: f64,)`. A `Self { program_id, instance_id }` → `Self(program_id:, instance_id:)`. A pattern `ActorError::UnknownProgram { program_id }` → `ActorError::UnknownProgram(program_id:)`.
    Screen capital-initial words before a brace and a first word followed by colon, comma or close. Includes unrelated blocks, misses qualified first fields. Delimiters tie. Charge one colon per shorthand, offset by 728 repeated-name candidates like `alloc: alloc` → `alloc:`.
    Reprint resolved fields in source order per [records](records.md), including variants, anonymous values, updates and rest patterns. Preserve nominal layout, defaults and evaluation order. Keep unit constructors distinct from empty calls. Stop at positional/name collisions or changed constructor resolution.
    This removes the brace-record probe, condition restriction on constructors and balanced scan in `patterns.bodyBrace`. It also makes adding a named field a local edit to a positional declaration. Enum arm lists and executable bodies retain braces.

## Decisions outside the cut

|Question and screen|Cost and decision|
|---|---|
|Prefix or postfix match, 21,766 `match`, 85,213 arrows|Keep `match op {` (D). `op.match {` adds a dot per site. Bare postfix `op match {` ties on tokens and appends locally, but hides the branch until the end of the input. Compound inputs can require grouping. Round constructors already remove the brace conflict. Keep the [one-page decision](the-language.md) over [edition](edition.md) for this reason.|
|Paths, 542,566 `::`, 796,169 dots, 549,679 dot-name-calls|Keep one token for static lookup and one for receiver access. A dot everywhere saves zero. Shadowing a module with a local could change lookup and call adjustment without a syntactic signal. Keep explicit projections (241 simple qualified heads) where the trait matters.|
|Statements, 587,557 semicolons including item and array uses|Keep value versus discard visible. Removing the last semicolon from a call can change the function result. Newline termination makes reflow semantic. Keep separating two expressions where a call, index or unary operator could follow a block. Rows 3 and 12 cover forced boundaries.|
|Function types, 968 `fn (` windows, 368 after colon|Keep `fn(T) -> U` (four framing tokens). Dropping `fn` makes a tuple or group wait for the arrow. Reverse the whole-parameter exception in `types.callback` when explicit callback bounds are available. Wrapping a pointer type in a tuple must not silently change capture rights. Rewrite resolved callbacks to their callable bounds, retaining once, ABI and effect limits. That costs tokens and needs a separate migration.|
|Imports and files, 20,106 `use`, 7,356 simple paths costing 46,356 tokens, 2,701 file modules|A deleted import can add two tokens per reference. Remove only after pricing all resolved uses and preserving aliases, trait scope and re-exports. File discovery saves up to 8,103 tokens but must reproduce conditional inclusion and module identity.|
|Unused results, 2,262 plain must-use attributes, 1,791 discard bindings|Default checking could remove 9,048 tokens. Charge two for each newly necessary explicit discard. Keep obligations stronger than discard. A binding to underscore and assignment can differ in how long a value lives.|
|Macros, 95,144 word-bang-group starts, 90 macro_rules words|A bang costs one and tells the parser to accept arbitrary tokens. Remove it only when a typed call handles the input, including evaluation count, hygiene and formatting. Deleting punctuation alone makes argument parsing depend on what the name resolves to.|
|Suspension, 76 async and 190 await words|One keyword or dot plus keyword. Inferred waiting can remove them only after preserving deferred execution, cancellation and stored futures. A call that returns work and a call that performs it differ.|
|Casts, 2,924 `as` including aliases, 759 numeric target windows|One operator and a type. A named conversion may cost more but specifies overflow. Keep the target and rounding or truncation contract through migration.|
|Literal and comment alternatives|One literal token hides arbitrary payload cost. Raw delimiters save escapes but require scanning to a matching fence. Byte, text and C forms change type or termination. Keep them. A tick needs lexical lookahead for character versus lifetime. Docs attach to an item or scope, ordinary comments do neither.|

## Remaining grammar inventory

Names grouped by parser responsibility in [syntax](/compiler/src/rust/syntax). Counts below are token sightings or stated windows. Shared punctuation and contextual words also occur in other roles. Unnumbered forms are retained without a separate frequency claim.

- Items — functions (90,985 fn words), const (25,140), static (902), type (2,855), structs (11,356 including 918 simple tuple heads), enums (4,663), unions (269 words), variants and discriminants, traits (596), impl (24,184 including opaque types), associated items, foreign blocks and ABI (761 extern), inline modules, use trees, glob, rename, reuse, macro definitions and invocations.
- Modifiers — sealed, safe, unsafe (7,356 including 350 parenthesized grants), hazard lists, default, auto, negative impl, final, const, pure, extern, variadic, receiver, code parameter (one simple head), capability (3,450 using-name-colon), source paths, effect rows, visibility scopes, inner attributes (2,504), conditional, unsafe and grouped metadata, key/value payloads.
- Types — named, inferred, never, unit, tuple, group, array (13,735 simple bracket-word-semicolon windows including repeats), slice, reference, raw pointer (2,255 star-mut/const), bare and dyn objects (1,072 dyn), opaque bounds, union, refinement, non-null, typeof, const block, macro type, callback, function pointer.
- Generics and paths — local, rooted, crate, super, self, Self, missing owner, qualified self, associated segment, callable path, type/lifetime/const parameters and arguments, defaults, equality and bound constraints, optional and const bounds, outlives, captures, higher-ranked binder, where (1,272), where const (11), where each (1). A bare const argument can need resolution without changing its token extent.
- Patterns — wildcard, identifier or constant, mut, ref (633, including 39 ref mut), reference, box, deref, capture, literal and negative literal, path, constructor, tuple, slice, group, field rename, rest (22,107 before closers including ranges), range endpoints, alternatives, guards, const, macro. A comma distinguishes singleton tuple from grouping.
- Expressions — path, hole, literal, group, tuple, array, repeat, record update, field, tuple index, index, call, method, closure (37,764 bar-word-bar windows), capture modes, block, with (5,543 simple providers), const, unsafe, async, generator, try, builtin, macro, propagation, fallback (21 adjacent question-token windows before checking spacing).
- Control — if (88,943), else, match guards, loop (1,088), while (4,575), for-in (15,607 simple binders), inline for (35), for await, labels (54 loop/block heads), break (3,844), continue (5,873), return (43,461), yield, become, yeet. Statements include empty, local item, super let, let-else, macro, expression and block tail.
- Operators — negate, invert, dereference, borrow, raw borrow (382), arithmetic, shifts, bitwise, equality (33,384 equal and 13,193 unequal), order, short circuit (18,333 conjunction and 20,258 disjunction), ranges (39,171 double dots and 3,437 inclusive), assignment and compound assignment. Keep comparison chaining rejected and group union types beside closure bars.
- Lexemes — Unicode names, 34 raw names, lifetimes and labels (68,494 tick words), booleans (34,400), decimal integer-like (269,019), radix (50,092), float-like (59,817 including dotted indices), scaled decimal candidates (15), separators and suffixes, characters (17,958), bytes (8,372), escapes and continuations.
- Strings — cooked text/byte/C (193,525 / 15,440 / 739), raw text/byte/C (1,901 / 184 / 0), formatted prefix (zero f plus text windows). Comments — line (67,250), doc-like line (161,212 including decorative slashes), nested-capable block (4,129), doc-like block (0). Preserve inner versus outer docs and token spacing in macro fragments.
