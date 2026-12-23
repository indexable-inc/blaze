# Without macros

## Today

The [code argument check](/compiler/src/rust/flow/code_param.zig)
in `compiler/src/rust/flow/code_param.zig` and typed interpolation in
`packages/text/src/interpolation.bl` still need verification together. A macro ban
is premature while a library needs special access to print or assert a value.

## Text with holes is a value

Check that a writer can stream borrowed holes without allocating and a query
can bind each hole as a parameter without ever copying it into SQL text.
Measure the formatter separately from the output sink and its error paths.

For `assert(a == b)`, verify that a library can show both operands and their
source without repeating either expression. Method and indirect calls still
need a way to preserve the argument's evaluation order and control flow.

## Order

1. Make collection methods such as `map` borrow the items by default and take
   ownership on `move`. Let whole-number indices retain their own type through
   the bounds check, including the check for a negative index.
2. Let any crate register an entry or test runner. Check the function's
   parameters against the runner's grants. Supply the manifest for an entry
   and the setup and seeds for a test before the call.
3. Refuse standard macros in `blaze-2027` once each has a checked replacement
   the compiler can apply. Keep Rust callers unchanged.

## Package inventory

To recount declarations in package source, run from the repository root:

```text
rg -n '^\s*(macro_rules!|#\[proc_macro(_attribute|_derive)?\b)' packages -g '*.bl' -g '!**/{bstd,bstd-convert,parser,syntax,vendor,fixtures,rungs,test_data}/**'
```

Review new hits for embedded source strings. A plain search also counts example
input, documentation and parser data. On the 2026-12-23 checkout the latter
search, excluding vendor, went from 169 lines in 76 files to 124 in 54.
In scope, declarations went from 90 to 45 and procedural definitions stayed at
nine. Each row below counts a definition once, by its primary replacement.

| Purpose | Package and definition | Form | Removed |
|---|---|---|---:|
| Compare folded Unicode strings | commonmark `eq` | Test function | 1 |
| Pair a native key and a per-model initializer | check `thread_local` | Existing constant constructor | 1 |
| Build failures, append text and construct JSON | sim `broke`, own `format_into`, script `json` | Functions taking writers, formatting arguments or values | 3 |
| Decode fixed-width fields and name tuples, pack little-endian words, sample and parse numbers | channel `integers`, `tuple`, own `pack_int`, session `scalar`, `unsigned` | Generic helpers and concrete trait implementations | 5 |
| Mix seeds, size a name table and validate a path | foldhash `mix`, phf `name_phf_table`, runtime `path` | Constant functions, including a seed loop | 3 |
| Name fieldless variants, write wire values, frame schemas and project checked fields | text `debug_variants`, session `wire_impl`, format-core `record`, `field` | Reflection, including `where each T: Wire` and `inline for` | 4 |
| Pair function identities with shader descriptors | gpu `entries` | Static tables | 1 |
| Dispatch inflate actions | miniz `generate_state` | One loop over the current state | 1 |
| Give each interner a separate store, select render and exit status at the caller, preserve C calling conventions | intern `_impl_internable`, `_impl_slice_internable`, view `show_call`, objc `messages` | Direct implementations and calls | 4 |
| Declare shared messages, construct typed payloads and specify field lists | session `wire_types` in both roots, `arm_parse`, format-core `__record_fields` | Plain declarations, constructors and types | 4 |
| Borrow and consume vectors, copy tree handles, iterate entries, projections and ranges | own `impl_vec_ref_iter`, `impl_vec_iter`, `copy_tree_handle`, `btree_entries`, `btree_projection`, `btree_range` | Direct trait implementations | 6 |
| Select byte order, borrow UTF-8 buffers and forward value traits | own `endian_writers`, `utf8_buffer_methods`, `impl_shared_value_traits` | Direct methods and implementations | 3 |
| Select event or span severity | trace `error`, `warn`, `info`, `error_span`, `warn_span`, `debug_span`, `trace_span` | Removed aliases, passing levels to the remaining site macros where used | 7 |
| Read and write record fields, locate an inline snapshot | data `fields`, test-utils `expect` | Unused exports retired in favor of field readers and `expect_text` | 2 |

### Callers that have to move together

- **Literals and collections.** runtime `var` validates environment names for
  bstd-convert output. Use `const { EnvVar::new("HOME") }.to_var_name()`.
  own `vec_in` constructs or repeats elements and `format_in` allocates formatted
  text. Use the vector constructors and `text::format`. data `value` builds
  nested values in one allocator, including harness fixtures. Use
  `Value::object_from`, `Value::array_from` and `ToValue`. phf `phf_table`
  sizes the syntax attribute index. Use `Phf::new` with `slots` and `buckets`.
- **Names and conversions.** kit `id` gives an index a distinct type and debug
  name. Use `TypedId<Tag>` with a named tag. own `enum_from` gives each payload
  a conversion into its enum. Write the short `From` implementations. bstd
  still uses both macros.
- **Assertions and snapshots.** assert `__bstd_test_assert_eq` and
  `__bstd_test_assert_ne` borrow each operand once and delay the message until
  failure. bstd re-exports them. For the expression form see the code argument
  requirement above. test-utils `expect_file` resolves a snapshot relative to
  the caller and `assert_eq_text` shows a diff with optional lazy context.
  Parser and syntax can use `expect_file_at` and the text assertion functions
  once those callers can change.

### Missing general operations

Examples here describe requirements. They are not proposed stable spellings.
The [iteration rules](/compiler/src/rust/extensions.md) cover fields and variants.
A field bound does not introduce new items. [Type descriptions](type-of.md)
do not create named methods or trait implementations.

- **Repeat an item over a finite set of types.** For example, instantiate
  `impl Zeroable for T` for every T in a checked list. own
  `impl_primitive_pod` pairs integer representations with nonzero checks,
  `impl_container_drop` chooses release by context, `impl_field_drop` forwards
  that context to one field, and `impl_bind_col` pairs shared and exclusive
  column bindings. Preserve the finite set of allowed contexts.
  gpu `vector` declares the lane layouts and constructors, `ops` supplies
  arithmetic with scalar and vector operands, `int_bit_ops` masks shifts and
  implements bit operations, and `float_vector` supplies geometric methods.
  Item iteration needs to preserve the scalar overflow rules and each layout.
- **Delegate through a typed view.** For example, derive ordering of a wrapper
  through its slice without ordering its allocator. own `impl_vec_slice_traits`,
  `impl_owner_traits` and `impl_str_traits` implement the slice, pointee and
  string contracts. `btree_views` and `btree_lookup` share traversal and
  borrowed-key lookup between two map owners. kit `newtype` declares wrappers,
  views, quantities and affine point/delta pairs. The latter also need
  constant generic arithmetic with checked mixed-width conversions.
- **Map fields to types and construct the result.** For example, transform
  `(X, Y)` into `(&'a [X], &'a [Y])` and borrow each column exactly once.
  own `tuple_columns` maps rows to columns, `branded_tuple_columns` carries a
  shared length witness, and `soa` adds named row and column accessors.
  Keep borrows and brands in reflected types. The same construction operation
  could replace the explicit session payload constructors.
- **Enumerate named declarations with constant metadata.** intern
  `define_symbols` keeps symbol constants, dense IDs, aliases and lookup text
  in one order. A typed projection such as `symbols.foo` needs a stable
  field identity and a constant value. sim `points` needs every variant's
  fully qualified path as an ID, and `plants` associates each fault with
  an error predicate and its diagnostic. A constant table keyed by reflected
  variants must check completeness. bstd still calls both.
- **Associate static storage with the caller.** trace `__fields` pairs names
  with lazy values, `__span` and `__event` cache metadata and dispatch only
  when enabled. `span` and `event` select target, parent and level.
  `info_span`, `debug` and `trace` serve parser, syntax and formatter callers.
  A function needs a distinct static per source call, for example
  `site_at_caller(level, fields)`, plus a closure for disabled-site laziness.
- **Register typed functions and data.** runtime `main` and `test` turn grant
  parameters into launch and simulation setup. sim `kind_test` exposes the
  test category through its path. These need runner registration with
  parameter and test metadata, as above. registry `register` links a static
  value at image load. harness-native-api `module` exports a manifest, init
  and panic retrieval per image. Support a typed static registry and constant
  export names, for example a checked prefix plus the image name.
- **Prove field and representation constraints.** own `impl_pod` and the gpu
  procedural derive `Pod` require every field to be plain data, a supported
  representation and a proof of no padding. For example, a checked structural
  implementation must refuse `(u8, u32)` with a gap before the second field.
  gpu derives `Varyings` and `ShaderStruct` need field locations, stage traits
  and a constant shader layout. harness-native-flecs-derive `Layout` and
  `Component` need struct and enum layouts checked against the layout lock,
  registration and, for components, world identity.
- **Read typed function bodies at compile time.** gpu-macros `vertex`,
  `fragment` and `kernel` expose stage descriptors and named parameter slots.
  Signature reflection can supply the parameters. Lowering shader code,
  including `helper` and kernels with IR, also needs a typed body, for example
  `lower(body_of(shade))`, with dependencies tracked through calls.
