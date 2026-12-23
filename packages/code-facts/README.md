# Package facts

Implement `Kind` for a value that can answer a question at one node of
`blaze_rows::code::Code`. Its associated type is the value column. Return
`None` where the question does not apply. The producer supplies a stable
digest of everything that determines the answer, including its codec and
any configuration it reads. [Arity](src/arity.bl) uses the digest of its
source because it depends only on the closed quote and that implementation.

Inside `blaze_store::with_store`, with a store for derived answers, call

```blaze
blaze_code_facts::ask(cx, store, definition, code, &blaze_code_facts::arity::Arity, |row| {
    if row.value >= 4 { record(row.definition, row.place, row.value); }
})?;
```

The node number indexes the quote in preorder. The compiler's world
rows index the source syntax tree. A quote does not currently carry a
map back to that tree. Use the code-store identity to join by definition.
This package does not install a new compiler flag.

The cache address combines the producer digest and the complete quote.
An identical quote in two definitions reuses the stored bytes and binds
the current identity on read. A column stores one presence byte per node,
followed for each present value by its encoding. The store validates the
object digest. A bad tag, short value or trailing bytes fails the read.
Treat emitted rows as provisional until the call succeeds. Remove the
hexadecimal address root when the column can be collected.
