# One kind of type, known early or late

A type is a value. The only question is when it is known. Generics, reflection, the kinds of a [world](tables.md) and `dyn` are the same
types at three different times, so they have the same names, the same patterns and the same rules.

| Known | Example | What is left at run time |
|---|---|---|
| where it is written | `x: i32`, `TypeDesc::of::<Sail>()` | nothing |
| where the function is used | `T` in `fn first<T>(list: List<T>) -> T?` | nothing |
| while the program runs | what a `dyn` holds, the kinds of an entity, a loaded module | a tag beside the value or its table |

The compiler moves each one as early as it can. Nobody marks a type as kept or erased: a tag exists only where a late type is asked about.

## A match turns late into early

A pattern that names a type is the one way from a late type to an early one. It asks once, and the body knows the answer:

```
step unfold(Does(mut ?sail: Sail)) using dt: Time { sail.set += 0.05 * dt }
```

Which jobs are sails is found out while the program runs. In the body `sail` is a `Sail` as in any other function: no cast, no second check,
and code that is compiled for `Sail`. A cast that can be wrong is never needed, so there is none in safe code.

The same match works on a parameter:

```
fn sort<T: Ordered>(mut list: List<T>) {
    match T {
        u8 => count_sort(mut list),
        _ => merge_sort(mut list),
    }
}
```

In the first arm `T` **is** `u8`, so `list` is a `List<u8>`. The definition is checked with all its arms once, and each use keeps one arm. This
one form replaces specialized impls, the comparison of two `TypeId`s followed by a cast, and a macro that writes one impl for each type.

## A function that looks says so

`fn first<T>(list: List<T>) -> T?` promises something by its type alone: it treats every `T` alike, so it can only give back an item of the
list. That promise is worth a lot to a reader, a proof and the optimizer. It is gone when any function may ask what `T` is.

So asking is an effect, `reflect`, beside `panic` and `alloc`:

- **Inferred**, as every [effect](effects.md). Nobody writes it, and the signature that a tool prints shows it.
- **Forbidden where it matters**, with the same words as the others: a limit of a function, a module or a package.
- **Only for a type that is still open.** `reflect` belongs to the definition. For a known type the answer is a constant, so a caller that
  fixes `T` does not have the effect, and `main` never does.

| In a function of `T` | `reflect` |
|---|---|
| `match T`, `TypeDesc::of::<T>()`, the name or identity of `T`, a loop over its members | yes |
| making a `dyn Any` of a `T`, which writes down what it is | yes |
| a choice between impls that a caller did not make, as in a specialized impl | yes |
| a method that a bound promises: `T: Debug` | no, the caller gave it |
| moving, dropping or comparing a `T` through its bounds | no |
| its size and alignment | no |

Size and alignment stay free because every container needs them. So the exact promise is: **without `reflect`, a function cannot tell two types of
one layout apart**, except by what its caller gave it.

`pure` allows `reflect`. The type is an argument like the others, and the same arguments give the same answer.

### What the optimizer gets

The promise is a fact about machine code. Take a function without `reflect` that uses nothing of `T` but its layout. Its code for `Meters` and
for `Feet`, both one `u32`, is the same. It is generated once, kept once in the store, and a call through either type finds it warm in the cache. To
find that out before the code is generated saves the time, and comparing the finished bytes does not.

## Left out on purpose

| Not added | Because |
|---|---|
| marks for kept and erased types, as the quantities of [Idris 2](https://doi.org/10.4230/LIPIcs.ECOOP.2021.9) | the idea is right, and the compiler can infer the mark |
| a bound such as `T: Reflect` | each function above it would have to repeat the bound, as with variables for effects |
| any expression inside any type | checking would run programs of any length, and [contracts](contracts.md) say most of it |
| a second word for kinds in a world | `Sail` is one type, whoever asks |

A [constant value can still make a type](type-of.md), as that ends before the function is checked.

## Today

- The names and identities of types and the loops over members work. All count as nothing: a function under an empty row can ask for the name of
  its `T`, and no tool shows it. The [rule for each built-in](/compiler/src/rust/mono/effects/reach.zig) is where `reflect` starts.
- What a definition does with its parameters open is [asked already](/compiler/src/rust/mono/effects/own.zig), but only where an instance goes
  beyond its row. No instance has `reflect`, so a promise about it has to ask the definition each time.
- `match T` does not exist. It needs an arm that knows more about `T` than the function does.

In this order: the effect, the shared code for equal layouts with a test on the emitted code, `match T`.

Open: the specialized impls of std pick a faster way to the same answer. Each needs a trusted limit with that reason, or half of the library
counts as `reflect`.
