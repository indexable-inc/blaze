# Transactions

A transaction is a function that takes a state and changes it. Nothing else has to be learned.

```
fn split_package(mut code: Code, from: Path, to: Path, names: List<Name>) ! NotFound | Taken {
    code.create_package(to)?
    for name in names { code.move(from.join(name), to.join(name))? }
    for user in code.users_of(names) { user.fix_paths()? }
}

world.land(main, split_package(_, "text", "text-edit", ["distance", "Patch"]))
```

- **All or nothing.** It returns and all changes are there at once, or it fails and none is. Nobody sees the middle.
- **It composes by a call.** One transaction calls another, and the whole is one transaction. `try` around a part gives that part back
  and goes on.
- **It is any code**: loops, queries, helpers, types of your own. There is no second language for it.
- **It touches only its state.** The effects of the function say so, and the compiler checks it. So it can be run again, looked
  at before, tested on an example, and played again later. This is the one rule, and all the rest follows from it.

## When something changed meanwhile

The store keeps what the function read. If none of that changed, it lands. If some did, **the function runs again on the new state**.
A list of edits can only be laid over what is there now. A function knows what was meant: `split_package` above finds a caller that
was added a second ago, and no merge of text would.

- An agent that made its edits by hand has no function. Then the list of edits is the transaction and is carried over by
  definition, as in [the code store](/compiler/design/code-store.md).
- One that keeps losing gets a turn alone, after a number of tries. No lock is held while anyone thinks, so nothing can wait in a circle.
- Counters, sets and logs say that their order does not matter. Two that add to one do not disturb each other.

## A branch follows another

A branch is a parent and the transactions on top of it. It has no copy of the parent. When the parent moves, the branch moves:
its transactions stand on the new state, and only those that read something that changed run again.

- **Nothing moves under your feet.** A running call, a check and a query see one state from start to end. A session goes over to the
  new one between two steps, and says in one line what changed of the things that it used.
- **When it does not fit any more**, the branch stays on the last state of the parent where it did, and says so: which transaction,
  what it read, who changed it. The parent never waits. The branch goes on working and can be read.
- Branches may stand on branches. A change at the bottom goes up only as far as someone read it.
- `branch.pin()` stops the following, for a release or a measurement. A tag is a branch that is pinned for good.

## Changes that pass each other

Two changes at once to one thing: is that a conflict? The type says it, where a reader looks for it.

| Type | Two changes at once | |
|---|---|---|
| `T`, any plain type | conflict: the second runs again | the default, and always safe |
| `Counter` | both count | |
| `Grow<T>`, `Log<T>` | both are in. A log has a fixed order that is the same for all | nothing is taken out |
| `Bag<T>` | both are in. Adding beats a removal that did not see it | |
| `Latest<T>` | one wins and the other is kept in the history | a loss that was chosen |
| `Text` | both edits, by place and not by number of a character | for people who write together |
| `Map<K, V>` | by key, then by the type of `V` | so a type made of these is one of these |

```
type Task(
    title: Latest<str>,
    done: bool,              // plain: two answers at once are a conflict
    notes: Log<Note>,
    votes: Counter,
)
```

These are the types known as CRDTs. They are a library, by one trait with three laws, that order, grouping and repetition do not matter.
The laws are [claims](/compiler/design/what-is-language.md), so a type of your own is proven or at least searched for a failing case.

**They are not the foundation.** They promise that all sides end up equal, and not that the result is right. One side changes a
signature, the other adds a caller: both sets of edits merge, all copies agree, and the program is broken. So:

- **With one store in reach**, transactions decide, and these types only save them from running again.
- **Without contact**, on another machine or offline, a transaction may land at once if all that it changes passes others, and if
  each `always` still holds after any merge. The compiler decides this from the types and the claims. "The sum of votes only grows"
  holds. "The balance is never below zero" does not: two sides may each spend the last coin. Such a one waits for contact, and says so before
  it is run and not after.

What is easy to get wrong, and each is a test: a removal beside an edit of the same thing, moving a folder into itself from two
sides, a list that is sorted on one side while the other adds, a name taken twice at once, clocks that are wrong, a copy that comes
back after a year, and a history that never gets shorter.

## Rules of the state

A state has claims, and they hold after each transaction. They are the claims of the language and nothing new:

```
type Bank(accounts: Map<Id, Money>)
    always self.accounts.values().sum() == TOTAL
```

A transaction that breaks one does not land, and the answer has the smallest input that breaks it. Where the compiler can prove that a
transaction keeps a claim, it is not checked when it runs.

## The world outside

A mail cannot be taken back. So a transaction does not send it. It writes down that it is to be sent, and this lands with the rest.
After that it is sent, with a number that lets the other side drop a second copy. If the machine stops between, it goes on from there.

- A chain with steps in the world outside, such as paying and then booking, is a list of transactions, and each names the one that makes good
  for it. The compiler asks for that one. It is a library.
- Two stores, or a store and GitHub, do not land as one. The type says it: `land` takes names of one store. Across stores it is a chain.

## What an agent sees

```
let p = main.preview(split_package(_, ..))   // what would change, and what breaks. Nothing has landed
p.changes.where(.kind == .Signature)
p.land()                                     // the same, unless someone was faster
main.log().last(5)                           // who, what, why, what was checked
main.undo(tx)                                // a new transaction that takes one back, if nothing rests on it
```

A refusal says what was read, who changed it and since when, and gives the next step. It is a value and no text to be read.

## One mechanism

Code, a table, a setting, a task list and the state of a running service are all states behind a [name](/compiler/design/shared-world.md), and all of them
land by this one function. A database is such a state with an index.

## To settle

A transaction that reads very much, such as all of the code, always loses: it states a query and not each row, and only a change
to the answer counts. One that runs for hours keeps an old state alive, and the store says what that costs. What a user's own type must
offer so that two changes to it can pass each other. How an `always` over all rows is checked by the change alone.
