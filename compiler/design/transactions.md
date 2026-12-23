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
