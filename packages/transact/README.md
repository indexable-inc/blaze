# Transactions

```bl
#[derive(Clone, Copy)]
struct Bank<'a> { accounts: transact::Map<'a, Id, Money> }

fn total(bank: &Bank<'_>) -> bool {
    bank.accounts.values().map(u128::from).sum::<u128>() == TOTAL
}

fn transfer(bank: &mut Bank<'_>, from: Id, to: Id, amount: Money) -> Result<(), Problem> {
    let left = bank.accounts.get(from).ok_or(Problem::Missing(from))?;
    if left < amount { return Err(Problem::Funds(left)); }
    let other = bank.accounts.get(to).ok_or(Problem::Missing(to))?;
    if from == to { return Ok(()); }
    let credit = other.checked_add(amount).ok_or(Problem::Overflow)?;
    let mut accounts = bank.accounts;
    accounts.insert(from, left - amount)?;
    accounts.insert(to, credit)?;
    bank.accounts = accounts;
    Ok(())
}

let mut local = Bank { accounts };
let bank = world.name("bank", local)?;
let mut bank = bank.always("total", total)?;
transfer(&mut local, a, b, 3)?;
bank.land(|b0| transfer(mut b0, a, b, 3))?;
let p = bank.preview(|b0| transfer(mut b0, a, b, 3))?;
let debits = p.changes(|b0| b0.accounts).filter(|c| c.key == a);

fn take(board: &mut Board<'_>, agent: Agent) -> Result<Task, Refusal> {
    let mut t = board.tasks.values().filter(|t| t.owner.is_none())
        .min_by_key(|t| t.priority).ok_or(Refusal::NothingToDo)?;
    t.owner = Some(agent);
    board.tasks.insert(t.id, t).map_err(Refusal::Allocation)?;
    Ok(t)
}
```

See the [bank and board tests](/packages/transact/src/ordinary.bl) for the
complete types. Start with `World::new(arena)` and `Map::new(arena)`.
Each call to `name` creates an independent history, even with the same label.
Use isolated copyable values. Keep the arena alive for all snapshots.
It reclaims allocations together, including those made by discarded previews.

Drop a preview to cancel or call `bank.commit(move p)` to publish.
A stale preview runs the function again, so keep effects outside it.
Claims check the whole candidate. `LandError::Body(e)` carries the
function's error. `undo(i)` accepts the most recent zero-based entry.
