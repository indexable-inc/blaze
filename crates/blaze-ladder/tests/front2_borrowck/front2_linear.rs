//! The linearity check (linear.md, errors-must-be-handled.md phase 2) on the borrow check's
//! path, by case, each beside its control (rule 23): the line named in a case's comment is the
//! one whose removal (or addition) flips it. A refused case carries a `linear` or `must_handle`
//! finding; an accepted one carries neither and is not refused (a check that did not run to its
//! end is a refusal, never a pass).
//!
//! - `scope_end` (refused) / `consumes` (accepted): `t.commit();` flips it.
//! - `into_struct` (refused): the linear value moved into an unmarked struct, the struct
//!   dropped / `into_struct_returned` (accepted): `w` returned.
//! - `returned` (accepted) / `scope_end`.
//! - `q_edge` (refused): `?` exits while `t` is live / `q_consumed_first` (accepted): the
//!   `t.commit();` moved above the `?`.
//! - `overwrite` (refused): `t = Txn::open();` drops the old value / `reassign_after_consume`
//!   (accepted): `t.commit();` before the assignment.
//! - `forget` (refused): `core::mem::forget(t)` / `consumes`.
//! - `drop_with_one` (accepted: unique `Cx` in scope elaborates `b.drop_with(&cx)`),
//!   `drop_with_two` (refused: ambiguous `Cx` bindings), `drop_with_none` (refused: missing `Cx`),
//!   `drop_with_blocked_by_borrow` (refused: active `&mut` borrow on `cx`),
//!   `drop_with_uninitialized` (refused: `cx` moved out before `b` drops),
//!   `drop_with_q_edge`, `drop_with_early_return`, `drop_with_overwrite`, `drop_with_cond_move`,
//!   `drop_with_ref_param`, `drop_with_mut_ref_param`, `drop_with_mut_one`,
//!   `drop_with_mut_blocked_by_shared`, `drop_with_mut_from_shared_ref`,
//!   and `drop_with_explicit` (accepted): `b.drop_with(&cx);`.
//! - must-handle: `let_discard` (`let _ = f();`, refused), `ok_discard` (`f().ok();`, refused),
//!   `match_variants` (every `Err` handled by variant or passed up, accepted), `question`
//!   (`f()?`, accepted).
//! - patterns (each accepted case / its control with one subpattern made `_`):
//!   `nested_variants` / `nested_wild` (`Err(Outer::Inner(E::NotFound))`), `or_variants`,
//!   `or_binding` / `or_binding_wild` (an or-pattern that binds), `tuple_variants` /
//!   `tuple_wild` (a tuple of results), `let_else_nested` / `let_else_wild`; `or_moves_two`,
//!   `or_moves_three` (a linear field moved out of each alternative) / `or_moves_one_left`,
//!   `or_moves_alt_left` (a `{ .. }` arm over a variant holding a `Txn`).
//! - async: `async_handled` / `async_dropped` (`let _ = f();`), `async_consumed_first` /
//!   `async_across_await` (`t.commit();` below the `.await`), `in_async_block` (its own flow: a
//!   `must_handle` finding).
//! - nested async blocks as flows: `async_block_consumes_capture`, `async_block_error_passed_up`
//!   (accepted) / `async_block_future_dropped`, `async_block_capture_unconsumed`,
//!   `async_block_held_across_await` (`linear`).
//! - inline const blocks as flows: `const_block_consumes`, `const_block_plain_beside`,
//!   `const_block_super_let` (accepted) / `const_block_drops` (`linear`),
//!   `const_block_value_marked` (`FromConst`).
//! - a split temporary: `split_question` (`let (a, n, b) = pair()?;`), `split_match` (the same
//!   through `match pair() { Ok(v) => v, .. }`), both accepted / `split_one_left` (refused):
//!   `b.commit();` removed.
//! - `plain`: a program with no mark, unchanged (no finding, not refused).
//! - Generic instantiation (rule 4): `unmarked_generic` (refused by the spec) /
//!   `marked_generic` (accepted): their own test, red until blaze-zir keeps a generic
//!   parameter's attributes (`#[blaze::linear] T`); today a marked value moved into any call is
//!   taken as consumed.
//! - `Copy` (its own fixture, `COPY_SOURCE`): `uses_copy_marked` (the `Copy` impl refused at
//!   its head) / `uses_moved_marked` (accepted).
//! - library callees that may drop an argument: `swallowed_by_get_or_insert`, `ok_or_eager`,
//!   `inserted_over` (`Discarded`) / `kept_in_option`, `ok_or_lazy`, `replaced_over`
//!   (accepted); a value stored through `&mut`: `stored_through_mut_dropped` (refused) /
//!   `stored_through_mut_returned` (accepted).
//! - `truncate` by element type: `truncated_plain_elements` (accepted) /
//!   `truncated_marked_elements` (refused).
//! - per-argument library callees: `finish_open`, `ok_payload_kept` (accepted) /
//!   `map_or_default_marked`, `err_payload_dropped` (refused).
//! - a place proved `None`: `set_if_none`, `set_if_not_some`, `set_if_let_none`,
//!   `tuple_proved_none` (accepted) / `set_if_some`, `tuple_proved_some`, `set_after_a_write`,
//!   `tuple_written_between` (refused).
//! - a constructed error: `made_up_front` (refused) / `made_where_used` (accepted).
//! - an awaited result: `awaited_then_returned`, `awaited_as_tail`, `linear_awaited_consumed`
//!   (accepted) / `awaited_then_dropped` (refused).
//! - fall-through arms: `fall_through_narrowed` (accepted) / `fall_through_holds` (`linear`),
//!   `fall_through_error` (`must_handle`).
//! - a copy out from behind a reference: `copied_from_behind_ref`, `copied_owned` (accepted) /
//!   `copied_from_behind_ref_dropped` (a finding, checked to the end).
//! - ADTs behind references (made where they can be, never asked by a row behind one): `field_behind_ref`,
//!   `tuple_field_behind_ref`, `field_behind_two_refs`, `library_adt_behind_ref`,
//!   `write_behind_ref` (accepted) / `field_owned` (control, owned) /
//!   `field_behind_ref_dropped`, `error_written_behind_ref` (findings, checked to the end);
//!   and the refusal for one asked past the gathering, named by path (`LinearUngathered`).
//! NOT YET RUN (written 2026-11-27 and 2026-11-28 by write-only lanes).

use blaze_ladder::crates::{DirShelf, Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::borrows::BorrowRefused;
use blaze_ladder::front2::keys::MemberKind;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::refusal::SourceFile;

const SOURCE: &str = r#"
#![feature(super_let)]

#[blaze::linear]
pub struct Txn {
    id: u32,
}

impl Txn {
    pub fn open() -> Txn {
        Txn { id: 1 }
    }

    #[blaze::consumes]
    pub fn commit(self) {
        let Txn { id: _ } = self;
    }
}

pub struct Wrap {
    pub t: Txn,
}

#[blaze::drop_with]
pub trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

pub struct Cx {
    pub n: u32,
}

#[blaze::linear]
pub struct Buf {
    pub len: u32,
}

impl<'a> DropWith<&'a Cx> for Buf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Cx) {
        let Buf { len: _ } = self;
        let _ = cx.n;
    }
}

#[blaze::linear]
pub struct MutBuf {
    pub len: u32,
}

impl<'a> DropWith<&'a mut Cx> for MutBuf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a mut Cx) {
        let MutBuf { len } = self;
        cx.n += len;
    }
}

fn take_cx(_: Cx) {}

#[blaze::must_handle]
pub enum E {
    NotFound,
    Other(u32),
}

pub fn f() -> Result<u8, E> {
    Ok(1)
}

fn scope_end() {
    let t = Txn::open();
}

fn consumes() {
    let t = Txn::open();
    t.commit();
}

fn into_struct() {
    let w = Wrap { t: Txn::open() };
}

fn into_struct_returned() -> Wrap {
    let w = Wrap { t: Txn::open() };
    w
}

fn returned() -> Txn {
    Txn::open()
}

fn q_edge(x: Result<u8, u8>) -> Result<u8, u8> {
    let t = Txn::open();
    let v = x?;
    t.commit();
    Ok(v)
}

fn q_consumed_first(x: Result<u8, u8>) -> Result<u8, u8> {
    let t = Txn::open();
    t.commit();
    let v = x?;
    Ok(v)
}

fn overwrite() {
    let mut t = Txn::open();
    t = Txn::open();
    t.commit();
}

fn reassign_after_consume() {
    let mut t = Txn::open();
    t.commit();
    t = Txn::open();
    t.commit();
}

fn forget() {
    let t = Txn::open();
    core::mem::forget(t);
}

fn drop_with_one() {
    let cx = Cx { n: 0 };
    let b = Buf { len: cx.n };
}

fn drop_with_two() {
    let cx = Cx { n: 0 };
    let other = Cx { n: 1 };
    let b = Buf { len: cx.n + other.n };
}

fn drop_with_none() {
    let b = Buf { len: 0 };
}

fn drop_with_explicit() {
    let cx = Cx { n: 0 };
    let b = Buf { len: cx.n };
    b.drop_with(&cx);
}

fn drop_with_q_edge(x: Result<u8, u8>) -> Result<u8, u8> {
    let cx = Cx { n: 0 };
    let _b = Buf { len: cx.n };
    let v = x?;
    Ok(v)
}

fn drop_with_early_return(flag: bool) -> u32 {
    let cx = Cx { n: 0 };
    let b = Buf { len: cx.n };
    if flag {
        return 1;
    }
    b.drop_with(&cx);
    2
}

fn drop_with_overwrite() {
    let cx = Cx { n: 0 };
    let mut b = Buf { len: cx.n };
    b = Buf { len: 1 };
    let _ = b.len;
}

fn drop_with_cond_move(cond: bool) {
    let cx = Cx { n: 0 };
    let b = Buf { len: cx.n };
    if cond {
        b.drop_with(&cx);
    }
}

fn drop_with_ref_param(cx: &Cx) {
    let _b = Buf { len: cx.n };
}

fn drop_with_mut_ref_param(cx: &mut Cx) {
    let _b = Buf { len: cx.n };
}

fn drop_with_blocked_by_borrow() {
    let mut cx = Cx { n: 0 };
    let r = &mut cx.n;
    {
        let _b = Buf { len: 1 };
    }
    *r += 1;
}

fn drop_with_uninitialized() {
    let cx = Cx { n: 0 };
    take_cx(cx);
    let _b = Buf { len: 1 };
}

fn drop_with_mut_one() {
    let mut cx = Cx { n: 0 };
    let _b = MutBuf { len: 1 };
    let _ = cx.n;
}

fn drop_with_mut_blocked_by_shared() {
    let mut cx = Cx { n: 0 };
    let r = &cx.n;
    {
        let _b = MutBuf { len: 1 };
    }
    let _ = *r;
}

fn drop_with_mut_from_shared_ref(cx: &Cx) {
    let _b = MutBuf { len: cx.n };
}

fn let_discard() {
    let _ = f();
}

fn ok_discard() {
    f().ok();
}

fn match_variants() -> Result<u8, E> {
    let v = match f() {
        Ok(v) => v,
        Err(E::NotFound) => 0,
        Err(e) => return Err(e),
    };
    Ok(v)
}

fn question() -> Result<u8, E> {
    let v = f()?;
    Ok(v)
}

pub enum Outer {
    Inner(E),
    Plain,
}

pub fn g() -> Result<u32, E> {
    Ok(1)
}

fn nested_variants(r: Result<u8, Outer>) -> u8 {
    match r {
        Ok(v) => v,
        Err(Outer::Inner(E::NotFound)) => 0,
        Err(Outer::Inner(E::Other(_))) => 1,
        Err(Outer::Plain) => 2,
    }
}

fn nested_wild(r: Result<u8, Outer>) -> u8 {
    match r {
        Ok(v) => v,
        Err(Outer::Inner(_)) => 0,
        Err(Outer::Plain) => 2,
    }
}

fn or_variants() -> u8 {
    match f() {
        Ok(v) => v,
        Err(E::NotFound | E::Other(_)) => 0,
    }
}

fn or_binding() -> u32 {
    match g() {
        Ok(v) | Err(E::Other(v)) => v,
        Err(E::NotFound) => 0,
    }
}

fn or_binding_wild() -> u32 {
    match g() {
        Ok(v) | Err(E::Other(v)) => v,
        Err(_) => 0,
    }
}

fn tuple_variants() -> Result<u8, E> {
    match (f(), f()) {
        (Ok(a), Ok(b)) => Ok(a + b),
        (Err(e), Ok(_)) => Err(e),
        (Ok(_), Err(e)) => Err(e),
        (Err(e), Err(E::NotFound)) => Err(e),
        (Err(e), Err(E::Other(_))) => Err(e),
    }
}

fn tuple_wild() -> Result<u8, E> {
    match (f(), f()) {
        (Ok(a), Ok(b)) => Ok(a + b),
        (Err(e), Ok(_)) => Err(e),
        (Ok(_), Err(e)) => Err(e),
        (Err(e), Err(_)) => Err(e),
    }
}

fn let_else_nested(r: Result<u8, Outer>) -> u8 {
    let Err(Outer::Inner(E::NotFound)) = r else { panic!("not the one") };
    0
}

fn let_else_wild(r: Result<u8, Outer>) -> u8 {
    let Err(Outer::Inner(_)) = r else { panic!("not the one") };
    0
}

async fn ready() {}

async fn async_handled() -> Result<u8, E> {
    ready().await;
    let v = f()?;
    Ok(v)
}

async fn async_dropped() {
    ready().await;
    let _ = f();
}

async fn async_consumed_first() {
    let t = Txn::open();
    t.commit();
    ready().await;
}

async fn async_across_await() {
    let t = Txn::open();
    ready().await;
    t.commit();
}

fn in_async_block() {
    let _later = async {
        let _ = f();
    };
}

fn drive<#[blaze::linear] T>(#[blaze::consumes] _future: T) {}

fn async_block_consumes_capture() {
    let t = Txn::open();
    let fut = async move {
        t.commit();
        ready().await;
        let u = Txn::open();
        u.commit();
    };
    drive(fut);
}

fn async_block_future_dropped() {
    let t = Txn::open();
    let _fut = async move {
        t.commit();
    };
}

fn async_block_capture_unconsumed() {
    let t = Txn::open();
    let fut = async move {
        let _keep = &t;
    };
    drive(fut);
}

fn async_block_held_across_await() {
    let fut = async move {
        let t = Txn::open();
        ready().await;
        t.commit();
    };
    drive(fut);
}

fn async_block_error_passed_up() {
    let fut = async {
        let v = f()?;
        ready().await;
        Ok::<u8, E>(v)
    };
    drive(fut);
}

fn plain(xs: &[u8], s: String) -> usize {
    let mut n = 0;
    for x in xs {
        n += *x as usize;
    }
    let t = (s, n);
    t.0.len() + t.1
}

pub fn pair() -> Result<(Txn, u16, Txn), E> {
    Ok((Txn::open(), 7, Txn::open()))
}

fn split_question() -> Result<u16, E> {
    let (a, n, b) = pair()?;
    a.commit();
    b.commit();
    Ok(n)
}

fn split_match() -> Result<u16, E> {
    let (a, n, b) = match pair() {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    a.commit();
    b.commit();
    Ok(n)
}

fn split_one_left() -> Result<u16, E> {
    let (a, n, _b) = pair()?;
    a.commit();
    Ok(n)
}

fn keep<T>(t: T) -> u8 {
    let _held = t;
    0
}

fn keep_marked<#[blaze::linear] T>(t: T) -> T {
    t
}

fn unmarked_generic() -> u8 {
    keep(Txn::open())
}

fn marked_generic() {
    let t = keep_marked(Txn::open());
    t.commit();
}

pub struct Store {
    pub n: u32,
}

pub struct Id(pub u64);

pub struct Holder<'a> {
    pub store: &'a Store,
}

fn field_behind_ref(s: &Store) -> Result<u32, E> {
    let v = f()?;
    Ok(s.n + v as u32)
}

fn field_owned(s: Store) -> Result<u32, E> {
    let v = f()?;
    Ok(s.n + v as u32)
}

fn field_behind_ref_dropped(s: &Store) -> u32 {
    let _ = f();
    s.n
}

fn tuple_field_behind_ref(k: &Id) -> Result<u64, E> {
    let v = f()?;
    Ok(k.0 + v as u64)
}

fn field_behind_two_refs(h: &Holder<'_>) -> Result<u32, E> {
    let v = f()?;
    Ok(h.store.n + v as u32)
}

fn library_adt_behind_ref(o: &Option<u32>) -> Result<u32, E> {
    let v = f()?;
    let w = match o {
        Some(x) => *x,
        None => 0,
    };
    Ok(w + v as u32)
}

fn write_behind_ref(s: &mut Store) -> Result<(), E> {
    let v = f()?;
    s.n = v as u32;
    Ok(())
}

fn error_written_behind_ref(slot: &mut Option<E>) {
    *slot = Some(E::NotFound);
}


#[blaze::linear]
pub struct Claim {
    id: u32,
}

impl Claim {
    #[blaze::consumes]
    pub fn publish(self) {
        let Claim { id: _ } = self;
    }
}

pub enum Claimed {
    Done { value: u8 },
    Mine(Claim),
    Idle,
}

fn claim() -> Result<Claimed, u8> {
    Ok(Claimed::Idle)
}

fn fall_through_narrowed() -> Option<u8> {
    match claim() {
        Ok(Claimed::Done { value }) => Some(value),
        Ok(Claimed::Mine(c)) => {
            c.publish();
            None
        }
        _ => None,
    }
}

fn fall_through_holds() -> Option<u8> {
    match claim() {
        Ok(Claimed::Done { value }) => Some(value),
        _ => None,
    }
}

fn fall_through_error(r: Result<u8, E>) -> u8 {
    match r {
        Err(E::NotFound) => 0,
        Ok(n) => n,
        _ => 1,
    }
}

pub enum Rk<'m> {
    A(&'m [u8]),
    B(u32),
}

impl Clone for Rk<'_> {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Rk<'_> {}

impl Rk<'_> {
    fn n(self) -> usize {
        0
    }
}

fn copied_from_behind_ref(r: &Rk<'_>) -> Result<usize, E> {
    let v = f()?;
    Ok(r.n() + v as usize)
}

fn copied_owned(r: Rk<'_>) -> Result<usize, E> {
    let v = f()?;
    Ok(r.n() + v as usize)
}

fn copied_from_behind_ref_dropped(r: &Rk<'_>) -> usize {
    let _ = f();
    r.n()
}

fn swallowed_by_get_or_insert(a: Result<u8, E>, b: Result<u8, E>) -> Result<(), E> {
    let mut first: Option<E> = None;
    if let Err(e) = a {
        first.get_or_insert(e);
    }
    if let Err(e) = b {
        first.get_or_insert(e);
    }
    match first {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn kept_in_option(a: Result<u8, E>) -> Result<(), E> {
    let mut first: Option<E> = None;
    if let Err(e) = a {
        first = Some(e);
    }
    match first {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn ok_or_eager(o: Option<u8>) -> Result<u8, E> {
    o.ok_or(E::Other(1))
}

fn ok_or_lazy(o: Option<u8>) -> Result<u8, E> {
    o.ok_or_else(|| E::NotFound)
}

fn transpose_returned(o: Option<Result<Txn, E>>) -> Result<Option<Txn>, E> {
    o.transpose()
}

fn transpose_dropped(o: Option<Result<u8, E>>) {
    let _ = o.transpose();
}

fn inserted_over(slot: &mut Option<E>) {
    slot.insert(E::NotFound);
}

fn replaced_over(slot: &mut Option<E>) -> Option<E> {
    slot.replace(E::NotFound)
}

fn put(slot: &mut Option<E>, e: E) -> u8 {
    let _ = slot;
    let _ = e;
    0
}

fn stored_through_mut_dropped(a: Result<u8, E>) {
    let mut slot: Option<E> = None;
    if let Err(e) = a {
        put(&mut slot, e);
    }
}

fn stored_through_mut_returned(a: Result<u8, E>) -> Option<E> {
    let mut slot: Option<E> = None;
    if let Err(e) = a {
        put(&mut slot, e);
    }
    slot
}

pub fn read_op() -> Result<u8, u8> {
    Ok(1)
}

fn made_up_front() -> Result<u8, E> {
    let fail = E::Other(3);
    match read_op() {
        Ok(v) => return Ok(v),
        Err(_) => return Err(fail),
    }
}

fn made_where_used() -> Result<u8, E> {
    match read_op() {
        Ok(v) => Ok(v),
        Err(_) => Err(E::Other(3)),
    }
}

async fn fetch() -> Result<u8, E> {
    f()
}

async fn awaited_then_returned() -> Result<u8, E> {
    let result = fetch().await;
    result
}

async fn awaited_as_tail() -> Result<u8, E> {
    fetch().await
}

async fn awaited_then_dropped() {
    let _ = fetch().await;
}

async fn open_later() -> Txn {
    Txn::open()
}

async fn linear_awaited_consumed() {
    let t = open_later().await;
    t.commit();
}

#[blaze::linear]
pub struct Pile<T> {
    items: [Option<T>; 4],
    len: usize,
}

impl<T> Pile<T> {
    pub fn truncate(&mut self, n: usize) {
        if n < self.len {
            self.len = n;
        }
    }
}

fn truncated_plain_elements(p: &mut Pile<u64>) {
    p.truncate(1);
}

fn truncated_marked_elements(p: &mut Pile<E>) {
    p.truncate(1);
}

fn finish_open(open: Option<Txn>) {
    let _ = open.map(|t| t.commit());
}

fn option_and_then_linear(open: Option<Txn>) -> Option<u8> {
    open.and_then(|t| {
        t.commit();
        Some(1u8)
    })
}

fn result_map_err_linear(r: Result<Txn, E>) -> Result<Txn, u8> {
    r.map_err(|e| match e {
        E::NotFound => 0,
        E::Other(n) => n,
    })
}

fn result_unwrap_or_else_linear(r: Result<Txn, E>) -> Txn {
    r.unwrap_or_else(|e| match e {
        E::NotFound | E::Other(_) => Txn::open(),
    })
}

fn bad_linear_param<#[blaze::linear] T>(_t: T) {}

fn map_or_default_marked(o: Option<u8>) -> Txn {
    o.map_or(Txn::open(), |_| Txn::open())
}

fn ok_payload_kept(r: Result<Txn, u8>) -> Option<Txn> {
    r.ok()
}

fn err_payload_dropped(r: Result<Txn, u8>) -> Option<u8> {
    r.err()
}

pub struct Slot {
    pub err: Option<E>,
    pub n: u32,
}

fn set_if_none(s: &mut Slot, e: E) -> Result<(), E> {
    if s.err.is_none() {
        s.err = Some(e);
        Ok(())
    } else {
        Err(e)
    }
}

fn set_if_not_some(s: &mut Slot, e: E) -> Result<(), E> {
    if !s.err.is_some() {
        s.err = Some(e);
        Ok(())
    } else {
        Err(e)
    }
}

fn set_if_some(s: &mut Slot, e: E) -> Result<(), E> {
    if s.err.is_some() {
        s.err = Some(e);
        Ok(())
    } else {
        Err(e)
    }
}

fn set_if_ok(slot: &mut Result<(), E>) {
    if slot.is_ok() {
        *slot = Err(E::NotFound);
    }
}

fn set_if_err(slot: &mut Result<(), E>) {
    if slot.is_err() {
        *slot = Err(E::NotFound);
    }
}

fn overwrite_marked_ok(slot: &mut Result<E, u8>) {
    if slot.is_ok() {
        *slot = Err(0);
    }
}

fn set_after_a_write(s: &mut Slot, e: E) -> Result<(), E> {
    if s.err.is_none() {
        s.err = None;
        s.err = Some(e);
        Ok(())
    } else {
        Err(e)
    }
}

fn set_if_let_none(s: &mut Slot, e: E) -> Result<(), E> {
    if let None = &s.err {
        s.err = Some(e);
        Ok(())
    } else {
        Err(e)
    }
}

fn first_error(a: Result<u8, E>) -> Option<E> {
    match a {
        Err(e) => Some(e),
        Ok(_) => None,
    }
}

fn tuple_proved_none(a: Result<u8, E>, flag: bool, n: u32) -> Result<(), E> {
    let mut due = first_error(a);
    if let (None, false) = (&due, flag)
        && n > 1
    {
        due = Some(E::Other(4));
    }
    match due {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn tuple_proved_some(a: Result<u8, E>, flag: bool) -> Result<(), E> {
    let mut due = first_error(a);
    if let (Some(_), false) = (&due, flag) {
        due = Some(E::Other(4));
    }
    match due {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

fn tuple_written_between(a: Result<u8, E>, flag: bool) -> Result<(), E> {
    let mut due = first_error(a);
    if let (None, false) = (&due, flag) {
        due = Some(E::Other(5));
        due = Some(E::Other(4));
    }
    match due {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

pub struct Noisy {
    pub n: u32,
}

impl Drop for Noisy {
    fn drop(&mut self) {}
}

#[blaze::must_handle]
pub enum Fault {
    Loud(Noisy),
    Code(u32),
}

pub fn fault_of(e: E) -> Fault {
    match e {
        E::NotFound => Fault::Code(0),
        E::Other(n) => Fault::Code(n),
    }
}

#[blaze::consumes]
pub fn ignored(f: Fault) {
    let _ = f;
}

pub struct Inner {
    pub fault: Option<Fault>,
}

pub struct Keeper {
    pub fault: Option<Fault>,
    pub inner: Inner,
    pub slots: [Option<Fault>; 2],
}

pub fn reset(k: &mut Keeper) {
    if let Some(f) = k.fault.take() {
        ignored(f);
    }
}

fn keep_field(k: &mut Keeper, error: E) {
    match k.fault {
        None => k.fault = Some(fault_of(error)),
        Some(_) => ignored(fault_of(error)),
    }
}

fn keep_nested_field(k: &mut Keeper, error: E) {
    match k.inner.fault {
        None => k.inner.fault = Some(fault_of(error)),
        Some(_) => ignored(fault_of(error)),
    }
}

fn keep_in_closure(a: E, b: E) -> Option<Fault> {
    let mut first: Option<Fault> = None;
    let mut keep = |e: E| match first {
        None => first = Some(fault_of(e)),
        Some(_) => ignored(fault_of(e)),
    };
    keep(a);
    keep(b);
    first
}

fn keep_indexed(k: &mut Keeper, i: usize, error: E) {
    match k.slots[i] {
        None => k.slots[i] = Some(fault_of(error)),
        Some(_) => ignored(fault_of(error)),
    }
}

fn keep_wrong_arm(k: &mut Keeper, error: E) {
    match k.fault {
        None => ignored(fault_of(error)),
        Some(_) => k.fault = Some(fault_of(error)),
    }
}

fn keep_call_between(k: &mut Keeper, error: E) {
    match k.fault {
        None => {
            reset(k);
            k.fault = Some(fault_of(error));
        }
        Some(_) => ignored(fault_of(error)),
    }
}

fn const_block_consumes() -> u32 {
    const {
        let t = Txn { id: 3 };
        let Txn { id } = t;
        id
    }
}

fn const_block_drops() -> u32 {
    const {
        let _t = Txn { id: 3 };
        0
    }
}

fn const_block_value_marked() {
    let t = const { Txn { id: 3 } };
    t.commit();
}

fn const_block_plain_beside() {
    let t = Txn::open();
    let n = const { 2u32 + 3 };
    let _ = n;
    t.commit();
}

fn const_block_super_let() -> &'static u32 {
    const {
        super let x = 7u32;
        &x
    }
}

pub enum Slots {
    A { t: Txn, n: u8 },
    B { t: Txn, n: u8 },
    C { t: Txn, n: u8 },
    D { n: u8 },
}

fn or_moves_two(s: Slots) {
    match s {
        Slots::A { t, .. } | Slots::B { t, .. } => t.commit(),
        Slots::C { t, .. } => t.commit(),
        Slots::D { .. } => {}
    }
}

fn or_moves_three(s: Slots) {
    match s {
        Slots::A { t, .. } | Slots::B { t, .. } | Slots::C { t, .. } => t.commit(),
        Slots::D { .. } => {}
    }
}

fn or_moves_one_left(s: Slots) {
    match s {
        Slots::A { t, .. } => t.commit(),
        Slots::B { .. } => {}
        Slots::C { t, .. } => t.commit(),
        Slots::D { .. } => {}
    }
}

fn or_moves_alt_left(s: Slots) {
    match s {
        Slots::A { t, .. } | Slots::C { t, .. } => t.commit(),
        Slots::B { .. } | Slots::D { .. } => {}
    }
}

fn main() {}
"#;

/// Each finding's code, the refusal, and each finding's text.
type Verdict = (Vec<&'static str>, Option<BorrowRefused>, Vec<&'static str>);

fn verdicts(names_wanted: &[&str]) -> Vec<(String, Verdict)> {
    verdicts_in(SOURCE, names_wanted, true).into_iter().map(|(n, v, _)| (n, v)).collect()
}

/// A marked type with a `Copy` impl (linear.md rule 9): refused at the impl's head (heads.rs
/// `impl_`). `uses_copy_marked` names it; CONTROL `uses_moved_marked` names the same shape of
/// type without the impl, in the same crate (the refusal is the impl's, not the crate's).
const COPY_SOURCE: &str = r#"
#[blaze::must_handle]
pub enum CopyErr {
    A,
}

impl Clone for CopyErr {
    fn clone(&self) -> CopyErr {
        *self
    }
}

impl Copy for CopyErr {}

#[blaze::must_handle]
pub enum MovedErr {
    A,
}

fn uses_copy_marked() -> Result<(), CopyErr> {
    return Err(CopyErr::A);
}

fn uses_moved_marked() -> Result<(), MovedErr> {
    return Err(MovedErr::A);
}

fn main() {}
"#;

/// Each named body of `source` checked: its verdict, and everything said of it (its types'
/// outcome, its findings, its refusal) as one text. `clean_types`: assert the types are clean.
fn verdicts_in(source: &'static str, names_wanted: &[&str], clean_types: bool) -> Vec<(String, Verdict, String)> {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME");
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
    let root = "/linear/src/main.rs";
    let files = [(root.to_owned(), source.to_owned())];
    let user = UserCrate {
        name: "linear",
        dir: "/linear/",
        root,
        files: &files,
        edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"),
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: source }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let mut out = Vec::new();
    let mut world = match ProjectWorld::new(&names, &frame, &sources, alloc) {
        Ok(w) => w,
        // A head refused while the world is made (a case that is not `clean_types`): said for
        // each body asked.
        Err(e) if !clean_types => {
            for &name in names_wanted {
                out.push((name.to_owned(), (Vec::new(), None, Vec::new()), std::format!("{e:?}")));
            }
            return out;
        }
        Err(e) => panic!("body checker: {e:?}"),
    };
    for &name in names_wanted {
        let key = crate::must_some(names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key)), "fixture body");
        let (types, borrows) = world.check_borrows(BodyRef::Free(key), alloc);
        if clean_types {
            assert!(types.is_clean(), "{name}'s types: {types:?}");
        }
        let codes: Vec<&'static str> = borrows.findings.iter().map(|d| d.code).collect();
        let refused_said = borrows.refused.as_ref().map(|r| std::format!("{r}"));
        std::println!("{name}: codes {codes:?}, refused {refused_said:?}");
        let texts: Vec<&'static str> = borrows.findings.iter().map(|d| d.text).collect();
        let said = std::format!("{types:?} {codes:?} {texts:?} {refused_said:?}");
        out.push((name.to_owned(), (codes, borrows.refused, texts), said));
    }
    out
}

/// The borrow check's dump (`check_borrows_shown`) of body `name` of [`SOURCE`].
fn shown_for(name: &str) -> String {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME");
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
    let root = "/linear/src/main.rs";
    let files = [(root.to_owned(), SOURCE.to_owned())];
    let user = UserCrate {
        name: "linear",
        dir: "/linear/",
        root,
        files: &files,
        edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"),
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "body checker");
    let key = crate::must_some(names.items(0).find_map(|(key, _, _)| (names.item_text(key)?.name == Some(name)).then_some(key)), "fixture body");
    let mut shown = String::new();
    let (types, _) = world.check_borrows_shown(BodyRef::Free(key), &mut shown, alloc);
    assert!(types.is_clean(), "{name}'s types: {types:?}");
    shown
}

/// The dump of the marked types a body reaches and the types that hold one (borrow_linear.rs
/// `show_marked`, through `check_borrows_shown`): `into_struct` reaches `Txn` (marked linear)
/// and `Wrap` (unmarked, holding `L` through its field 0, of type `Txn`).
#[test]
fn the_marks_dump_names_marked_and_holding_types() {
    let shown = shown_for("into_struct");
    std::println!("{shown}");
    assert!(shown.contains("linear marks of the types the body reaches"), "the dump's head: {shown}");
    let line = |needle: &str| shown.lines().find(|l| l.contains("marked ") && l.contains(needle)).map(str::to_owned);
    let txn = crate::must_some(line("Txn:"), "a line for `Txn`");
    assert!(txn.contains("mark linear"), "`Txn` is marked linear: {txn}");
    let wrap = crate::must_some(line("Wrap:"), "a line for `Wrap`");
    assert!(wrap.contains("mark -") && wrap.contains("holds L"), "`Wrap` holds a linear value: {wrap}");
    assert!(wrap.contains("via v0.f0 L") && wrap.contains("Txn"), "`Wrap` holds it through field 0, a `Txn`: {wrap}");
}

fn of<'r>(rows: &'r [(String, Verdict)], n: &str) -> &'r Verdict {
    &crate::must_some(rows.iter().find(|r| r.0 == n), "checked above").1
}

fn accepted(rows: &[(String, Verdict)], n: &str) {
    let (codes, refused, texts) = of(rows, n);
    assert!(
        !codes.contains(&"linear") && !codes.contains(&"must_handle") && refused.is_none(),
        "ACCEPTED `{n}`: no linearity finding and checked to its end: {codes:?} {refused:?} {texts:?}"
    );
}

fn refused_by(rows: &[(String, Verdict)], n: &str, code: &str) {
    let (codes, refused, _) = of(rows, n);
    assert!(codes.contains(&code), "REFUSED `{n}`: a `{code}` finding: {codes:?} {refused:?}");
}

/// A finding whose text says `says`, and checked to its end.
fn found_saying(rows: &[(String, Verdict)], n: &str, says: &str) {
    let (codes, refused, texts) = of(rows, n);
    assert!(texts.iter().any(|t| t.contains(says)), "`{n}`: a finding saying {says:?}: {codes:?} {texts:?}");
    assert!(refused.is_none(), "`{n}`: checked to its end, not refused: {refused:?}");
}

#[test]
fn linear_values_are_consumed_or_returned() {
    let rows = verdicts(&[
        "scope_end",
        "consumes",
        "into_struct",
        "into_struct_returned",
        "returned",
        "q_edge",
        "q_consumed_first",
        "overwrite",
        "reassign_after_consume",
        "forget",
        "drop_with_one",
        "drop_with_two",
        "drop_with_none",
        "drop_with_explicit",
        "drop_with_q_edge",
        "drop_with_early_return",
        "drop_with_overwrite",
        "drop_with_cond_move",
        "drop_with_ref_param",
        "drop_with_mut_ref_param",
        "drop_with_blocked_by_borrow",
        "drop_with_uninitialized",
        "drop_with_mut_one",
        "drop_with_mut_blocked_by_shared",
        "drop_with_mut_from_shared_ref",
    ]);
    for n in [
        "consumes",
        "into_struct_returned",
        "returned",
        "q_consumed_first",
        "reassign_after_consume",
        "drop_with_one",
        "drop_with_explicit",
        "drop_with_q_edge",
        "drop_with_early_return",
        "drop_with_overwrite",
        "drop_with_cond_move",
        "drop_with_ref_param",
        "drop_with_mut_ref_param",
        "drop_with_mut_one",
    ] {
        accepted(&rows, n);
    }
    for n in [
        "scope_end",
        "into_struct",
        "q_edge",
        "overwrite",
        "forget",
        "drop_with_two",
        "drop_with_none",
        "drop_with_blocked_by_borrow",
        "drop_with_uninitialized",
        "drop_with_mut_blocked_by_shared",
        "drop_with_mut_from_shared_ref",
    ] {
        refused_by(&rows, n, "linear");
    }
    found_saying(&rows, "drop_with_none", "missing");
    found_saying(&rows, "drop_with_two", "ambiguous");
    found_saying(&rows, "drop_with_blocked_by_borrow", "blocked by an active borrow");
    found_saying(&rows, "drop_with_uninitialized", "uninitialized");
    found_saying(&rows, "drop_with_mut_blocked_by_shared", "blocked by an active borrow");
    found_saying(&rows, "drop_with_mut_from_shared_ref", "missing");
}

#[test]
fn must_handle_errors_are_matched_or_passed_up() {
    let rows = verdicts(&["let_discard", "ok_discard", "match_variants", "question"]);
    for n in ["match_variants", "question"] {
        accepted(&rows, n);
    }
    for n in ["let_discard", "ok_discard"] {
        refused_by(&rows, n, "must_handle");
    }
}

/// A switch edge proves its whole pattern (linear.rs `Pass::narrow`): each accepted case beside
/// the control where one subpattern became `_` (the error the `_` drops is the finding).
#[test]
fn patterns_narrow_by_their_whole_shape() {
    let rows = verdicts(&[
        "nested_variants",
        "nested_wild",
        "or_variants",
        "or_binding",
        "or_binding_wild",
        "tuple_variants",
        "tuple_wild",
        "let_else_nested",
        "let_else_wild",
    ]);
    for n in ["nested_variants", "or_variants", "or_binding", "tuple_variants", "let_else_nested"] {
        accepted(&rows, n);
    }
    for n in ["nested_wild", "or_binding_wild", "tuple_wild", "let_else_wild"] {
        refused_by(&rows, n, "must_handle");
    }
}

/// An or-pattern that moves a linear field out of each alternative (pattern_forms.rs
/// `or_alternatives`: one block an alternative, edge `i` proving alternative `i` in linear.rs
/// `Pass::new`) leaves nothing behind: two and three alternatives are clean. Controls: an arm
/// `{ .. }` over a variant that holds a `Txn` leaves it in the scrutinee, a finding at the
/// scrutinee's scope end (the function body), whether the arm is alone or an or-pattern.
/// (bgit machine.rs `on_cancel`, reported as this shape, is that control: its
/// `State::ClosingFileOnCancel { .. } => CancelAction::Abandon` leaves the `Lock` in `state`,
/// found at the body's `{`.)
#[test]
fn an_or_pattern_moves_out_of_each_alternative() {
    let rows = verdicts(&["or_moves_two", "or_moves_three", "or_moves_one_left", "or_moves_alt_left"]);
    for n in ["or_moves_two", "or_moves_three"] {
        accepted(&rows, n);
    }
    for n in ["or_moves_one_left", "or_moves_alt_left"] {
        refused_by(&rows, n, "linear");
    }
}

/// An `async fn`'s root block is checked as a flow (linear.rs, rule 5): a must-handle error
/// passed up across an `.await` is fine, one dropped is not; a linear value consumed before the
/// `.await` is fine, one live across it is not (`t.commit();` moved below the `.await` flips
/// it). A nested `async` block is checked as its own flow (`in_async_block`: its dropped error
/// is a `must_handle` finding).
#[test]
fn async_bodies_are_checked_as_flows() {
    let rows = verdicts(&["async_handled", "async_dropped", "async_consumed_first", "async_across_await", "in_async_block"]);
    for n in ["async_handled", "async_consumed_first"] {
        accepted(&rows, n);
    }
    refused_by(&rows, "async_dropped", "must_handle");
    refused_by(&rows, "async_across_await", "linear");
    refused_by(&rows, "in_async_block", "must_handle");
    let (_, refused, texts) = of(&rows, "in_async_block");
    assert!(texts.iter().all(|t| !t.contains("`async` closure")), "`in_async_block`: found in the block's own flow, not refused by kind: {texts:?}");
    assert!(refused.is_none(), "`in_async_block`: checked to its end: {refused:?}");
}

/// A1 (linear.rs "Async blocks nested in a body"): a nested `async` block is its own flow, its
/// captures live on entry, its future holding what its by-value captures hold. Accepted:
/// `async_block_consumes_capture` (the capture consumed before the `.await`, the future handed
/// on) and `async_block_error_passed_up` (`?` and an `.await` in the block). CONTROLS, `linear`
/// findings: `async_block_future_dropped` (a future holding a linear capture dropped unrun),
/// `async_block_capture_unconsumed` (the block never consumes its capture) and
/// `async_block_held_across_await` (rule 5 inside the block). Before this, all five were
/// `InAsyncBlock` refusals by kind.
#[test]
fn a_nested_async_block_is_checked_as_its_own_flow() {
    let rows = verdicts(&[
        "async_block_consumes_capture",
        "async_block_error_passed_up",
        "async_block_future_dropped",
        "async_block_capture_unconsumed",
        "async_block_held_across_await",
    ]);
    for n in ["async_block_consumes_capture", "async_block_error_passed_up"] {
        accepted(&rows, n);
    }
    for n in ["async_block_future_dropped", "async_block_capture_unconsumed", "async_block_held_across_await"] {
        refused_by(&rows, n, "linear");
    }
}

/// A value moved out of a row with no rows under it (`r?`'s `Continue` field, a `match` arm's
/// binding) into a temporary a tuple pattern splits: each part the pattern covers is that
/// part's row to carry, so once every linear part is consumed the temporary holds nothing
/// (linear.rs `Pass::write_from`; blaze-cli peer.rs `run`'s `let (listener, tcp_port,
/// first_conn) = open_listener(..)?` and `let (udp, joined) = match open_udp(..) { .. }`,
/// check-13). `split_question` and `split_match` are accepted; CONTROL `split_one_left`
/// (rule 23: `b.commit();` removed) is refused, the second `Txn` dropped at its scope's end.
#[test]
fn a_split_temporary_holds_only_what_its_rows_do() {
    let rows = verdicts(&["split_question", "split_match", "split_one_left"]);
    for n in ["split_question", "split_match"] {
        accepted(&rows, n);
    }
    refused_by(&rows, "split_one_left", "linear");
}

#[test]
fn a_program_with_no_mark_is_unchanged() {
    let rows = verdicts(&["plain"]);
    let (codes, refused, _) = of(&rows, "plain");
    assert!(codes.is_empty() && refused.is_none(), "`plain`: no finding, not refused: {codes:?} {refused:?}");
}

/// An ADT reached only behind a reference (`*s` of `s.n` with `s: &Store`, `*k` of `k.0`, two
/// derefs `h.store.n`, core's `Option` behind `&Option<u32>`) is made by the summaries where it
/// can be, but a row behind a reference must not ask it (one that cannot be made has no
/// answer): before linear.rs `Pass::is_struct` returned
/// `false` for a row behind a reference, laying out the masks of `*s`'s field rows asked
/// `Store`, and every such body naming a marked type was "borrows not checked:
/// [Unmade/NoRow] .. an ADT the linearity check reads" (250 bodies of blaze's own tree,
/// check-13). Since 2026-11-28 `Store` and `Id` are made behind the reference too (D3), so the
/// `if self.deref[p.index()]` guard's control is a pointee the store cannot make (with the guard
/// removed, a `LinearUngathered` refusal naming it). Controls:
/// `field_owned` (the same body with `Store` owned: gathered, accepted before and after);
/// `field_behind_ref_dropped` (the shape still checked to its end: its dropped error is a
/// finding); `error_written_behind_ref` (a write behind a reference still asks its pointee,
/// gathered from the written value's type: a `must_handle` finding, not a refusal).
#[test]
fn adts_behind_references_are_not_asked() {
    let rows = verdicts(&[
        "field_behind_ref",
        "field_owned",
        "field_behind_ref_dropped",
        "tuple_field_behind_ref",
        "field_behind_two_refs",
        "library_adt_behind_ref",
        "write_behind_ref",
        "error_written_behind_ref",
    ]);
    for n in ["field_behind_ref", "field_owned", "tuple_field_behind_ref", "field_behind_two_refs", "library_adt_behind_ref", "write_behind_ref"] {
        accepted(&rows, n);
    }
    for n in ["field_behind_ref_dropped", "error_written_behind_ref"] {
        refused_by(&rows, n, "must_handle");
        let (_, refused, _) = of(&rows, n);
        assert!(refused.is_none(), "`{n}`: checked to its end, not refused: {refused:?}");
    }
}

/// An ADT asked past the gathering is refused by its path and where it was met (rule 19; the
/// notes elide `ItemKey(..)`, so the key alone named nothing).
#[test]
fn an_ungathered_adt_is_named_by_path() {
    use core::fmt::Write;
    use blaze_borrow::lower::linear::MetAt;
    use blaze_ladder::front2::borrows::Words;
    let mut path = Words::EMPTY;
    crate::must_ok(write!(path, "linear::Store (key 0102030405)"), "fits");
    let r = BorrowRefused::LinearUngathered { adt: blaze_typeck::ItemKey(7), path, at: MetAt::Range { lo: 3, hi: 9 } };
    let said = format!("{r}");
    assert!(said.starts_with("[LinearUngathered] `linear::Store (key 0102030405)` met at 3..9; "), "{said}");
    assert_eq!(r.range(), Some((3, 9)));
    let row = BorrowRefused::LinearUngathered { adt: blaze_typeck::ItemKey(7), path, at: MetAt::Row { local: 4 } };
    assert!(format!("{row}").contains("met laying out the rows of local 4"), "{row}");
    assert_eq!(row.range(), None);
}

/// D1, at the definition (linear.md rule 9): `impl Copy for CopyErr {}` of a must-handle type
/// is refused at the impl's head (heads.rs `impl_`), so `uses_copy_marked`, whose check asks
/// whether `CopyErr` is `Copy`, says that refusal. CONTROL `uses_moved_marked`: the same shape
/// with `MovedErr`, no `Copy` impl, in the same crate: accepted, and nothing of the refusal said
/// (it is the impl's, not the crate's). Removing `impl Copy for CopyErr {}` makes
/// `uses_copy_marked` accepted too. The body check's `CopyMarked` (linear.rs `check_prepared`)
/// is the backstop for a marked type whose head was not made before its `Copy` impl's.
#[test]
fn a_copy_impl_of_a_marked_type_is_refused_at_its_head() {
    let rows = verdicts_in(COPY_SOURCE, &["uses_copy_marked", "uses_moved_marked"], false);
    let said = |n: &str| crate::must_some(rows.iter().find(|r| r.0 == n), "checked above").2.clone();
    let refusal = "`Copy` on a `#[blaze::linear]` or `#[blaze::must_handle]` type";
    let copy = said("uses_copy_marked");
    assert!(copy.contains(refusal), "`uses_copy_marked`: the head's refusal said: {copy}");
    let moved = said("uses_moved_marked");
    assert!(!moved.contains(refusal), "`uses_moved_marked`: nothing of the refusal: {moved}");
    let (codes, refused, _) = &crate::must_some(rows.iter().find(|r| r.0 == "uses_moved_marked"), "checked above").1;
    assert!(!codes.contains(&"must_handle") && refused.is_none(), "`uses_moved_marked` accepted: {moved}");
}

/// D2: a failed arm `V(.., p, ..)` with one refutable field proves, under `V`, that the field is
/// not `p` (linear.rs `Pass::not_facts`), so the fall-through `_` holds only the variants no
/// arm above named: `fall_through_narrowed` (`Claimed::Mine`'s linear `Claim` handled in its
/// arm, the rest hold nothing) accepted / CONTROLS `fall_through_holds` (`Mine` reaches `_`: a
/// `linear` finding) and `fall_through_error` (a must-handle error reaching `_` is still
/// dropped there: `_` proves no variant of an error handled, only that it is not the ones above).
/// M1 (linear.md rule 4, "Library callees"): a library method that may drop a by-value marked
/// argument by a state the check does not follow is `Discarded`:
/// - `swallowed_by_get_or_insert` (the second error dropped when `first` is `Some`) / CONTROL
///   `kept_in_option` (`first = Some(e)`, then matched: accepted);
/// - `ok_or_eager` (`ok_or(E::Other(1))` drops the error when `Some`) / CONTROL `ok_or_lazy`
///   (`ok_or_else(|| ..)`: made only when needed, accepted);
/// - `inserted_over` (`Option::insert` drops the old value behind the `&mut`) / CONTROL
///   `replaced_over` (`replace` returns it: accepted).
///
/// And a marked value given to a call lent `&mut q` makes `q` hold what its type can:
/// `stored_through_mut_dropped` (`put(&mut slot, e)`, `slot` dropped at its scope's end: a
/// `must_handle` finding) / CONTROL `stored_through_mut_returned` (`slot` returned: accepted).
/// Removing the `lends` refill in linear.rs `Pass::step` makes the first accepted (the miss).
#[test]
fn a_library_method_that_may_drop_its_argument_is_a_discard() {
    let rows = verdicts(&[
        "swallowed_by_get_or_insert",
        "kept_in_option",
        "ok_or_eager",
        "ok_or_lazy",
        "transpose_returned",
        "transpose_dropped",
        "inserted_over",
        "replaced_over",
        "stored_through_mut_dropped",
        "stored_through_mut_returned",
    ]);
    for n in ["swallowed_by_get_or_insert", "ok_or_eager", "inserted_over", "replaced_over"] {
        found_saying(&rows, n, "may drop it without returning it");
        refused_by(&rows, n, "must_handle");
    }
    refused_by(&rows, "stored_through_mut_dropped", "must_handle");
    accepted(&rows, "transpose_returned");
    refused_by(&rows, "transpose_dropped", "must_handle");
    for n in ["kept_in_option", "ok_or_lazy", "stored_through_mut_returned"] {
        accepted(&rows, n);
    }
}

/// P1 (linear.md "Library callees", `DropsHeld`): `truncate` drops the receiver's ELEMENTS, its
/// type arguments, not the receiver: `truncated_plain_elements` (`Pile<u64>`, `Pile` itself
/// linear, the frame_vec.rs 2506 shape) is accepted / CONTROL `truncated_marked_elements`
/// (`Pile<E>`): a `must_handle` finding. Judging by the receiver's whole type flags both.
#[test]
fn truncate_is_judged_by_the_element_type() {
    let rows = verdicts(&["truncated_plain_elements", "truncated_marked_elements"]);
    accepted(&rows, "truncated_plain_elements");
    found_saying(&rows, "truncated_marked_elements", "may drop it without returning it");
    refused_by(&rows, "truncated_marked_elements", "must_handle");
}

/// P2 (linear.md "Library callees", the per-argument table): a method is charged only with the
/// parts it may drop. `finish_open` (`open.take().map_or((), |t| t.commit())`: the payload goes
/// to the closure, the requests_servers.rs 217/230 shape) and `ok_payload_kept` (`Result::ok`
/// drops only the `Err`) are accepted / CONTROLS `map_or_default_marked` (`map_or`'s default
/// holds a linear value, dropped when `Some`) and `err_payload_dropped` (`Result::err` drops a
/// linear `Ok`): `linear` findings.
#[test]
fn a_library_method_is_charged_per_argument() {
    let rows = verdicts(&["finish_open", "ok_payload_kept", "map_or_default_marked", "err_payload_dropped"]);
    accepted(&rows, "finish_open");
    accepted(&rows, "ok_payload_kept");
    for n in ["map_or_default_marked", "err_payload_dropped"] {
        found_saying(&rows, n, "may drop it without returning it");
        refused_by(&rows, n, "linear");
    }
}

/// P5 (round 6): the "keep the first" form, `match k.fault { None => k.fault =
/// Some(fault_of(error)), Some(_) => ignored(..) }`, with a payload that needs dropping
/// (`Fault::Loud(Noisy)`). Two things re-opened the proof before the write: the call
/// `fault_of(error)` (every call re-opened every row behind a reference) and the `Drop` the
/// assignment runs on its left side first (lib.rs `AssignDone`). Now a call or drop re-opens
/// only rows it may reach (linear.rs `Pass::reopen_reached`: a row through `&mut`s only, from
/// a local the code is not given a way to, stays proved), and a dropped place holds nothing.
/// Accepted: `keep_field` (a field of `*k`), `keep_nested_field` (`k.inner.fault`) and
/// `keep_in_closure` (a captured `Option` in an `FnMut` closure, the engine_start.rs 788 shape).
/// FINDINGS (`must_handle`): `keep_indexed` (`k.slots[i]`: no proof through an index, whose row
/// stands for every element), `keep_wrong_arm` (the write in the `Some(_)` arm) and
/// `keep_call_between` (`reset(k)` between, given a way to `*k`).
#[test]
fn a_kept_first_fault_behind_a_reference_is_no_overwrite() {
    let rows = verdicts(&["keep_field", "keep_nested_field", "keep_in_closure", "keep_indexed", "keep_wrong_arm", "keep_call_between"]);
    for n in ["keep_field", "keep_nested_field", "keep_in_closure"] {
        accepted(&rows, n);
    }
    for n in ["keep_indexed", "keep_wrong_arm", "keep_call_between"] {
        refused_by(&rows, n, "must_handle");
    }
}

/// Round 5: an inline const block is its own flow for the linearity check too (linear.rs
/// `Of::ConstBlock`, blaze-borrow const_block.rs `lower_const_block_linear`), and its value
/// in the owner is a constant (`FromConst`, as a `const` item's read). Accepted:
/// `const_block_consumes` (a linear local destructured inside the block) and
/// `const_block_plain_beside` (a plain const block in a body with a linear value). CONTROLS:
/// `const_block_drops` (a linear local dropped at the block's end: `linear`, found in the
/// block's flow, before this not looked at) and `const_block_value_marked` (the block's value is
/// linear: `FromConst`, whatever the owner does with it). `const_block_super_let`: a `super let`
/// in the block's own statements (blaze-borrow super_let.rs `block_of_stmt` now finds a
/// const block; its binding `'static`, in no scope), borrowed by the `'static` result: clean,
/// not refused `Malformed`.
#[test]
fn a_const_block_is_checked_as_its_own_flow() {
    let rows = verdicts(&["const_block_consumes", "const_block_plain_beside", "const_block_drops", "const_block_value_marked", "const_block_super_let"]);
    accepted(&rows, "const_block_consumes");
    accepted(&rows, "const_block_plain_beside");
    found_saying(&rows, "const_block_drops", "");
    refused_by(&rows, "const_block_drops", "linear");
    refused_by(&rows, "const_block_value_marked", "linear");
    found_saying(&rows, "const_block_value_marked", "`const`");
    let (codes, refused, _) = of(&rows, "const_block_super_let");
    assert!(codes.is_empty() && refused.is_none(), "`const_block_super_let`: clean, not refused: {codes:?} {refused:?}");
}

/// P4 (linear.rs `OPEN`, `Pass::refs`, `Callee::Discriminates`): a place proved `None` is
/// written without an overwrite. Accepted: `set_if_none` (`if s.err.is_none() { s.err =
/// Some(e) }` behind `&mut`, the engine_body_record.rs 524/544 shape), `set_if_not_some` (`!`),
/// `set_if_let_none` (`if let None = &s.err`), `tuple_proved_none` (`if let (None, false) =
/// (&due, flag) && n > 1 { due = Some(..) }`, the test_run.rs 875 shape). CONTROLS, each a
/// `must_handle` finding: `set_if_some` and `tuple_proved_some` (`Some` proved), and
/// `set_after_a_write` and `tuple_written_between` (a write to the place between the test and
/// the assignment).
#[test]
fn a_place_proved_none_is_written_without_an_overwrite() {
    let rows = verdicts(&[
        "set_if_none",
        "set_if_not_some",
        "set_if_let_none",
        "tuple_proved_none",
        "set_if_some",
        "set_if_ok",
        "set_if_err",
        "overwrite_marked_ok",
        "tuple_proved_some",
        "set_after_a_write",
        "tuple_written_between",
    ]);
    for n in ["set_if_none", "set_if_not_some", "set_if_let_none", "tuple_proved_none", "set_if_ok"] {
        accepted(&rows, n);
    }
    for n in ["set_if_some", "tuple_proved_some", "set_after_a_write", "tuple_written_between", "set_if_err", "overwrite_marked_ok"] {
        refused_by(&rows, n, "must_handle");
    }
}

/// M3: a must-handle value is live from its construction: `made_up_front` (`let fail =
/// E::Other(3);` before the `match`, dropped on the `Ok` exit) is a `must_handle` finding /
/// CONTROL `made_where_used` (the error made in the `Err` arm: accepted).
#[test]
fn a_constructed_error_is_live_from_its_construction() {
    let rows = verdicts(&["made_up_front", "made_where_used"]);
    refused_by(&rows, "made_up_front", "must_handle");
    accepted(&rows, "made_where_used");
}

/// F1/F2 (linear.md rule 5): an `.await`'s own result is made at the resumption, so it is not
/// live across its suspension (linear.rs `EdgeFact::Pending`: `Poll::Pending` holds nothing):
/// `awaited_then_returned` (`let result = fetch().await; result`), `awaited_as_tail`
/// (`fetch().await` as the tail) and `linear_awaited_consumed` (a linear value awaited, then
/// consumed) are accepted. CONTROLS: `awaited_then_dropped` (`let _ = fetch().await;`: the
/// result is tracked after the resumption, a `must_handle` finding); `async_across_await` (a
/// linear value made before an `.await` and consumed after it: `linear`) and
/// `async_consumed_first` (consumed before it: accepted), in `async_bodies_are_checked_as_flows`.
/// Removing the `Pending` facts makes the three accepted cases `Dropped` at their `.await`.
#[test]
fn an_awaited_result_is_made_at_the_resumption() {
    let rows = verdicts(&["awaited_then_returned", "awaited_as_tail", "linear_awaited_consumed", "awaited_then_dropped"]);
    for n in ["awaited_then_returned", "awaited_as_tail", "linear_awaited_consumed"] {
        accepted(&rows, n);
    }
    refused_by(&rows, "awaited_then_dropped", "must_handle");
}

#[test]
fn a_fall_through_arm_holds_only_what_is_left() {
    let rows = verdicts(&["fall_through_narrowed", "fall_through_holds", "fall_through_error"]);
    accepted(&rows, "fall_through_narrowed");
    refused_by(&rows, "fall_through_holds", "linear");
    refused_by(&rows, "fall_through_error", "must_handle");
}

/// D3: `r.n()` with `n(self)` copies `*r` (a `Copy` ADT reached only behind `&`) into an owned
/// temporary, whose row asks `Rk`: borrow_linear.rs `summaries` makes the ADTs behind
/// references too (they refuse nothing until asked). `copied_from_behind_ref` accepted (was
/// `LinearUngathered` naming `linear::Rk`; removing the "behind a reference" pass of
/// `summaries` brings that back) / CONTROLS `copied_owned` (owned: gathered before and after)
/// and `copied_from_behind_ref_dropped` (the same shape still checked to its end: its dropped
/// error is a finding, not a refusal).
#[test]
fn a_copy_out_from_behind_a_reference_is_gathered() {
    let rows = verdicts(&["copied_from_behind_ref", "copied_owned", "copied_from_behind_ref_dropped"]);
    accepted(&rows, "copied_from_behind_ref");
    accepted(&rows, "copied_owned");
    found_saying(&rows, "copied_from_behind_ref_dropped", "a must-handle error is dropped here");
}

#[test]
fn generic_instantiation_needs_marked_params() {
    let rows = verdicts(&["unmarked_generic", "marked_generic", "bad_linear_param"]);
    accepted(&rows, "marked_generic");
    found_saying(&rows, "unmarked_generic", "may drop it without returning it");
    refused_by(&rows, "unmarked_generic", "linear");
    refused_by(&rows, "bad_linear_param", "linear");
}

/// Data-driven `#[blaze::linear]` on `Option` and `Result` type parameters with zero hand-kept
/// allow-tables: methods in `impl<#[blaze::linear] T>` / `impl<#[blaze::linear] T, #[blaze::linear] E>`
/// accept linear payloads, while unmarked generic parameters are refused as `GenericSink`.
#[test]
fn option_and_result_linear_type_params_with_zero_allow_tables() {
    let rows = verdicts(&[
        "finish_open",
        "option_and_then_linear",
        "ok_payload_kept",
        "result_map_err_linear",
        "result_unwrap_or_else_linear",
        "ok_or_eager",
        "inserted_over",
        "err_payload_dropped",
    ]);
    for n in ["finish_open", "option_and_then_linear", "ok_payload_kept", "result_map_err_linear", "result_unwrap_or_else_linear"] {
        accepted(&rows, n);
    }
    for n in ["ok_or_eager", "inserted_over"] {
        found_saying(&rows, n, "may drop it without returning it");
        refused_by(&rows, n, "must_handle");
    }
    found_saying(&rows, "err_payload_dropped", "may drop it without returning it");
    refused_by(&rows, "err_payload_dropped", "linear");
}

const CONSUMES_SELF_SOURCE: &str = r#"
#[blaze::linear]
pub struct Handle {
    fd: u32,
}

impl Handle {
    pub fn open() -> Handle {
        Handle { fd: 1 }
    }

    pub fn close(#[blaze::consumes] self) {}

    pub fn close_drops_other(#[blaze::consumes] self, _other: Handle) {}
}

fn close_caller() {
    let h = Handle::open();
    h.close();
}

fn sink_param(#[blaze::consumes] _h: Handle) {}

fn sink_param_drops_other(#[blaze::consumes] _a: Handle, _b: Handle) {}

fn main() {}
"#;

/// Parameter-level `#[blaze::consumes]` on `self` (and ordinary parameters): only the marked
/// parameter is exempted from being consumed in the body, while any other linear parameter is
/// still required to be consumed.
#[test]
fn consumes_attribute_on_self_and_value_params() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME");
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
    let root = "/linear/src/main.rs";
    let files = [(root.to_owned(), CONSUMES_SELF_SOURCE.to_owned())];
    let user = UserCrate {
        name: "linear",
        dir: "/linear/",
        root,
        files: &files,
        edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"),
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: CONSUMES_SELF_SOURCE }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "body checker");

    let Some(impl_key) = names
        .items(0)
        .find_map(|(key, _, _)| {
            let item = names.item_text(key)?;
            (item.name.is_none() && item.text.contains("impl Handle")).then_some(key)
        })
    else { panic!("impl Handle") };

    let (close_types, close_borrows) = world.check_borrows(
        BodyRef::Member { container: impl_key, is_trait: false, kind: MemberKind::Fn, name: "close" },
        alloc,
    );
    assert!(close_types.is_clean(), "Handle::close types: {close_types:?}");
    assert!(close_borrows.findings.is_empty() && close_borrows.refused.is_none(), "Handle::close should be clean: {close_borrows:?}");

    let (other_types, other_borrows) = world.check_borrows(
        BodyRef::Member { container: impl_key, is_trait: false, kind: MemberKind::Fn, name: "close_drops_other" },
        alloc,
    );
    assert!(other_types.is_clean(), "Handle::close_drops_other types: {other_types:?}");
    assert!(
        other_borrows.findings.iter().any(|d| d.code == "linear"),
        "Handle::close_drops_other must refuse dropping `_other`: {other_borrows:?}"
    );

    let rows = verdicts_in(CONSUMES_SELF_SOURCE, &["close_caller", "sink_param", "sink_param_drops_other"], true);
    let rows: Vec<(String, Verdict)> = rows.into_iter().map(|(n, v, _)| (n, v)).collect();
    accepted(&rows, "close_caller");
    accepted(&rows, "sink_param");
    refused_by(&rows, "sink_param_drops_other", "linear");
}

/// Match-arm partial destructuring `{ .. }` reports the exact `{ .. }` pattern span instead of
/// the enclosing function body `{`.
#[test]
fn match_arm_rest_pattern_reports_exact_span() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME");
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
    let root = "/linear/src/main.rs";
    let files = [(root.to_owned(), SOURCE.to_owned())];
    let user = UserCrate {
        name: "linear",
        dir: "/linear/",
        root,
        files: &files,
        edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"),
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: SOURCE }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "body checker");

    for fn_name in ["or_moves_one_left", "or_moves_alt_left"] {
        let Some(key) = names
            .items(0)
            .find_map(|(k, _, _)| (names.item_text(k)?.name == Some(fn_name)).then_some(k))
        else { panic!("fixture body") };
        let item_text = crate::must_some(names.item_text(key), "item text").text;
        let (types, borrows) = world.check_borrows(BodyRef::Free(key), alloc);
        assert!(types.is_clean(), "{fn_name} types: {types:?}");
        let finding = borrows
            .findings
            .iter()
            .find(|d| d.code == "linear")
            .unwrap_or_else(|| panic!("{fn_name}: expected linear finding, got {borrows:?}"));
        let slice = item_text
            .get(crate::must_ok(usize::try_from(finding.start), "source offset")..crate::must_ok(usize::try_from(finding.end), "source offset"))
            .unwrap_or_else(|| panic!("{fn_name}: span {}..{} out of bounds for `{item_text}`", finding.start, finding.end));
        assert!(
            slice.contains("Slots::B") && slice.contains(".."),
            "{fn_name}: expected finding span to point at `Slots::B {{ .. }}`, got `{slice}` ({}..{})",
            finding.start,
            finding.end
        );
    }
}

const EFFECTS_AND_COARSE_KEY_SOURCE: &str = r#"
static mut COUNTER: u32 = 0;

#[blaze::pure]
fn pure_add(a: u32, b: u32) -> u32 {
    a + b
}

#[blaze::pure]
fn pure_mut_ref(x: &mut u32) {
    *x = 1;
}

#[blaze::pure]
fn pure_touches_static_mut() {
    unsafe {
        *(&raw mut COUNTER) = 1;
    }
}

fn bump_counter() {
    unsafe {
        *(&raw mut COUNTER) = 2;
    }
}

#[blaze::pure]
fn pure_calls_impure() {
    bump_counter();
}

#[blaze::noalloc]
fn clean_noalloc(x: u32) -> u32 {
    x + 1
}

#[blaze::pure]
fn pure_calls_materializable_noalloc(x: u32) -> u32 {
    clean_noalloc(x)
}

#[blaze::noalloc]
fn broken_noalloc() {
    let _bad: u32 = "not a u32";
}

fn broken_unmarked() {
    let _bad: u32 = "not a u32";
}

#[blaze::noalloc]
fn noalloc_calls_broken_noalloc() {
    broken_noalloc();
}

#[blaze::pure]
fn pure_calls_broken_noalloc() {
    broken_noalloc();
}

#[blaze::noalloc]
fn noalloc_calls_broken_unmarked() {
    broken_unmarked();
}

#[blaze::coarse_key]
pub struct WholeCrate {
    pub id: u32,
}

pub struct ItemId(pub u32);

#[blaze::item_query]
fn query_with_coarse_key(c: &WholeCrate) -> u32 {
    c.id
}

#[blaze::item_query]
fn query_with_item_key(id: ItemId) -> u32 {
    id.0
}

fn main() {}
"#;

/// End-to-end verification of `#[blaze::pure]` (`effects_driver::check_body_effects` wired in
/// `project.rs`) and `#[blaze::coarse_key]` + `#[blaze::item_query]` (`coarse-key-in-item-query`).
#[test]
fn pure_effects_and_coarse_key_item_query_end_to_end() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let home = crate::must_ok(std::env::var("HOME"), "HOME");
    let tc = crate::must_ok(Toolchain::open(&mut DirShelf::new(format!("{home}/{}", blaze_paths::home::TOOLCHAIN))), "installed toolchain");
    let root = "/linear/src/main.rs";
    let files = [(root.to_owned(), EFFECTS_AND_COARSE_KEY_SOURCE.to_owned())];
    let user = UserCrate {
        name: "linear",
        dir: "/linear/",
        root,
        files: &files,
        edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "Rust 2024"),
        panic: blaze_build::Panic::Unwind,
    };
    let inputs = crate::must_ok(Inputs::new(&user, &tc), "fixture inputs");
    let crates = inputs.crates();
    let names = crate::must_ok(inputs.resolve(&crates, blaze_own::testing::bump()), "fixture names");
    let sources = [SourceFile { path: "src/main.rs", text: EFFECTS_AND_COARSE_KEY_SOURCE }];
    let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "checker frame");
    let mut world = crate::must_ok(ProjectWorld::new(&names, &frame, &sources, alloc), "body checker");

    let check = |world: &mut ProjectWorld<'_>, name: &str| {
        let key = names
            .items(0)
            .find_map(|(k, _, _)| (names.item_text(k)?.name == Some(name)).then_some(k))
            .unwrap_or_else(|| panic!("missing fixture fn `{name}`"));
        world.check(BodyRef::Free(key), alloc)
    };

    let v_add = check(&mut world, "pure_add");
    assert!(v_add.is_clean(), "pure_add should be clean: {v_add:?}");

    let v_mut = check(&mut world, "pure_mut_ref");
    assert!(v_mut.is_clean(), "pure_mut_ref should be clean: {v_mut:?}");

    let v_static = check(&mut world, "pure_touches_static_mut");
    assert!(
        v_static.diagnostics.iter().any(|d| d.code == "effect" && d.text.contains("state")),
        "pure_touches_static_mut must emit an `effect` diagnostic naming `state`: {v_static:?}"
    );

    let v_trans = check(&mut world, "pure_calls_impure");
    assert!(
        v_trans.diagnostics.iter().any(|d| d.code == "effect" && d.text.contains("state")),
        "pure_calls_impure must emit a transitive `effect` diagnostic naming `state`: {v_trans:?}"
    );

    let v_mat_noalloc = check(&mut world, "pure_calls_materializable_noalloc");
    assert!(
        v_mat_noalloc.is_clean(),
        "pure_calls_materializable_noalloc must still walk clean `#[blaze::noalloc]` body: {v_mat_noalloc:?}"
    );

    let v_unseen_noalloc = check(&mut world, "noalloc_calls_broken_noalloc");
    assert!(
        v_unseen_noalloc.is_clean(),
        "noalloc_calls_broken_noalloc must honor callee's `#[blaze::noalloc]` bound on Unseen::NoBody: {v_unseen_noalloc:?}"
    );

    let v_unseen_strict = check(&mut world, "pure_calls_broken_noalloc");
    assert!(
        v_unseen_strict.diagnostics.iter().any(|d| d.code == "effect" && d.text.contains("state")),
        "pure_calls_broken_noalloc must still reject effects permitted by callee's `#[blaze::noalloc]` bound: {v_unseen_strict:?}"
    );

    let v_unseen_unmarked = check(&mut world, "noalloc_calls_broken_unmarked");
    assert!(
        v_unseen_unmarked.diagnostics.iter().any(|d| d.code == "effect" && d.text.contains("alloc")),
        "noalloc_calls_broken_unmarked must still degrade unmarked Unseen::NoBody to HOST_ALL: {v_unseen_unmarked:?}"
    );

    let v_coarse = check(&mut world, "query_with_coarse_key");
    assert!(
        v_coarse.findings.iter().any(|f| f.lint == "coarse-key-in-item-query" && f.text.contains("WholeCrate")),
        "query_with_coarse_key must emit `coarse-key-in-item-query`: {v_coarse:?}"
    );

    let v_item = check(&mut world, "query_with_item_key");
    assert!(
        v_item.is_clean() && v_item.findings.is_empty(),
        "query_with_item_key should have no diagnostics or lint findings: {v_item:?}"
    );
}

/// Gate G4: `#[blaze::holds]` parametric linearity propagation (`VecIdx<T, I>`, `Vec<T>`) and
/// structural `DropWith<C>` for composites containing `Vec<Buf>`, nested `Vec<Vec<Buf>>`, and
/// `[Buf; 512]` (`ArrayLoop`).
#[test]
fn gate_g4_holds_parametric_linearity_and_composite_drop_with() {
    const G4_SRC: &str = r#"
use core::marker::PhantomData;

#[blaze::drop_with]
pub trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

pub struct Cx {
    pub n: u32,
}

#[blaze::linear]
pub struct Txn {
    pub id: u32,
}

#[blaze::linear]
pub struct Buf {
    pub id: u32,
}

impl<'a> DropWith<&'a Cx> for Buf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Cx) {
        let Buf { id: _ } = self;
        let _ = cx.n;
    }
}

// Parametric `#[blaze::holds]` container (NOT itself `#[blaze::linear]`):
// - Non-linear `T` (`VecIdx<u32, u32>`) stays normal and drops freely.
// - Linear `T` without `DropWith` (`VecIdx<Txn, u32>`) is linear and refused when dropped.
// - Linear `T: DropWith<&Cx>` (`VecIdx<Buf, u32>`) auto-drops when `cx` is live in scope.
#[blaze::holds]
pub struct VecIdx<T, I> {
    ptr: *mut T,
    len: usize,
    _idx: PhantomData<I>,
}

impl<'a, T: DropWith<&'a Cx>, I> DropWith<&'a Cx> for VecIdx<T, I> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Cx) {
        let VecIdx { ptr: _, len: _, _idx: _ } = self;
        let _ = cx.n;
    }
}

// Parametric `#[blaze::linear] #[blaze::holds]` container (`MiniVec<T>`) with concrete `DropWith`.
#[blaze::linear]
#[blaze::holds]
pub struct MiniVec<T> {
    ptr: *mut T,
    len: usize,
}

impl<'a, T> DropWith<&'a Cx> for MiniVec<T> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Cx) {
        let MiniVec { ptr: _, len: _ } = self;
        let _ = cx.n;
    }
}

pub struct WrapVecIdxTxn {
    pub v: VecIdx<Txn, u32>,
}

pub struct Scene {
    pub flat: MiniVec<Buf>,
    pub nested: MiniVec<MiniVec<Buf>>,
    pub indexed: VecIdx<Buf, u32>,
    pub big_arr: [Buf; 512],
}

fn vec_idx_u32_ok(v: VecIdx<u32, u32>) {
    let _ = v;
}

fn vec_idx_txn_refused(v: VecIdx<Txn, u32>) {
    let _ = v;
}

fn composite_vec_idx_txn_refused(w: WrapVecIdxTxn) {
    let _ = w;
}

fn mini_vec_txn_refused(cx: &Cx, v: MiniVec<Txn>) {
    let _ = (cx.n, v);
}

fn vec_idx_buf_ok(cx: &Cx, v: VecIdx<Buf, u32>) {
    let _ = (cx.n, v);
}

fn vec_idx_buf_missing_cx(v: VecIdx<Buf, u32>) {
    let _ = v;
}

fn scene_composite_ok(cx: &Cx, s: Scene) {
    let _ = (cx.n, s);
}
"#;

    let names = [
        "vec_idx_u32_ok",
        "vec_idx_txn_refused",
        "composite_vec_idx_txn_refused",
        "mini_vec_txn_refused",
        "vec_idx_buf_ok",
        "vec_idx_buf_missing_cx",
        "scene_composite_ok",
    ];
    let rows = verdicts_in(G4_SRC, &names, true);
    let rows: Vec<(String, Verdict)> = rows.into_iter().map(|(n, v, _)| (n, v)).collect();

    accepted(&rows, "vec_idx_u32_ok");
    refused_by(&rows, "vec_idx_txn_refused", "linear");
    refused_by(&rows, "composite_vec_idx_txn_refused", "linear");
    refused_by(&rows, "mini_vec_txn_refused", "linear");
    accepted(&rows, "vec_idx_buf_ok");
    refused_by(&rows, "vec_idx_buf_missing_cx", "linear");
    accepted(&rows, "scene_composite_ok");
}
