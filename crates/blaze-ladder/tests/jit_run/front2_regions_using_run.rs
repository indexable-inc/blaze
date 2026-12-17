//! End-to-end BUILD, REJECT, and LIVE AArch64 RUN tests for:
//! - PL-1b: Lexical `region [mut] tmp = ...;` + `T in r` types + region escape checking
//!   + Auto-`DropWith<C>` integration (Heap-style per-item `DropWith` & Arena-style O(1) bulk reset)
//! - PL-2: `using name: Ty, ...` capability clauses (including `using {}` pure/empty) + scoped
//!   `with` capability bindings + zero-TLS implicit capability threading across nested calls & methods.

use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::{NewFront, run};

const NEW: NewFront<'static> = NewFront {
    package: "ladder",
    edition: "blaze-2026.11",
    shelf: None,
    overflow: blaze_build::OverflowChecks::Off,
};

const HEAD: &str = r#"#![feature(no_core, lang_items, unboxed_closures, rustc_attrs)]
#![no_core]
#![no_main]

#[lang = "sized"]
pub trait Sized {}

#[lang = "unsize"]
pub trait Unsize<T: ?Sized> {}

#[lang = "coerce_unsized"]
pub trait CoerceUnsized<T: ?Sized> {}

impl<'a, 'b: 'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a U> for &'b T {}

#[lang = "dispatch_from_dyn"]
pub trait DispatchFromDyn<T> {}

impl<'a, T: ?Sized + Unsize<U>, U: ?Sized> DispatchFromDyn<&'a U> for &'a T {}

#[lang = "tuple_trait"]
pub trait Tuple {}

#[lang = "fn_once"]
#[rustc_paren_sugar]
pub trait FnOnce<Args: Tuple> {
    #[lang = "fn_once_output"]
    type Output;
    extern "rust-call" fn call_once(self, args: Args) -> Self::Output;
}

#[lang = "fn_mut"]
#[rustc_paren_sugar]
pub trait FnMut<Args: Tuple>: FnOnce<Args> {
    extern "rust-call" fn call_mut(&mut self, args: Args) -> Self::Output;
}

#[lang = "fn"]
#[rustc_paren_sugar]
pub trait Fn<Args: Tuple>: FnMut<Args> {
    extern "rust-call" fn call(&self, args: Args) -> Self::Output;
}

#[lang = "copy"]
pub trait Copy {}

impl Copy for bool {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for usize {}
impl<T: ?Sized> Copy for *mut T {}
impl<T: ?Sized> Copy for *const T {}
impl<T: ?Sized> Copy for &T {}

#[lang = "drop"]
pub trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_in_place"]
unsafe fn drop_in_place<T: ?Sized>(_to_drop: *mut T) {}

#[lang = "unsafe_cell"]
#[repr(transparent)]
pub struct UnsafeCell<T> {
    value: T,
}

impl<T> UnsafeCell<T> {
    pub const fn new(value: T) -> Self {
        Self { value }
    }
    pub const fn get(&self) -> *mut T {
        &self.value as *const T as *mut T
    }
}

pub struct Counter {
    val: UnsafeCell<u32>,
}

impl Counter {
    pub const fn new() -> Self {
        Self { val: UnsafeCell::new(0) }
    }
    pub fn get(&self) -> u32 {
        unsafe { *self.val.get() }
    }
    pub fn set(&self, v: u32) {
        unsafe { *self.val.get() = v; }
    }
    pub fn add(&self, n: u32) {
        self.set(self.get() + n);
    }
}

#[lang = "Try"]
pub trait Try: FromResidual {
    type Output;
    type Residual;
    #[lang = "from_output"]
    fn from_output(output: Self::Output) -> Self;
    #[lang = "branch"]
    fn branch(self) -> ControlFlow<Self::Residual, Self::Output>;
}

#[lang = "FromResidual"]
pub trait FromResidual<R = <Self as Try>::Residual> {
    #[lang = "from_residual"]
    fn from_residual(residual: R) -> Self;
}

#[lang = "ControlFlow"]
pub enum ControlFlow<B, C = ()> {
    #[lang = "Continue"]
    Continue(C),
    #[lang = "Break"]
    Break(B),
}

pub enum Res<T, E> {
    Ok(T),
    Err(E),
}

impl<T, E> FromResidual<Res<!, E>> for Res<T, E> {
    fn from_residual(r: Res<!, E>) -> Self {
        match r {
            Res::Err(e) => Res::Err(e),
            Res::Ok(never) => match never {},
        }
    }
}

impl<T, E> Try for Res<T, E> {
    type Output = T;
    type Residual = Res<!, E>;
    fn from_output(v: T) -> Self {
        Res::Ok(v)
    }
    fn branch(self) -> ControlFlow<Res<!, E>, T> {
        match self {
            Res::Ok(v) => ControlFlow::Continue(v),
            Res::Err(e) => ControlFlow::Break(Res::Err(e)),
        }
    }
}

#[blaze::drop_with]
pub trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

pub struct HeapCtx {
    pub tag: u32,
    pub drops: Counter,
    pub order: Counter,
}

impl HeapCtx {
    pub fn new(tag: u32) -> Self {
        Self { tag, drops: Counter::new(), order: Counter::new() }
    }
}

pub struct Clock {
    pub tick: u32,
}

pub struct MutLog {
    pub total: u32,
}

#[blaze::linear]
pub struct Buf {
    pub id: u32,
}

impl<'a> DropWith<&'a HeapCtx> for Buf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a HeapCtx) {
        let Buf { id } = self;
        cx.drops.add(1);
        cx.order.set(cx.order.get() * 10 + id);
    }
}

#[blaze::consumes]
fn consume_buf(b: Buf) -> u32 {
    let Buf { id } = b;
    id
}

pub struct Arena {
    pub resets: *const Counter,
    pub allocs: Counter,
}

impl Arena {
    pub fn new(resets: &Counter) -> Self {
        Self { resets: resets as *const Counter, allocs: Counter::new() }
    }
    pub fn record_alloc(&self) {
        self.allocs.add(1);
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        unsafe {
            (*self.resets).add(1);
        }
    }
}

pub struct ArenaNode {
    pub val: u32,
}
"#;

fn run_main(body: &str) -> Result<u8, String> {
    let text = [HEAD, body].concat();
    let files = [SourceFile { path: "src/main.rs", text: &text }];
    run(&files, "src/main.rs", None, NEW, blaze_own::testing::heap().shared())
        .map_err(|e| format!("{e}").replace('\n', " "))
}

#[test]
fn using_nested_capability_threading_with_shadowing_and_pure_empty() {
    let got = run_main(
        r#"
fn pure_add(a: u32, b: u32) -> u32 using {} {
    a + b
}

fn leaf(x: u32) -> u32 using alloc: &HeapCtx, clock: &Clock {
    pure_add(a: x, b: alloc.tag + clock.tick)
}

fn mid(x: u32) -> u32 using alloc: &HeapCtx, clock: &Clock {
    leaf(x + 1)
}

fn top(x: u32) -> u32 using alloc: &HeapCtx, clock: &Clock {
    mid(x * 2)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let h = HeapCtx::new(10);
    let c1 = Clock { tick: 3 };
    let c2 = Clock { tick: 7 };
    let (a, b, c) = with alloc = &h, clock = &c1 {
        let r1 = top(2); // (2*2 + 1) + 10 + 3 = 18
        let r2 = with(clock = &c2) {
            top(2) // (2*2 + 1) + 10 + 7 = 22
        };
        let r3 = top(1); // (1*2 + 1) + 10 + 3 = 16 (restored c1!)
        (r1, r2, r3)
    };
    let d = pure_add(a: 4, b: 5); // 9
    // 18 + 22 + 16 + 9 = 65
    (a + b + c + d) as i32
}
"#,
    );
    assert_eq!(got, Ok(65), "expected nested using + with shadowing + pure using {{}} => 65: {got:?}");
}

#[test]
fn using_mut_capability_reborrow_across_calls_and_methods() {
    let got = run_main(
        r#"
struct Worker {
    delta: u32,
}

impl Worker {
    fn record(&self) using log: &mut MutLog {
        log.total += self.delta;
    }
}

fn bump(n: u32) using log: &mut MutLog {
    log.total += n;
}

fn two_bumps() using log: &mut MutLog {
    bump(10);
    bump(25);
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let mut my_log = MutLog { total: 0 };
    let w = Worker { delta: 7 };
    with log = &mut my_log {
        two_bumps();
        w.record();
    };
    region mut local_log = MutLog { total: 100 };
    bump(5);
    // my_log.total = 42, local_log.total = 105 -> 42 + 105 = 147
    (my_log.total + local_log.total) as i32
}
"#,
    );
    assert_eq!(got, Ok(147), "expected &mut capability reborrow across calls, methods, and region mut => 147: {got:?}");
}

#[test]
fn using_rejects_missing_ambiguous_and_empty_pure() {
    // 1. Missing capability.
    let missing = run_main(
        r#"
fn needs_clock() -> u32 using clock: &Clock {
    clock.tick
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    needs_clock() as i32
}
"#,
    );
    assert!(missing.is_err(), "expected missing capability error, got: {missing:?}");

    // 2. Ambiguous capability (two Clocks in scope, neither named `clock`).
    let ambiguous = run_main(
        r#"
fn needs_clock() -> u32 using clock: &Clock {
    clock.tick
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let a = Clock { tick: 1 };
    let b = Clock { tick: 2 };
    with c1 = &a, c2 = &b {
        needs_clock() as i32
    }
}
"#,
    );
    assert!(ambiguous.is_err(), "expected ambiguous capability error, got: {ambiguous:?}");

    // 3. Explicit `using {}` rejects calling a capability-requiring callee.
    let pure_reject = run_main(
        r#"
fn needs_clock() -> u32 using clock: &Clock {
    clock.tick
}

fn pure_fn() -> u32 using {} {
    needs_clock()
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    pure_fn() as i32
}
"#,
    );
    assert!(pure_reject.is_err(), "expected `using {{}}` to reject capability call, got: {pure_reject:?}");
}

#[test]
fn region_heap_auto_drop_with_two_regions_disambiguation_and_unique_inference() {
    let got = run_main(
        r#"
fn with_early_return(flag: bool) -> u32 using h: &HeapCtx {
    let b: Buf in h = Buf { id: 4 };
    if flag {
        return 10;
    }
    consume_buf(b)
}

fn with_question_mark(r: Res<u32, u32>) -> Res<u32, u32> using h: &HeapCtx {
    let b: Buf in h = Buf { id: 6 };
    let v = r?;
    let _ = consume_buf(b);
    Res::Ok(v)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    // 1. Two coexisting HeapCtx regions disambiguated by explicit `Buf in h1` vs `Buf in h2`.
    let (d1, o1, d2, o2) = {
        region h1 = HeapCtx::new(1);
        region h2 = HeapCtx::new(2);
        {
            let _b1: Buf in h1 = Buf { id: 1 };
            let _b2: Buf in h2 = Buf { id: 2 };
            let mut _b3: Buf in h1 = Buf { id: 3 };
            _b3 = Buf { id: 5 };
        }
        (h1.drops.get(), h1.order.get(), h2.drops.get(), h2.order.get())
    };
    // h1 drops: 3 (overwrite), 5 (scope exit), 1 (scope exit) => 3 drops, order 351
    // h2 drops: 2 (scope exit) => 1 drop, order 2
    if d1 != 3 || o1 != 351 {
        return 100 + d1 as i32;
    }
    if d2 != 1 || o2 != 2 {
        return 150 + d2 as i32;
    }

    // 2. Unique-region inference (omitting `in r`) + early return + `?` via `using h: &HeapCtx`.
    // Now `h1` and `h2` are out of scope, so `solo` is the UNIQUE `HeapCtx` in scope!
    let unique_drops = {
        region solo = HeapCtx::new(9);
        {
            let _inferred = Buf { id: 7 };
        }
        let r1 = with_early_return(true);
        let r2 = with_early_return(false);
        let _ = with_question_mark(Res::Err(1));
        let _ = with_question_mark(Res::Ok(2));
        if r1 != 10 || r2 != 4 {
            return 199;
        }
        // solo drops: _inferred(1) + early_return(true:1, false:0) + question_mark(Err:1, Ok:0) = 3
        solo.drops.get()
    };
    if unique_drops != 3 {
        return 200 + unique_drops as i32;
    }
    77
}
"#,
    );
    assert_eq!(got, Ok(77), "expected two-region DropWith disambiguation + unique inference => 77: {got:?}");
}

#[test]
fn region_arena_o1_bulk_reset_zero_per_item_drop() {
    let got = run_main(
        r#"
fn use_scratch_early(resets: &Counter, stop: bool) -> u32 {
    region scratch = Arena::new(resets);
    scratch.record_alloc();
    let a: ArenaNode in scratch = ArenaNode { val: 11 };
    scratch.record_alloc();
    let b: ArenaNode in scratch = ArenaNode { val: 22 };
    if stop {
        return a.val;
    }
    a.val + b.val
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let resets = Counter::new();
    let sum1 = {
        region tmp = Arena::new(&resets);
        tmp.record_alloc();
        let n1: ArenaNode in tmp = ArenaNode { val: 10 };
        tmp.record_alloc();
        let n2: ArenaNode in tmp = ArenaNode { val: 20 };
        tmp.record_alloc();
        let n3: ArenaNode in tmp = ArenaNode { val: 30 };
        n1.val + n2.val + n3.val
    };
    // 3 ArenaNode values in `tmp`, 0 per-item drops, exactly 1 O(1) bulk reset on scope exit.
    if resets.get() != 1 {
        return 100 + resets.get() as i32;
    }
    let sum2 = use_scratch_early(&resets, true);
    if resets.get() != 2 {
        return 150 + resets.get() as i32;
    }
    // sum1=60, sum2=11, resets=2 => 60 + 11 + 2 = 73
    (sum1 + sum2 + resets.get()) as i32
}
"#,
    );
    assert_eq!(got, Ok(73), "expected O(1) Arena bulk reset on scope exit & early return => 73: {got:?}");
}

#[test]
fn region_escape_rejected_and_caller_region_return_accepted() {
    // 1. Returning `ArenaNode in tmp` via tail expression MUST fail compile.
    let esc_tail = run_main(
        r#"
fn bad_tail(resets: &Counter) -> ArenaNode {
    region tmp = Arena::new(resets);
    let n: ArenaNode in tmp = ArenaNode { val: 1 };
    n
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let resets = Counter::new();
    bad_tail(&resets).val as i32
}
"#,
    );
    assert!(esc_tail.is_err(), "expected RegionEscape on tail return, got: {esc_tail:?}");

    // 2. Returning `ArenaNode in tmp` via explicit `return` MUST fail compile.
    let esc_ret = run_main(
        r#"
fn bad_return(resets: &Counter) -> ArenaNode {
    region tmp = Arena::new(resets);
    let n: ArenaNode in tmp = ArenaNode { val: 1 };
    return n;
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let resets = Counter::new();
    bad_return(&resets).val as i32
}
"#,
    );
    assert!(esc_ret.is_err(), "expected RegionEscape on explicit return, got: {esc_ret:?}");

    // 3. Storing `ArenaNode in tmp` into an outer `let mut` binding MUST fail compile.
    let esc_assign = run_main(
        r#"
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let resets = Counter::new();
    let mut outer = ArenaNode { val: 0 };
    {
        region tmp = Arena::new(&resets);
        let n: ArenaNode in tmp = ArenaNode { val: 9 };
        outer = n;
    }
    outer.val as i32
}
"#,
    );
    assert!(esc_assign.is_err(), "expected RegionEscape on outer assignment, got: {esc_assign:?}");

    // 4. Unknown region in `T in nope` MUST fail compile.
    let unknown_reg = run_main(
        r#"
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let x: ArenaNode in nope = ArenaNode { val: 1 };
    x.val as i32
}
"#,
    );
    assert!(unknown_reg.is_err(), "expected UnknownRegion error, got: {unknown_reg:?}");

    // 5. Caller-provided destination region `-> ArenaNode in out` SUCCEEDS and runs!
    let caller_ok = run_main(
        r#"
fn make_in_out(v: u32) -> ArenaNode in out using out: &HeapCtx {
    let n: ArenaNode in out = ArenaNode { val: v + out.tag };
    n
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    region out = HeapCtx::new(5);
    let res = make_in_out(37);
    res.val as i32
}
"#,
    );
    assert_eq!(caller_ok, Ok(42), "expected caller-provided `-> ArenaNode in out` to run => 42: {caller_ok:?}");

    // 6. Calling `-> ArenaNode in out` bound to a LOCAL `region tmp` and escaping `tmp` MUST fail!
    let esc_call = run_main(
        r#"
fn make_in_out(v: u32) -> ArenaNode in out using out: &HeapCtx {
    let n: ArenaNode in out = ArenaNode { val: v };
    n
}

fn bad_escape_via_call() -> ArenaNode {
    region tmp = HeapCtx::new(1);
    let res = make_in_out(99);
    res
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    bad_escape_via_call().val as i32
}
"#,
    );
    assert!(esc_call.is_err(), "expected RegionEscape on caller-region value escaping local region, got: {esc_call:?}");
}

#[test]
fn g1_receiver_owner_disambiguates_coexisting_regions_and_prevents_inner_hijack_live() {
    // 1. Two coexisting regions `r1` and `r2` + outer `out` shadowed by inner `tmp`:
    //    `a.grow()` binds directly to `a`'s owning region (`r1` / `out`) — never `AmbiguousCapability`
    //    and never hijacked by shorter-lived inner `tmp`!
    let got = run_main(
        r#"
struct GrowBuf {
    acc: u32,
}

impl GrowBuf {
    fn grow(&mut self, delta: u32) using alloc: &HeapCtx {
        self.acc += delta + alloc.tag;
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    // Coexisting regions r1 (tag 10) and r2 (tag 20) — zero AmbiguousCapability!
    let coexist = {
        region r1 = HeapCtx::new(10);
        region r2 = HeapCtx::new(20);
        let mut a: GrowBuf in r1 = GrowBuf { acc: 0 };
        let mut b: GrowBuf in r2 = GrowBuf { acc: 0 };
        a.grow(1); // +1 + 10 = 11
        b.grow(2); // +2 + 20 = 22
        a.acc + b.acc // 33
    };

    // Outer `out` (tag 30) with inner `tmp` (tag 99): `a.grow` MUST use `out`, NOT `tmp`!
    let nested = {
        region out = HeapCtx::new(30);
        let mut a: GrowBuf in out = GrowBuf { acc: 0 };
        {
            region tmp = HeapCtx::new(99);
            a.grow(5); // +5 + 30 = 35 (NOT 104!)
            let _ = tmp.tag;
        }
        a.acc // 35
    };

    // 33 + 35 = 68
    (coexist + nested) as i32
}
"#,
    );
    assert_eq!(got, Ok(68), "expected G1 receiver-owner disambiguation & UAF prevention => 68: {got:?}");

    // 2. Reject passing explicit shorter-lived `&tmp` to grow longer-lived `a`!
    let bad_explicit = run_main(
        r#"
struct GrowBuf {
    acc: u32,
}

impl GrowBuf {
    fn grow_in(&mut self, alloc: &HeapCtx) {
        self.acc += alloc.tag;
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    region out = HeapCtx::new(1);
    let mut a: GrowBuf in out = GrowBuf { acc: 0 };
    {
        region tmp = HeapCtx::new(2);
        a.grow_in(&tmp);
    }
    a.acc as i32
}
"#,
    );
    assert!(
        bad_explicit.is_err(),
        "expected RegionEscape when passing explicit shorter-lived `&tmp` to grow `a`, got: {bad_explicit:?}"
    );
}

#[test]
fn g2_provide_coercion_arena_and_heap_supply_alloc_handle_live() {
    let got = run_main(
        r#"
#[blaze::provide]
pub trait Provide<C> {
    fn provide(&self) -> C;
}

pub struct AllocHandle {
    pub kind: u32,
}
impl Copy for AllocHandle {}

impl Provide<AllocHandle> for Arena {
    fn provide(&self) -> AllocHandle {
        self.record_alloc();
        AllocHandle { kind: 11 }
    }
}

impl Provide<AllocHandle> for HeapCtx {
    fn provide(&self) -> AllocHandle {
        AllocHandle { kind: self.tag }
    }
}

struct MiniVec {
    sum: u32,
}

impl MiniVec {
    fn push(&mut self, v: u32) using alloc: AllocHandle {
        self.sum += v + alloc.kind;
    }
}

fn via_ref_arena(v: u32) -> u32 using a: &Arena {
    let mut mv = MiniVec { sum: 0 };
    mv.push(v); // Provide<&Arena -> Arena::provide(&*a)> => v + 11
    mv.sum
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let resets = Counter::new();
    let from_arena = {
        region tmp = Arena::new(&resets);
        let mut v: MiniVec in tmp = MiniVec { sum: 0 };
        v.push(4); // 4 + 11 = 15
        let r = via_ref_arena(6); // 6 + 11 = 17
        v.sum + r // 32
    };
    let from_heap = {
        region h = HeapCtx::new(20);
        let mut v: MiniVec in h = MiniVec { sum: 0 };
        v.push(5); // 5 + 20 = 25
        v.sum // 25
    };
    // 32 + 25 + resets(1) = 58
    (from_arena + from_heap + resets.get()) as i32
}
"#,
    );
    assert_eq!(got, Ok(58), "expected G2 Provide<AllocHandle> for Arena + Heap + &Arena => 58: {got:?}");
}

#[test]
fn g5_trait_using_parity_closures_and_dyn_vtable_live() {
    // 1. Positive: trait impl with `using`, generic bound call, `&dyn` vtable call, and closure
    //    capturing outer `using` capability (both direct and via `Provide<AllocHandle>`).
    let got = run_main(
        r#"
#[blaze::provide]
pub trait Provide<C> {
    fn provide(&self) -> C;
}

pub struct AllocHandle {
    pub kind: u32,
}
impl Copy for AllocHandle {}

impl Provide<AllocHandle> for HeapCtx {
    fn provide(&self) -> AllocHandle {
        AllocHandle { kind: self.tag }
    }
}

trait CloneIn {
    fn clone_in(&self, base: u32) -> u32 using alloc: AllocHandle;
}

struct Item {
    val: u32,
}

impl CloneIn for Item {
    fn clone_in(&self, base: u32) -> u32 using alloc: AllocHandle {
        self.val + base + alloc.kind
    }
}

fn call_generic<T: CloneIn>(x: &T, base: u32) -> u32 using alloc: AllocHandle {
    x.clone_in(base)
}

fn call_dyn(x: &dyn CloneIn, base: u32) -> u32 using alloc: AllocHandle {
    x.clone_in(base)
}

fn add_with_alloc(x: u32) -> u32 using alloc: AllocHandle {
    x + alloc.kind
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    region h = HeapCtx::new(10);
    let item = Item { val: 3 };
    let a = call_generic(&item, 2); // 3 + 2 + 10 = 15
    let obj: &dyn CloneIn = &item;
    let b = call_dyn(obj, 4); // 3 + 4 + 10 = 17
    let f = |x: u32| add_with_alloc(x);
    let c = f(7) + f(8); // (7 + 10) + (8 + 10) = 35
    // 15 + 17 + 35 = 67
    (a + b + c) as i32
}
"#,
    );
    assert_eq!(got, Ok(67), "expected G5 trait using + dyn vtable + closure capture => 67: {got:?}");

    // 2. Negative: impl with explicit param instead of `using` MUST be rejected!
    let bad_impl = run_main(
        r#"
trait NeedsUsing {
    fn work(&self) -> u32 using h: &HeapCtx;
}

struct Bad;
impl NeedsUsing for Bad {
    fn work(&self, h: &HeapCtx) -> u32 {
        h.tag
    }
}

fn call_needs<T: NeedsUsing>(x: &T) -> u32 using h: &HeapCtx {
    x.work()
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    region h = HeapCtx::new(1);
    call_needs(&Bad) as i32
}
"#,
    );
    assert!(bad_impl.is_err(), "expected MethodSignatureMismatch for impl missing `using`, got: {bad_impl:?}");
}

#[test]
fn multi_region_return_and_param_sig_runs_cleanly() {
    let got = run_main(
        r#"
pub struct AuxCtx {
    pub tag: u32,
    pub drops: Counter,
}

#[blaze::linear]
pub struct AuxBuf {
    pub id: u32,
}

impl<'a> DropWith<&'a AuxCtx> for AuxBuf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a AuxCtx) {
        let AuxBuf { id: _ } = self;
        cx.drops.add(1);
    }
}

#[blaze::consumes]
fn consume_aux(b: AuxBuf) -> u32 {
    let AuxBuf { id } = b;
    id
}

fn make_pair(a: u32, b: u32) -> (ArenaNode in r1, ArenaNode in r2) using r1: &HeapCtx, r2: &HeapCtx {
    let x: ArenaNode in r1 = ArenaNode { val: a + r1.tag };
    let y: ArenaNode in r2 = ArenaNode { val: b + r2.tag };
    (x, y)
}

fn make_buf_pair(a: u32, b: u32) -> (Buf in r1, AuxBuf in r2) using r1: &HeapCtx, r2: &AuxCtx {
    let x: Buf in r1 = Buf { id: a + r1.tag };
    let y: AuxBuf in r2 = AuxBuf { id: b + r2.tag };
    (x, y)
}

fn sum_pair(p: (ArenaNode in r1, ArenaNode in r2)) -> u32 using r1: &HeapCtx, r2: &HeapCtx {
    p.0.val + p.1.val
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let s1 = {
        let h1 = HeapCtx::new(10);
        let h2 = HeapCtx::new(20);
        with r1 = &h1, r2 = &h2 {
            let pair = make_pair(a: 5, b: 7);
            sum_pair(pair) // 15 + 27 = 42
        }
    };
    let s2 = {
        region r1 = HeapCtx::new(10);
        region r2 = AuxCtx { tag: 20, drops: Counter::new() };
        let (b1, b2) = make_buf_pair(a: 1, b: 2);
        consume_buf(b1) + consume_aux(b2) // 11 + 22 = 33
    };
    // 42 + 33 = 75
    (s1 + s2) as i32
}
"#,
    );
    assert_eq!(got, Ok(75), "expected multi-region return & param sig `(Buf in r1, AuxBuf in r2)` => 75: {got:?}");
}

#[test]
fn with_expr_inside_body_with_local_items_does_not_fail_scope_table() {
    let got = run_main(
        r#"
fn read_tag(x: u32) -> u32 using alloc: &HeapCtx {
    x + alloc.tag
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    const BASE: u32 = 7;
    fn helper(v: u32) -> u32 { v + BASE }
    let h = HeapCtx::new(35);
    let out = with alloc = &h {
        helper(read_tag(0))
    };
    out as i32
}
"#,
    );
    assert!(got == Ok(42), "expected `with` inside body with local const+fn to run cleanly => 42: {got:?}");
}
