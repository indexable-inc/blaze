//! Automatic `DropWith<C>` elaboration BUILD AND RUN tests.
//!
//! Proves end-to-end live native execution (Stage A AIR -> Stage B AIR -> machine code -> run) of `#[blaze::linear]`
//! values implementing `#[blaze::drop_with] trait DropWith<C>` across:
//! - normal scope exit & reverse drop order
//! - early `return` (auto-dropped on early exit, not double-dropped on explicit consume)
//! - `?` error path (auto-dropped on `Err`, consumed without double-drop on `Ok`)
//! - conditional move drop-flag (`if cond { consume(v); }`: 0 drops on `true`, 1 drop on `false`)
//! - overwrite (`b = make()`: old value auto-dropped on overwrite, new value on scope exit)
//! - exclusive `&mut Ctx` auto-drop (both owned `let mut cx` and `&mut Ctx` param reborrow)

use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::{NewFront, run};

const NEW: NewFront<'static> = NewFront {
    package: "ladder",
    edition: "blaze-2026.11",
    shelf: None,
    overflow: blaze_build::OverflowChecks::Off,
};

const HEAD: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
pub trait Sized {}

#[lang = "copy"]
pub trait Copy {}

impl Copy for bool {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for usize {}
impl<T: ?Sized> Copy for *mut T {}
impl<T: ?Sized> Copy for &T {}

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

pub struct Ctx {
    pub drops: Counter,
    pub order: Counter,
}

impl Ctx {
    pub fn new() -> Self {
        Self { drops: Counter::new(), order: Counter::new() }
    }
}

#[blaze::linear]
pub struct Buf {
    pub id: u32,
}

impl<'a> DropWith<&'a Ctx> for Buf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Ctx) {
        let Buf { id } = self;
        cx.drops.set(cx.drops.get() + 1);
        cx.order.set(cx.order.get() * 10 + id);
    }
}

#[blaze::consumes]
fn consume_without_ctx(b: Buf) -> u32 {
    let Buf { id } = b;
    id
}

pub struct MutCtx {
    pub drops: u32,
}

#[blaze::linear]
pub struct MutBuf {
    pub id: u32,
}

impl<'a> DropWith<&'a mut MutCtx> for MutBuf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a mut MutCtx) {
        let MutBuf { id: _ } = self;
        cx.drops += 1;
    }
}
"#;

fn run_main(body: &str) -> Result<u8, String> {
    let text = [HEAD, body].concat();
    let files = [SourceFile { path: "src/main.rs", text: &text }];
    run(&files, "src/main.rs", None, NEW, blaze_own::testing::heap().shared())
        .map_err(|e| format!("{e}").replace('\n', " "))
}

#[test]
fn auto_drop_with_normal_scope_exit_and_reverse_order() {
    let got = run_main(
        r#"
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let cx = Ctx::new();
    {
        let _b1 = Buf { id: 1 };
        let _b2 = Buf { id: 2 };
    }
    if cx.drops.get() != 2 {
        return 100 + cx.drops.get() as i32;
    }
    cx.order.get() as i32
}
"#,
    );
    assert_eq!(got, Ok(21), "expected reverse drop order 21: {got:?}");
}

#[test]
fn auto_drop_with_early_return_and_no_double_drop() {
    let got = run_main(
        r#"
fn early_return_path(cx: &Ctx, flag: bool) -> u32 {
    let b = Buf { id: 3 };
    if flag {
        return 10;
    }
    consume_without_ctx(b)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let cx = Ctx::new();
    let r1 = early_return_path(&cx, true);
    let d1 = cx.drops.get();
    let r2 = early_return_path(&cx, false);
    let d2 = cx.drops.get();
    // Expect r1=10, d1=1, r2=3, d2=1 -> 10 + 1*10 + 3 + 1*20 = 43
    (r1 + d1 * 10 + r2 + d2 * 20) as i32
}
"#,
    );
    assert_eq!(got, Ok(43), "expected early return auto-drop without double-drop: {got:?}");
}

#[test]
fn auto_drop_with_question_mark_error_path() {
    let got = run_main(
        r#"
fn question_mark_path(cx: &Ctx, r: Res<u32, u32>) -> Res<u32, u32> {
    let b = Buf { id: 4 };
    let v = r?;
    let _ = consume_without_ctx(b);
    Res::Ok(v)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let cx = Ctx::new();
    let a = match question_mark_path(&cx, Res::Err(9)) {
        Res::Err(e) => e,
        Res::Ok(_) => 99,
    };
    let d1 = cx.drops.get();
    let b = match question_mark_path(&cx, Res::Ok(7)) {
        Res::Ok(v) => v,
        Res::Err(_) => 99,
    };
    let d2 = cx.drops.get();
    // Expect a=9, d1=1, b=7, d2=1 -> 9 + 10 + 7 + 20 = 46
    (a + d1 * 10 + b + d2 * 20) as i32
}
"#,
    );
    assert_eq!(got, Ok(46), "expected `?` error path auto-drop without double-drop: {got:?}");
}

#[test]
fn auto_drop_with_conditional_move_drop_flag() {
    let got = run_main(
        r#"
fn cond_move(cx: &Ctx, do_consume: bool) -> u32 {
    let b = Buf { id: 5 };
    if do_consume {
        consume_without_ctx(b)
    } else {
        0
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let cx = Ctx::new();
    let r_true = cond_move(&cx, true);
    let d_true = cx.drops.get();
    let r_false = cond_move(&cx, false);
    let d_false = cx.drops.get();
    // Expect r_true=5, d_true=0, r_false=0, d_false=1 -> 5 + 0 + 0 + 10 = 15
    (r_true + d_true * 30 + r_false + d_false * 10) as i32
}
"#,
    );
    assert_eq!(got, Ok(15), "expected drop-flag 0 drops on true, 1 drop on false: {got:?}");
}

#[test]
fn auto_drop_with_overwrite_and_scope_exit() {
    let got = run_main(
        r#"
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let cx = Ctx::new();
    {
        let mut b = Buf { id: 5 };
        b = Buf { id: 6 };
        let _ = b.id;
    }
    if cx.drops.get() != 2 {
        return 100 + cx.drops.get() as i32;
    }
    cx.order.get() as i32
}
"#,
    );
    assert_eq!(got, Ok(56), "expected overwrite drop (5) then scope exit drop (6) => 56: {got:?}");
}

#[test]
fn auto_drop_with_exclusive_mut_context_and_param_reborrow() {
    let got = run_main(
        r#"
fn mut_param(cx: &mut MutCtx) {
    let _b = MutBuf { id: 8 };
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let mut cx = MutCtx { drops: 0 };
    {
        let _b = MutBuf { id: 7 };
    }
    mut_param(&mut cx);
    cx.drops as i32
}
"#,
    );
    assert_eq!(got, Ok(2), "expected owned MutCtx drop + &mut param reborrow drop => 2: {got:?}");
}

#[test]
fn auto_drop_with_multi_impl_disambiguation_and_ambiguity_reject() {
    let got = run_main(
        r#"
pub struct HeapA {
    pub drops: Counter,
    pub sum: Counter,
}
impl HeapA {
    pub fn new() -> Self { Self { drops: Counter::new(), sum: Counter::new() } }
}

pub struct HeapB {
    pub drops: Counter,
    pub sum: Counter,
}
impl HeapB {
    pub fn new() -> Self { Self { drops: Counter::new(), sum: Counter::new() } }
}

#[blaze::linear]
pub struct DualBuf {
    pub id: u32,
}

impl<'a> DropWith<&'a HeapA> for DualBuf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a HeapA) {
        let DualBuf { id } = self;
        cx.drops.set(cx.drops.get() + 1);
        cx.sum.set(cx.sum.get() + id);
    }
}

impl<'a> DropWith<&'a HeapB> for DualBuf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a HeapB) {
        let DualBuf { id } = self;
        cx.drops.set(cx.drops.get() + 1);
        cx.sum.set(cx.sum.get() + id * 10);
    }
}

fn drop_in_a(a: &HeapA) {
    let _d = DualBuf { id: 3 };
}

fn drop_in_b(b: &HeapB) {
    let _d = DualBuf { id: 4 };
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let a = HeapA::new();
    let b = HeapB::new();
    drop_in_a(&a);
    drop_in_b(&b);
    // Also test both regions coexisting with explicit `in r` pinning!
    let (pa_drops, pb_drops, pa_sum, pb_sum) = {
        region ra = HeapA::new();
        region rb = HeapB::new();
        {
            let _x: DualBuf in ra = DualBuf { id: 5 };
            let _y: DualBuf in rb = DualBuf { id: 2 };
        }
        (ra.drops.get(), rb.drops.get(), ra.sum.get(), rb.sum.get())
    };
    if a.drops.get() != 1 || b.drops.get() != 1 || pa_drops != 1 || pb_drops != 1 {
        return 200;
    }
    // a.sum=3, b.sum=40, pa_sum=5, pb_sum=20 => 3 + 40 + 5 + 20 = 68
    (a.sum.get() + b.sum.get() + pa_sum + pb_sum) as i32
}
"#,
    );
    assert_eq!(
        got,
        Ok(68),
        "expected multi-impl DropWith<&HeapA> and DropWith<&HeapB> => 68: {got:?}"
    );

    // Negative control: both HeapA and HeapB in scope WITHOUT `in r` pinning MUST fail as ambiguous!
    let ambig = run_main(
        r#"
pub struct HeapA { pub drops: Counter }
pub struct HeapB { pub drops: Counter }
#[blaze::linear]
pub struct DualBuf { pub id: u32 }
impl<'a> DropWith<&'a HeapA> for DualBuf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a HeapA) { let DualBuf { id: _ } = self; cx.drops.set(cx.drops.get() + 1); }
}
impl<'a> DropWith<&'a HeapB> for DualBuf {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a HeapB) { let DualBuf { id: _ } = self; cx.drops.set(cx.drops.get() + 1); }
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let _a = HeapA { drops: Counter::new() };
    let _b = HeapB { drops: Counter::new() };
    let _d = DualBuf { id: 1 };
    0
}
"#,
    );
    assert!(
        ambig.is_err(),
        "expected ambiguous multi-impl DropWith without pinning to fail: {ambig:?}"
    );
}

#[test]
fn auto_drop_with_bump_alloc_elides_pod_to_zero_calls_but_drops_non_pod() {
    let got = run_main(
        r#"
#[lang = "drop"]
pub trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_in_place"]
unsafe fn drop_in_place<T: ?Sized>(_to_drop: *mut T) {}

#[blaze::bump_alloc]
pub struct BumpArena {
    pub dw_calls: Counter,
}

impl BumpArena {
    pub fn new() -> Self { Self { dw_calls: Counter::new() } }
}

pub struct NeedsDropPayload {
    pub hits: *const Counter,
}

impl Drop for NeedsDropPayload {
    fn drop(&mut self) {
        unsafe {
            (*self.hits).set((*self.hits).get() + 1);
        }
    }
}

#[blaze::linear]
pub struct VecLike<T> {
    pub id: u32,
    pub payload: T,
}

impl<'a, T> DropWith<&'a BumpArena> for VecLike<T> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BumpArena) {
        let VecLike { id: _, payload: _ } = self;
        cx.dw_calls.set(cx.dw_calls.get() + 1);
    }
}

impl<'a, T> DropWith<&'a Ctx> for VecLike<T> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Ctx) {
        let VecLike { id: _, payload: _ } = self;
        cx.drops.set(cx.drops.get() + 1);
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let payload_drops = Counter::new();
    let (pod_bump_calls, non_pod_bump_calls, pod_heap_calls) = {
        region bump = BumpArena::new();
        region heap = Ctx::new();
        {
            // POD element on `#[blaze::bump_alloc]` region -> 0 instructions / 0 drop_with calls!
            let _v1: VecLike<u32> in bump = VecLike { id: 1, payload: 10u32 };
            let _v2: VecLike<u32> in bump = VecLike { id: 2, payload: 20u32 };
        }
        let c_pod_bump = bump.dw_calls.get();
        {
            // Non-POD element (`NeedsDropPayload: Drop`) on BumpArena -> MUST STILL call drop_with!
            let _v3: VecLike<NeedsDropPayload> in bump = VecLike {
                id: 3,
                payload: NeedsDropPayload { hits: &payload_drops as *const Counter },
            };
        }
        let c_non_pod_bump = bump.dw_calls.get();
        {
            // POD element on non-BumpAlloc `Ctx` -> MUST STILL call drop_with!
            let _v4: VecLike<u32> in heap = VecLike { id: 4, payload: 40u32 };
        }
        (c_pod_bump, c_non_pod_bump, heap.drops.get())
    };
    if pod_bump_calls != 0 {
        return 100 + pod_bump_calls as i32;
    }
    if non_pod_bump_calls != 1 {
        return 120 + non_pod_bump_calls as i32;
    }
    if pod_heap_calls != 1 {
        return 140 + pod_heap_calls as i32;
    }
    // Return 50 + payload_drops(1) = 51
    (50 + payload_drops.get()) as i32
}
"#,
    );
    assert_eq!(
        got,
        Ok(51),
        "expected 0 calls for POD on BumpArena, 1 call for NeedsDropPayload on BumpArena, 1 call on Heap => 51: {got:?}"
    );
}

#[test]
fn auto_drop_with_structural_composite_4_field_struct_all_paths() {
    let got = run_main(
        r#"
// ZERO hand-written `impl DropWith` on `Ast` or `Outer`!
pub struct Ast {
    pub a: Buf,
    pub b: Buf,
    pub c: Buf,
    pub d: u32,
}

pub struct Outer {
    pub head: Buf,
    pub ast: Ast,
    pub tag: u32,
}

#[blaze::consumes]
fn consume_ast(ast: Ast) -> u32 {
    let Ast { a, b, c, d } = ast;
    let Buf { id: ia } = a;
    let Buf { id: ib } = b;
    let Buf { id: ic } = c;
    ia + ib + ic + d
}

fn early_return_ast(cx: &Ctx, stop: bool) -> u32 {
    let ast = Ast { a: Buf { id: 1 }, b: Buf { id: 2 }, c: Buf { id: 3 }, d: 7 };
    if stop {
        return ast.d;
    }
    consume_ast(ast)
}

fn question_mark_ast(cx: &Ctx, r: Res<u32, u32>) -> Res<u32, u32> {
    let ast = Ast { a: Buf { id: 4 }, b: Buf { id: 5 }, c: Buf { id: 6 }, d: 1 };
    let v = r?;
    let _ = consume_ast(ast);
    Res::Ok(v)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    // 1. Normal scope exit: 4-field struct drops c(3), b(2), a(1) in reverse order => order 321.
    let (d1, o1) = {
        let cx1 = Ctx::new();
        {
            let _ast = Ast { a: Buf { id: 1 }, b: Buf { id: 2 }, c: Buf { id: 3 }, d: 99 };
        }
        (cx1.drops.get(), cx1.order.get())
    };
    if d1 != 3 || o1 != 321 {
        return 100 + d1 as i32;
    }

    // 2. Nested composite struct (`Outer` containing `Ast`): drops c(3), b(2), a(1), head(9) => 3219.
    let (d2, o2) = {
        let cx2 = Ctx::new();
        {
            let _outer = Outer {
                head: Buf { id: 9 },
                ast: Ast { a: Buf { id: 1 }, b: Buf { id: 2 }, c: Buf { id: 3 }, d: 0 },
                tag: 5,
            };
        }
        (cx2.drops.get(), cx2.order.get())
    };
    if d2 != 4 || o2 != 3219 {
        return 120 + d2 as i32;
    }

    // 3. Early return + no double drop when consumed.
    let (r1, d_stop, o_stop, r2, d3_end) = {
        let cx3 = Ctx::new();
        let r1 = early_return_ast(&cx3, true);
        let d_stop = cx3.drops.get();
        let o_stop = cx3.order.get();
        let r2 = early_return_ast(&cx3, false);
        (r1, d_stop, o_stop, r2, cx3.drops.get())
    };
    if r1 != 7 || d_stop != 3 || o_stop != 321 || r2 != 13 || d3_end != 3 {
        return 140 + d3_end as i32;
    }

    // 4. `?` error path drops all 3 fields; `Ok` path consumes with 0 drops.
    let (d_err, o_err, d4_end) = {
        let cx4 = Ctx::new();
        let _ = question_mark_ast(&cx4, Res::Err(8));
        let d_err = cx4.drops.get();
        let o_err = cx4.order.get();
        let _ = question_mark_ast(&cx4, Res::Ok(2));
        (d_err, o_err, cx4.drops.get())
    };
    if d_err != 3 || o_err != 654 || d4_end != 3 {
        return 160 + d4_end as i32;
    }

    // 5. Overwrite: old Ast drops 3,2,1 on overwrite; new Ast drops 6,5,4 on scope exit => 321654.
    let (d5, o5) = {
        let cx5 = Ctx::new();
        {
            let mut ast = Ast { a: Buf { id: 1 }, b: Buf { id: 2 }, c: Buf { id: 3 }, d: 0 };
            ast = Ast { a: Buf { id: 4 }, b: Buf { id: 5 }, c: Buf { id: 6 }, d: 1 };
            let _ = ast.d;
        }
        (cx5.drops.get(), cx5.order.get())
    };
    if d5 != 6 || o5 != 321654 {
        return 180 + d5 as i32;
    }

    // 6. Partial move: move `ast.a` out, scope exit only drops `c(3)` and `b(2)` => 32.
    let (d6, o6) = {
        let cx6 = Ctx::new();
        {
            let ast = Ast { a: Buf { id: 1 }, b: Buf { id: 2 }, c: Buf { id: 3 }, d: 0 };
            let _ = consume_without_ctx(ast.a);
        }
        (cx6.drops.get(), cx6.order.get())
    };
    if d6 != 2 || o6 != 32 {
        return 200 + d6 as i32;
    }

    88
}
"#,
    );
    assert_eq!(
        got,
        Ok(88),
        "expected structural 4-field & nested struct auto-DropWith across all paths => 88: {got:?}"
    );
}

#[test]
fn auto_drop_with_structural_composite_enum_and_mixed_std_drop() {
    let got = run_main(
        r#"
#[lang = "drop"]
pub trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_in_place"]
unsafe fn drop_in_place<T: ?Sized>(_to_drop: *mut T) {}

pub struct StdGuard {
    pub id: u32,
    pub log: *const Counter,
}

impl Drop for StdGuard {
    fn drop(&mut self) {
        unsafe {
            (*self.log).set((*self.log).get() * 10 + self.id);
        }
    }
}

pub struct Ast {
    pub a: Buf,
    pub b: Buf,
    pub c: Buf,
    pub d: u32,
}

// ZERO hand-written `impl DropWith` on `Node` or `Mixed`!
pub enum Node {
    Empty,
    One(Buf),
    Pair { first: Buf, second: Buf, tag: u32 },
    Nested(Ast),
}

pub struct Mixed {
    pub buf: Buf,
    pub guard: StdGuard,
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    {
        let cx = Ctx::new();
        // 1. Empty variant -> 0 drops.
        {
            let _n = Node::Empty;
        }
        if cx.drops.get() != 0 {
            return 100;
        }

        // 2. Single-field variant -> drops 4.
        {
            let _n = Node::One(Buf { id: 4 });
        }
        if cx.drops.get() != 1 || cx.order.get() != 4 {
            return 110 + cx.drops.get() as i32;
        }

        // 3. Multi-field struct variant -> drops second(2) then first(1) => order 421.
        {
            let _n = Node::Pair { first: Buf { id: 1 }, second: Buf { id: 2 }, tag: 9 };
        }
        if cx.drops.get() != 3 || cx.order.get() != 421 {
            return 120 + cx.drops.get() as i32;
        }

        // 4. Nested struct inside enum -> drops c(7), b(6), a(5) => order 421765.
        {
            let _n = Node::Nested(Ast { a: Buf { id: 5 }, b: Buf { id: 6 }, c: Buf { id: 7 }, d: 0 });
        }
        if cx.drops.get() != 6 || cx.order.get() != 421765 {
            return 130 + cx.drops.get() as i32;
        }
    }

    // 5. Overwrite enum variant (`One(8)` overwritten with `Pair(3, 9)`).
    let (d_ow, o_ow) = {
        let cx_ow = Ctx::new();
        {
            let mut n = Node::One(Buf { id: 8 });
            n = Node::Pair { first: Buf { id: 3 }, second: Buf { id: 9 }, tag: 0 };
            match &n {
                Node::Pair { tag, .. } => { let _ = *tag; }
                Node::Empty | Node::One(_) | Node::Nested(_) => {}
            }
        }
        (cx_ow.drops.get(), cx_ow.order.get())
    };
    if d_ow != 3 || o_ow != 893 {
        return 140 + d_ow as i32;
    }

    // 6. Struct mixing `DropWith` (`Buf`) and standard `Drop` (`StdGuard`) drops in reverse order!
    let (d_mix, o_mix) = {
        let cx_mix = Ctx::new();
        {
            let _m = Mixed {
                buf: Buf { id: 1 },
                guard: StdGuard { id: 2, log: &cx_mix.order as *const Counter },
            };
        }
        (cx_mix.drops.get(), cx_mix.order.get())
    };
    // Reverse declaration order: `guard` (2) first, then `buf` (1) => 21!
    if d_mix != 1 || o_mix != 21 {
        return 150 + o_mix as i32;
    }

    99
}
"#,
    );
    assert_eq!(
        got,
        Ok(99),
        "expected structural enum + mixed Drop/DropWith auto teardown => 99: {got:?}"
    );
}

#[test]
fn auto_drop_with_array_loop_512_lifo_and_gate_g4_parametric_vec_composite() {
    let got = run_main(
        r#"
#[lang = "panic_bounds_check"]
fn panic_bounds_check(_index: usize, _len: usize) -> ! {
    loop {}
}

#[lang = "manually_drop"]
#[repr(transparent)]
pub struct ManuallyDrop<T: ?Sized> {
    pub value: T,
}

impl<T: Copy, const N: usize> Copy for [T; N] {}

#[repr(C)]
union RawTo512 {
    raw: [u32; 512],
    arr: ManuallyDrop<[Buf; 512]>,
}

pub struct TrackCtx {
    pub drops: Counter,
    pub first_id: Counter,
    pub last_id: Counter,
    pub vec_drops: Counter,
}

impl TrackCtx {
    pub fn new() -> Self {
        Self {
            drops: Counter::new(),
            first_id: Counter::new(),
            last_id: Counter::new(),
            vec_drops: Counter::new(),
        }
    }
}

#[blaze::linear]
pub struct Elem {
    pub id: u32,
}

impl<'a> DropWith<&'a TrackCtx> for Elem {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a TrackCtx) {
        let Elem { id } = self;
        let prev = cx.drops.get();
        if prev == 0 {
            cx.first_id.set(id);
        }
        cx.last_id.set(id);
        cx.drops.set(prev + 1);
    }
}

#[repr(C)]
union RawTo512Elem {
    raw: [u32; 512],
    arr: ManuallyDrop<[Elem; 512]>,
}

// Parametric `#[blaze::linear] #[blaze::holds]` container with `DropWith<&TrackCtx>`.
#[blaze::linear]
#[blaze::holds]
pub struct MiniVec<T> {
    pub tag: u32,
    pub ptr: *mut T,
    pub len: usize,
}

impl<'a, T: DropWith<&'a TrackCtx>> DropWith<&'a TrackCtx> for MiniVec<T> {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a TrackCtx) {
        let MiniVec { tag, ptr: _, len: _ } = self;
        cx.vec_drops.set(cx.vec_drops.get() + tag);
    }
}

// Parametric `#[blaze::linear]` wrapper without a direct `DropWith` impl:
// lifted `adt_is_linear` decomposes its owned `inner: T` when `T` satisfies `DropWith`!
#[blaze::linear]
pub struct LinearWrap<T> {
    pub inner: T,
    pub meta: u32,
}

// Gate G4 composite with ZERO hand-written `impl DropWith`:
// combines `MiniVec<Elem>`, nested `MiniVec<MiniVec<Elem>>`, `LinearWrap<Elem>`, and `[Elem; 512]`!
pub struct GateG4Scene {
    pub flat: MiniVec<Elem>,
    pub nested: MiniVec<MiniVec<Elem>>,
    pub wrapped: LinearWrap<Elem>,
    pub big_arr: [Elem; 512],
}

fn make_512_elems() -> [Elem; 512] {
    let mut raw = [1u32; 512];
    raw[0] = 7;
    raw[511] = 9;
    let u = RawTo512Elem { raw };
    unsafe { u.arr.value }
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let cx = TrackCtx::new();
    {
        let _scene = GateG4Scene {
            flat: MiniVec { tag: 10, ptr: 0 as *mut Elem, len: 0 },
            nested: MiniVec { tag: 20, ptr: 0 as *mut MiniVec<Elem>, len: 0 },
            wrapped: LinearWrap { inner: Elem { id: 3 }, meta: 99 },
            big_arr: make_512_elems(),
        };
    }
    // Reverse field order:
    // 1. `big_arr` (`[Elem; 512]` via ArrayLoop): drops index 511 (id=9) FIRST down to index 0 (id=7) => 512 Elem drops
    // 2. `wrapped` (`LinearWrap<Elem>`): drops inner Elem (id=3) LAST => total 513 Elem drops, last_id=3!
    // 3. `nested` (`MiniVec<MiniVec<Elem>>`): +20 vec_drops
    // 4. `flat` (`MiniVec<Elem>`): +10 vec_drops => total 30 vec_drops
    if cx.drops.get() != 513 {
        return 100 + (cx.drops.get() & 0x3f) as i32;
    }
    if cx.first_id.get() != 9 {
        return 200 + cx.first_id.get() as i32;
    }
    if cx.last_id.get() != 3 {
        return 210 + cx.last_id.get() as i32;
    }
    if cx.vec_drops.get() != 30 {
        return 220 + cx.vec_drops.get() as i32;
    }
    // Also verify raw `[Buf; 512]` standalone ArrayLoop!
    let bcx = Ctx::new();
    {
        let u = RawTo512 { raw: [1u32; 512] };
        let _arr: [Buf; 512] = unsafe { u.arr.value };
    }
    if bcx.drops.get() != 512 {
        return 240;
    }
    77
}
"#,
    );
    assert_eq!(
        got,
        Ok(77),
        "expected ArrayLoop [Elem; 512] + Gate G4 composite MiniVec<Elem>/MiniVec<MiniVec<Elem>>/LinearWrap<Elem> => 77: {got:?}"
    );
}

#[test]
fn auto_drop_with_consumes_methods_partial_open_const_new_and_linear_guard_drop() {
    let got = run_main(
        r#"
#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}
#[lang = "drop_in_place"]
unsafe fn drop_in_place<T: ?Sized>(_to_drop: *mut T) {}
#[lang = "manually_drop"]
#[repr(transparent)]
struct ManuallyDrop<T> {
    value: T,
}

#[blaze::linear]
struct MiniList {
    a: Buf,
    b: Buf,
}

impl MiniList {
    // Two linear field calls with NO `Ctx` parameter in scope (matches `UnmanagedLists::new()`).
    const fn new() -> Self {
        Self { a: Self::mk(1), b: Self::mk(2) }
    }
    const fn mk(id: u32) -> Buf {
        Buf { id }
    }
    // `#[blaze::consumes]` method with `(self, cx)` that moves `self.a` and `self.b` into calls.
    #[blaze::consumes]
    fn free(self, cx: &Ctx) {
        self.a.drop_with(cx);
        self.b.drop_with(cx);
    }
    // `#[blaze::consumes]` method modifying `self` in place without moving `self` out
    // (matches `cap::VecIdx::free_elements_with`).
    #[blaze::consumes]
    fn free_in_place(mut self, cx: &Ctx) {
        self.a.id = 0;
        self.b.id = 0;
        cx.drops.set(cx.drops.get() + 10);
    }
}

impl<'a> DropWith<&'a Ctx> for MiniList {
    #[blaze::consumes]
    fn drop_with(self, cx: &'a Ctx) {
        // Direct call moving `self` without destructuring first (matches `cap::VecIdx::drop_with`).
        self.free(cx);
    }
}

// Explicit `impl Drop` wrapper over a linear type (matches `LinearGuard<T, F>`):
// MUST run `Drop::drop` and NEVER be structurally elided!
struct Guard<'a> {
    val: ManuallyDrop<Buf>,
    cx: &'a Ctx,
}
impl<'a> Guard<'a> {
    fn new(#[blaze::consumes] v: Buf, cx: &'a Ctx) -> Self {
        Self { val: ManuallyDrop { value: v }, cx }
    }
}
impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.cx.drops.set(self.cx.drops.get() + 100);
    }
}

// Helper with NO `Ctx` in scope using `?` on `Res<Buf, u32>` (tests `DropKind::Open` +
// `KnownDiscr` narrowing on the `Err`/`Break` arm).
fn forward_res(r: Res<Buf, u32>) -> Res<Buf, u32> {
    let b = r?;
    Res::Ok(b)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let cx = Ctx::new();
    let list1 = MiniList::new();
    list1.free(&cx);
    let list2 = MiniList::new();
    list2.free_in_place(&cx);
    let list3 = MiniList::new();
    list3.drop_with(&cx);
    match forward_res(Res::Ok(Buf { id: 5 })) {
        Res::Ok(b) => b.drop_with(&cx),
        Res::Err(_) => return 91,
    }
    match forward_res(Res::Err(7)) {
        Res::Ok(b) => {
            b.drop_with(&cx);
            return 92;
        }
        Res::Err(e) => {
            if e != 7 {
                return 93;
            }
        }
    }
    {
        let _g = Guard::new(Buf { id: 9 }, &cx);
    }
    // Expected `cx.drops`:
    // - list1.free: +2
    // - list2.free_in_place: +10
    // - list3.drop_with: +2
    // - forward_res(Ok): +1
    // - Guard::drop: +100
    // Total = 115
    cx.drops.get() as i32
}
"#,
    );
    assert_eq!(
        got,
        Ok(115),
        "expected consumes/const-new/partial-open/Guard::drop E2E => 115: {got:?}"
    );
}

#[test]
fn auto_drop_with_soundness_control_refuses_missing_ctx_on_scope_exit() {
    // Control 1: normal scope-exit drop of a linear `DropWith` value with NO context in scope MUST fail.
    let missing_scope = run_main(
        r#"
fn leak_without_ctx() {
    let _b = Buf { id: 1 };
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    leak_without_ctx();
    0
}
"#,
    );
    assert!(
        missing_scope.is_err(),
        "soundness control: dropping Buf with no Ctx in scope MUST be refused, got {missing_scope:?}"
    );
}

#[test]
fn auto_drop_with_soundness_control_refuses_missing_ctx_on_try() {
    // Control 2: `?` early exit dropping a live `Buf` with NO context in scope MUST fail.
    let missing_try = run_main(
        r#"
fn leak_on_try(r: Res<u32, u32>) -> Res<u32, u32> {
    let b = Buf { id: 1 };
    let v = r?;
    let _ = consume_without_ctx(b);
    Res::Ok(v)
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    match leak_on_try(Res::Err(1)) {
        Res::Ok(v) => v as i32,
        Res::Err(_) => 0,
    }
}
"#,
    );
    assert!(
        missing_try.is_err(),
        "soundness control: dropping live Buf on `?` with no Ctx in scope MUST be refused, got {missing_try:?}"
    );
}

/// E2E proof that `format_args!` inside an automatic `DropWith<C>` body (both directly and inside
/// a closure — matching the exact shape of the `blaze-own` `DropWith` tests) builds through
/// `blaze-body-lower -> blaze-body-drops -> blaze-body-build`, executes natively, formats the
/// exact expected UTF-8 strings (literal-only, `{}` / `{:?}` / `{:x}`, and dynamic width `{:w$}`),
/// AND runs all automatic `DropWith` teardowns cleanly!
#[test]
fn auto_drop_with_format_args_literal_formatted_width_and_closure_runs_end_to_end() {
    let src = r#"#![feature(no_core, lang_items, rustc_attrs)]
#![no_core]
#![no_main]
#![allow(internal_features)]

#[lang = "sized"]
pub trait Sized {}

#[lang = "copy"]
pub trait Copy {}

impl Copy for bool {}
impl Copy for u8 {}
impl Copy for u16 {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for usize {}
impl<T: ?Sized> Copy for *const T {}
impl<T: ?Sized> Copy for *mut T {}
impl<T: ?Sized> Copy for &T {}

#[lang = "fn_once"]
pub trait FnOnce<Args> {
    type Output;
    extern "rust-call" fn call_once(self, args: Args) -> Self::Output;
}

#[lang = "fn_mut"]
pub trait FnMut<Args>: FnOnce<Args> {
    extern "rust-call" fn call_mut(&mut self, args: Args) -> Self::Output;
}

#[lang = "fn"]
pub trait Fn<Args>: FnMut<Args> {
    extern "rust-call" fn call(&self, args: Args) -> Self::Output;
}

#[lang = "unsafe_cell"]
#[repr(transparent)]
pub struct UnsafeCell<T> {
    value: T,
}

impl<T> UnsafeCell<T> {
    pub const fn new(value: T) -> Self { Self { value } }
    pub const fn get(&self) -> *mut T { &self.value as *const T as *mut T }
}

pub struct Counter { val: UnsafeCell<u32> }
impl Counter {
    pub const fn new() -> Self { Self { val: UnsafeCell::new(0) } }
    pub fn get(&self) -> u32 { unsafe { *self.val.get() } }
    pub fn inc(&self, by: u32) { unsafe { *self.val.get() = *self.val.get() + by; } }
}

#[blaze::drop_with]
pub trait DropWith<C>: Sized {
    fn drop_with(self, ctx: C);
}

pub struct Ctx { pub drops: Counter }

#[blaze::linear]
pub struct Buf { pub id: u32 }

impl<'a> DropWith<&'a Ctx> for Buf {
    fn drop_with(self, ctx: &'a Ctx) {
        ctx.drops.inc(self.id);
    }
}

#[rustc_builtin_macro]
macro_rules! format_args {
    ($fmt:expr) => {{ /* compiler built-in */ }};
    ($fmt:expr, $($args:tt)*) => {{ /* compiler built-in */ }};
}

pub struct OutBuf {
    pub data: [u8; 64],
    pub len: usize,
}

impl OutBuf {
    pub fn new() -> Self { Self { data: [0u8; 64], len: 0 } }
    pub fn push(&mut self, b: u8) {
        if self.len < 64 {
            self.data[self.len] = b;
            self.len = self.len + 1;
        }
    }
    pub fn push_dec(&mut self, mut v: u32) {
        let mut tmp = [0u8; 10];
        let mut n: usize = 0;
        if v == 0 {
            self.push(b'0');
            return;
        }
        while v > 0 {
            tmp[n] = b'0' + (v % 10) as u8;
            v = v / 10;
            n = n + 1;
        }
        while n > 0 {
            n = n - 1;
            self.push(tmp[n]);
        }
    }
    pub fn push_hex(&mut self, mut v: u32, min_w: usize) {
        let mut tmp = [0u8; 8];
        let mut n: usize = 0;
        if v == 0 {
            tmp[0] = b'0';
            n = 1;
        } else {
            while v > 0 {
                let d = (v & 0xF) as u8;
                tmp[n] = if d < 10 { b'0' + d } else { b'a' + (d - 10) };
                v = v >> 4;
                n = n + 1;
            }
        }
        let mut pad = if min_w > n { min_w - n } else { 0 };
        while pad > 0 {
            self.push(b'0');
            pad = pad - 1;
        }
        while n > 0 {
            n = n - 1;
            self.push(tmp[n]);
        }
    }
    pub fn eq_bytes(&self, want: &[u8]) -> bool {
        if self.len != want.len() {
            return false;
        }
        let mut i: usize = 0;
        while i < self.len {
            if self.data[i] != want[i] {
                return false;
            }
            i = i + 1;
        }
        true
    }
}

pub mod fmt {
    use super::OutBuf;
    pub trait Display { fn fmt(&self, out: &mut OutBuf); }
    pub trait Debug { fn fmt(&self, out: &mut OutBuf); }
    pub trait LowerHex { fn fmt(&self, out: &mut OutBuf, width: usize); }

    impl Display for u32 {
        fn fmt(&self, out: &mut OutBuf) { out.push_dec(*self); }
    }
    impl Debug for u32 {
        fn fmt(&self, out: &mut OutBuf) {
            out.push(b'[');
            out.push_dec(*self);
            out.push(b']');
        }
    }
    impl LowerHex for u32 {
        fn fmt(&self, out: &mut OutBuf, width: usize) { out.push_hex(*self, width); }
    }

    #[lang = "format_arguments"]
    pub struct Arguments<'a> {
        pub template: *const u8,
        pub args: *const rt::Argument<'a>,
    }

    pub mod rt {
        use super::OutBuf;
        #[lang = "format_argument"]
        pub struct Argument<'a> {
            pub value: &'a u8,
            pub kind: u32,
            pub count: u16,
        }

        impl Argument<'_> {
            pub fn new_display<T: super::Display>(x: &T) -> Argument<'_> {
                Argument { value: unsafe { &*(x as *const T as *const u8) }, kind: 1, count: 0 }
            }
            pub fn new_debug<T: super::Debug>(x: &T) -> Argument<'_> {
                Argument { value: unsafe { &*(x as *const T as *const u8) }, kind: 2, count: 0 }
            }
            pub fn new_lower_hex<T: super::LowerHex>(x: &T) -> Argument<'_> {
                Argument { value: unsafe { &*(x as *const T as *const u8) }, kind: 3, count: 0 }
            }
            pub fn from_usize(x: &usize) -> Argument<'_> {
                Argument { value: unsafe { &*(x as *const usize as *const u8) }, kind: 9, count: *x as u16 }
            }
        }
    }

    pub fn render(a: Arguments<'_>, out: &mut OutBuf) {
        let args_bits = a.args as usize;
        if (args_bits & 1) == 1 {
            let len = args_bits >> 1;
            let mut i: usize = 0;
            while i < len {
                out.push(unsafe { *a.template.add(i) });
                i = i + 1;
            }
            return;
        }
        let mut tp = a.template;
        let mut next_arg: usize = 0;
        loop {
            let tag = unsafe { *tp };
            tp = unsafe { tp.add(1) };
            if tag == 0 {
                break;
            }
            if tag < 0x80 {
                let mut i: usize = 0;
                let n = tag as usize;
                while i < n {
                    out.push(unsafe { *tp.add(i) });
                    i = i + 1;
                }
                tp = unsafe { tp.add(n) };
            } else {
                let mut width: usize = 0;
                if (tag & 1) != 0 {
                    tp = unsafe { tp.add(4) };
                }
                if (tag & 2) != 0 {
                    let lo = unsafe { *tp } as u16;
                    let hi = unsafe { *tp.add(1) } as u16;
                    let w = (lo | (hi << 8)) as usize;
                    tp = unsafe { tp.add(2) };
                    width = if (tag & 16) != 0 {
                        unsafe { (*a.args.add(w)).count as usize }
                    } else {
                        w
                    };
                }
                if (tag & 4) != 0 {
                    tp = unsafe { tp.add(2) };
                }
                let entry = unsafe { &*a.args.add(next_arg) };
                next_arg = next_arg + 1;
                let val = unsafe { *(entry.value as *const u8 as *const u32) };
                if entry.kind == 1 {
                    <u32 as Display>::fmt(&val, out);
                } else if entry.kind == 2 {
                    <u32 as Debug>::fmt(&val, out);
                } else if entry.kind == 3 {
                    <u32 as LowerHex>::fmt(&val, out, width);
                }
            }
        }
    }
}

fn call_closure<F: Fn() -> bool>(f: F) -> bool {
    f()
}

fn run_drop_with_fmt(cx: &Ctx) -> bool {
    let _b = Buf { id: 10 };
    // 1. Literal-only format_args! inside a DropWith body.
    let mut o1 = OutBuf::new();
    fmt::render(format_args!("hello"), &mut o1);
    if !o1.eq_bytes(b"hello") {
        return false;
    }
    // 2. Display + Debug + dynamic width LowerHex inside a DropWith body.
    let (x, y, z, w) = (42u32, 7u32, 255u32, 4usize);
    let mut o2 = OutBuf::new();
    fmt::render(format_args!("x={}, y={:?}, z={:w$x}", x, y, z, w), &mut o2);
    if !o2.eq_bytes(b"x=42, y=[7], z=00ff") {
        return false;
    }
    // 3. Closure inside a DropWith body using format_args! + its own DropWith value!
    call_closure(|| {
        let _inner = Buf { id: 32 };
        let k = 99u32;
        let mut o3 = OutBuf::new();
        fmt::render(format_args!("c={}", k), &mut o3);
        o3.eq_bytes(b"c=99")
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let cx = Ctx { drops: Counter::new() };
    if !run_drop_with_fmt(&cx) {
        return 1;
    }
    // Both outer Buf(10) and closure Buf(32) auto-dropped => 42!
    cx.drops.get() as i32
}
"#;
    let files = [SourceFile { path: "src/main.rs", text: src }];
    let got = run(&files, "src/main.rs", None, NEW, blaze_own::testing::heap().shared())
        .map_err(|e| format!("{e}").replace('\n', " "));
    assert!(
        got == Ok(42),
        "expected DropWith + format_args! (literal, formatted+width, closure) E2E => 42: {got:?}"
    );
}
