//! Automatic `DropWith<C>` elaboration BUILD AND RUN tests.
//!
//! Proves end-to-end live native execution (`blaze-body-lower` -> `blaze-body-flow` ->
//! `blaze-body-drops` -> `blaze-body-build` -> LIR -> machine code -> run) of `#[blaze::linear]`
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
