#![feature(allocator_api, default_field_values, type_info)]

use core::any::TypeId;
use core::future::Future;
use core::mem::type_info::{Type, TypeKind};
use core::pin::Pin;
use core::task::{Context, Poll, Waker};
use core::{f32, f64};

macro_rules! make_sum {
    ($name:ident) => {
        fn $name() -> i32 {
            helper::add_two!(2)
        }
    };
}

make_sum!(sum);

macro_rules! run_add_two {
    () => {{
        use helper::add_two;
        fn input() -> i32 {
            2
        }
        add_two!(input())
    }};
}

fn via_import() -> i32 {
    run_add_two!()
}

fn check_float_constants() {
    let log: f64 = f64::consts::LOG2_10;
    let half_pi: f32 = f32::consts::FRAC_PI_2;
    assert!(log > 3.32f64 && log < 3.33f64);
    assert!(half_pi > 1.57f32 && half_pi < 1.58f32);
}

// Exercise the formatted panic in blaze_mem::frame::refuse_unmapped, including
// the pointer capture and the owned backtrace temporary.
#[cold]
fn refuse_unmapped(outer: *const Table, starting: u32) -> ! {
    panic!(
        "task {starting} inside {outer:p}: {}\ntask {starting} starts at:\n{}",
        if outer.addr() < LOWEST { "unmapped" } else { "misaligned" },
        std::backtrace::Backtrace::force_capture()
    )
}

const LOWEST: usize = 1 << 16;

enum Token {
    Cached,
    Dim,
    Bright,
}

fn muted(token: Token) -> bool {
    use Token as T;
    use T::{Bright as Lit, *};
    match token {
        Lit => false,
        Cached | Dim => true,
    }
}

struct Walker<H, S>(H, S);

impl<H, S> Walker<H, S> {
    fn walk_ty(&self, t: usize, make: bool) -> usize {
        // The block item shadows the second impl parameter in types, calls and patterns.
        enum S {
            Visit(usize),
            Make(usize, usize),
        }
        let step: S = if make { S::Make(t, 2) } else { S::Visit(t) };
        match step {
            S::Visit(t) => t,
            S::Make(t, nkids) => t + nkids,
        }
    }

    fn scoped_import(&self, value: S) -> S {
        {
            use crate::Token as S;
            let token: S = S::Bright;
            assert!(!muted(token));
        }
        let restored: S = value;
        restored
    }
}

const PAIR: usize = 1 + 1;
const NAMES: [&str; PAIR] = ["a", "b"];
const KEYS: &[&str] = &NAMES;
const COUNT: usize = KEYS.len() + 1;
static ENTRIES: [i32; COUNT] = [1, 2, 3];
const VALUES: [i32; ENTRIES.len() + 1] = [1, 2, 3, 4];

type Row = [i32; ENTRIES.len()];
struct Table {
    row: Option<Row>,
    enabled: bool = true,
}

const EMPTY: Table = Table { row: None, .. };

fn wrap(row: Row) -> Table {
    Table { row: Some(row), .. }
}

struct Guard {
    value: u32,
}

trait Value {
    fn value(&self) -> u32;
}

impl Value for Guard {
    fn value(&self) -> u32 {
        self.value
    }
}

// Like LazyProgram, this has a default type and a deferred array field length.
// Settling the length replays the impl header and must register Drop only once.
struct CountDrop<'a, T = u8>(&'a mut u32, T, [u8; ENTRIES.len()]);

impl<'a, T> Drop for CountDrop<'a, T> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

trait Probe {}
impl Probe for u8 {}

const GUARD_IS_STRUCT: bool = match Type::of::<Guard>().kind {
    TypeKind::Struct => true,
    _ => false,
};

struct Width<const N: usize = COUNT>;

impl<const N: usize> Width<N> {
    fn last(self, row: [i32; N]) -> i32 {
        row[N - 1]
    }
}

fn width() -> Width {
    Width::<COUNT>
}

fn explicit_width(value: Width<COUNT>) -> Width<{ KEYS.len() + 1 }> {
    value
}

fn find_ref<const N: usize>(flush: bool) -> Option<u32> {
    let mut found = [None; N];
    if flush {
        return found.into_iter().flatten().next();
    }
    found[0] = Some(42u32);
    found[0]
}

trait Graph {
    fn deps(&self) -> impl Iterator<Item = usize> + '_;
}

struct G;

impl Graph for G {
    fn deps(&self) -> impl Iterator<Item = usize> + '_ {
        0..2
    }
}

fn first_dep(g: &impl Graph) -> Option<usize> {
    g.deps().next()
}

trait RunOne {
    async fn run(&self, row: u32, output: &mut u32) -> Result<u32, ()>;
}

struct Runner;

impl RunOne for Runner {
    async fn run(&self, row: u32, output: &mut u32) -> Result<u32, ()> {
        *output = row + 1;
        Ok(row)
    }
}

struct Running<'a> {
    child: Pin<std::boxed::Box<dyn Future<Output = Result<(u32, u32), ()>> + 'a>>,
}

fn ask<'a, R: RunOne>(runs: &'a R, running: &mut std::vec::Vec<Running<'a>>) {
    // As in OneEach::ask, infer the concrete future before erasing it at
    // the field initializer. Only the trait signature is visible at the await.
    let child = std::boxed::Box::pin_in(async move {
        let mut output = 0;
        let how = runs.run(41, &mut output).await?;
        Ok((how, output))
    }, *running.allocator());
    running.push(Running { child });
}

// Eight shallow forks reach 256 specializations of one leaf. Each fork
// appends one bit to the size of an alignment-one type, so no two leaves
// can be merged. The recursive edge at each leaf must reuse that instance.
fn leaf<T>(expected: usize) -> usize {
    if expected == 0 {
        return core::mem::size_of::<T>();
    }
    assert!(leaf::<T>(0) == expected);
    1
}

macro_rules! fork {
    ($name:ident, $next:ident) => {
        fn $name<T>(size: usize) -> usize {
            $next::<[T; 2]>(size * 2) + $next::<([T; 2], u8)>(size * 2 + 1)
        }
    };
}

fork!(fork1, leaf);
fork!(fork2, fork1);
fork!(fork3, fork2);
fork!(fork4, fork3);
fork!(fork5, fork4);
fork!(fork6, fork5);
fork!(fork7, fork6);
fork!(fork8, fork7);

#[cfg(not(unix))]
compile_error!("the Stage 1 smoke requires a Unix target");

fn main() {
    assert!(cfg!(unix));
    let _ = env!("CARGO_PKG_NAME");
    let _ = option_env!("CARGO_PKG_VERSION");
    let _ = file!();
    let _ = module_path!();
    assert!(line!() > 0);
    assert!(column!() > 0);
    let _ = include_str!("Cargo.toml");
    let x = 2 + 2;
    assert!(x == 4);
    assert!(KEYS.len() == 2);
    assert!(ENTRIES[2] == 3);
    assert!(VALUES[3] == x);
    assert!(explicit_width(width()).last(ENTRIES) == 3);
    const LOCAL: &str = "abc";
    let local = Width::<{ LOCAL.len() }>;
    assert!(local.last(ENTRIES) == 3);
    assert!(Width::<{ LOCAL.len() }>.last(ENTRIES) == 3);
    const DEPTH: usize = 2;
    let stack: [Option<&Table>; DEPTH] = [None; DEPTH];
    assert!(stack.len() == 2 && stack[1].is_none());
    assert!(find_ref::<2>(true).is_none());
    assert!(find_ref::<2>(false) == Some(42u32));
    assert!(first_dep(&G) == Some(0usize));
    let mut running = std::vec::Vec::new();
    ask(&Runner, &mut running);
    let mut task = running.pop().unwrap();
    let mut cx = Context::from_waker(Waker::noop());
    assert!(matches!(task.child.as_mut().poll(&mut cx), Poll::Ready(Ok((41, 42)))));
    assert!(fork8::<u8>(1) == 256);
    let table = wrap(ENTRIES);
    let disabled = Table { row: None, enabled: false };
    if !table.enabled {
        refuse_unmapped(&table, 1);
    }
    assert!(EMPTY.enabled && table.enabled && !disabled.enabled);
    assert!(GUARD_IS_STRUCT);
    assert!(<Guard as Value>::value(&Guard { value: 42 }) == 42);
    // type_id_vtable lays out DynMetadata through NonNull<VTable>, whose
    // pointee is an extern type with no ADT definition.
    assert!(const { TypeId::of::<u8>().trait_info_of_trait_type_id(TypeId::of::<dyn Probe>()).is_some() });
    assert!(const { TypeId::of::<u16>().trait_info_of_trait_type_id(TypeId::of::<dyn Probe>()).is_none() });
    let mut count = 0u32;
    {
        let _guard: CountDrop<'_> = CountDrop(&mut count, 0u8, [0u8; 3]);
    }
    assert!(count == 1);
    let mut guard = core::mem::ManuallyDrop::new(Guard { value: 41 });
    let value: &mut u32 = &mut guard.value;
    *value = 42;
    assert!(guard.value == 42);
    if let Some(row) = table.row {
        assert!(row.len() == 3 && row[2] == 3);
    } else {
        panic!();
    }
    assert!(sum() == x);
    assert!(via_import() == x);
    check_float_constants();
    let walker = Walker(0u8, false);
    assert!(walker.walk_ty(40, false) == 40);
    assert!(walker.walk_ty(40, true) == 42);
    assert!(walker.scoped_import(true));
    use Token::{Bright, Cached as Hit, Dim};
    use crate::muted as check;
    let check = check(Hit) && check(Dim) && !check(Bright);
    assert!(check);
    helper::check_local_lengths_and_defaults();
    helper::check_projected_field();
    println!("hello");
    println!("{}{}", concat!(stringify!(sum), " = "), format_args!("{}", x));
}
