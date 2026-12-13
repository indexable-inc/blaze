#![feature(default_field_values, type_info)]

use core::mem::type_info::{Type, TypeKind};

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
    let table = wrap(ENTRIES);
    let disabled = Table { row: None, enabled: false };
    assert!(EMPTY.enabled && table.enabled && !disabled.enabled);
    assert!(GUARD_IS_STRUCT);
    assert!(<Guard as Value>::value(&Guard { value: 42 }) == 42);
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
    use Token::{Bright, Cached as Hit, Dim};
    use crate::muted as check;
    let check = check(Hit) && check(Dim) && !check(Bright);
    assert!(check);
    helper::check_local_lengths_and_defaults();
    helper::check_projected_field();
    println!("hello");
    println!("{}{}", concat!(stringify!(sum), " = "), format_args!("{}", x));
}
