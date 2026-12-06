//! Drop counts that blaze-own's tests saw wrong on the branch-built blaze (dedup-1127, logs
//! `test-13-crates_blaze-own.log`), each reduced to a `no_core` program run whole for a status
//! computed through the count:
//!
//! - `tests::make_try_forms_fail_cleanly_at_every_allocation`: "allocation #2 of 8 bytes still
//!   live" when allocation #3 is refused. The program there is
//!   `Vec::try_from_in([Box::try_new_in(4, alloc)?, Box::try_new_in(5, alloc)?], alloc)?`: the
//!   second operand's `?` leaves the array literal after the first operand was made, and the
//!   Reference ("Destructors", "Temporary scopes" and "Drop scopes": an operand already
//!   evaluated is dropped when the expression is left early) drops that first box.
//!   [`an_array_operand_made_before_an_early_return_is_dropped`] is the shape with the `?`
//!   written out as its `return`; the tuple and struct-literal rows are the same class.
//! - `thin_arc::tests::zst_drop_count`, `thin_vec::tests::zst_drop_counts`,
//!   `csr::tests::csr_zst_values_work_and_drop_cleanly`,
//!   `csr::tests::csr_push_row_rolls_back_and_drops_on_iterator_panic` (each "left: 0"): the
//!   count is a `static` of the test fn's body, bumped by a `Drop` impl declared beside it and
//!   read by the test fn. [`a_body_static_bumped_by_a_drop_impl_beside_it_is_the_one_read`].

use blaze_ladder::refusal::SourceFile;
use blaze_ladder::run::NewFront;

const NEW: NewFront<'static> = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: blaze_build::OverflowChecks::On };

const PRELUDE: &str = include_str!("../../../../blaze-cli/tests/ladder/front2/x0-async-01/src/prelude.rs");

const HEAD: &str = "#![feature(no_core, lang_items, intrinsics, rustc_attrs, unboxed_closures)]
#![no_core]
#![no_main]
#![allow(internal_features)]

mod prelude;
use prelude::*;

struct Guard {
    id: u32,
    log: *mut u32,
}

impl Drop for Guard {
    fn drop(&mut self) {
        unsafe {
            *self.log = *self.log + self.id;
        }
    }
}

fn guard(id: u32, log: *mut u32) -> Guard {
    Guard { id, log }
}

fn refused() -> bool {
    true
}
";

fn run(main: &str) -> Result<u8, String> {
    let text = [HEAD, main].concat();
    let files = [
        SourceFile { path: "src/main.rs", text: &text },
        SourceFile { path: "src/prelude.rs", text: PRELUDE },
    ];
    blaze_ladder::run::run(&files, "src/main.rs", None, NEW, blaze_own::testing::heap().shared())
        .map_err(|e| format!("{e}").replace('\n', " "))
}

/// `[made, { return }]`: the made operand is dropped once on the way out; nothing else is.
/// Status 3: the early return was taken and guard 1 alone dropped (2 is never made).
#[test]
fn an_array_operand_made_before_an_early_return_is_dropped() {
    let got = run("
fn two(log: *mut u32) -> Option<[Guard; 2]> {
    Some([guard(1, log), {
        if refused() {
            return None;
        }
        guard(2, log)
    }])
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut drops = 0u32;
    let p = &mut drops as *mut u32;
    let got = two(p);
    let returned_early = match got {
        Some(_) => 0,
        None => 2,
    };
    returned_early + drops as i32
}
");
    assert_eq!(got, Ok(3));
}

/// The same class in a tuple and a struct literal: status 1 + 4 = 5.
#[test]
fn tuple_and_struct_operands_made_before_an_early_return_are_dropped() {
    let got = run("
struct Pair {
    a: Guard,
    b: Guard,
}

fn tuple(log: *mut u32) -> Option<(Guard, Guard)> {
    Some((guard(1, log), {
        if refused() {
            return None;
        }
        guard(2, log)
    }))
}

fn pair(log: *mut u32) -> Option<Pair> {
    Some(Pair { a: guard(4, log), b: {
        if refused() {
            return None;
        }
        guard(8, log)
    } })
}

#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    let mut drops = 0u32;
    let p = &mut drops as *mut u32;
    let _ = tuple(p);
    let _ = pair(p);
    drops as i32
}
");
    assert_eq!(got, Ok(5));
}

/// A `static mut` of `main`'s body, bumped by the `Drop` impl of a struct declared in the same
/// body, read by `main`: one static (the Reference, "Item declarations"). Status 3: three drops.
#[test]
fn a_body_static_bumped_by_a_drop_impl_beside_it_is_the_one_read() {
    let got = run("
#[unsafe(no_mangle)]
pub extern \"C\" fn main() -> i32 {
    static mut DROPS: u32 = 0;
    struct Counted;
    impl Drop for Counted {
        fn drop(&mut self) {
            unsafe {
                let p = &raw mut DROPS;
                *p = *p + 1;
            }
        }
    }
    {
        let _a = Counted;
        let _b = Counted;
        let _c = Counted;
    }
    unsafe {
        let p = &raw mut DROPS;
        *p as i32
    }
}
");
    assert_eq!(got, Ok(3));
}
