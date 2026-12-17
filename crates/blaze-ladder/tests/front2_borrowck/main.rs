//! Consolidated borrow-checking, regions, captures, and drop-lifetime integration tests.

mod front2_arm_temporaries;
mod front2_borrow_async_closure;
mod front2_borrow_joined;
mod front2_borrow_moves;
mod front2_borrow_reads;
mod front2_borrow_self_name;
mod front2_borrow_temps;
mod front2_borrow_unified;
mod front2_borrows;
mod front2_borrows_b11;
mod front2_borrows_b13;
mod front2_borrows_b14;
mod front2_borrows_b15;
mod front2_borrows_calls;
mod front2_borrows_derived;
mod front2_borrows_drop_lifetimes;
mod front2_borrows_hello_shape;
mod front2_borrows_nested;
mod front2_borrows_static_param;
mod front2_borrows_tempo;
mod front2_captures_kind;
mod front2_captures_places;
mod front2_captures_send;
mod front2_captures_tempo_shapes;
mod front2_if_temporaries;
mod front2_interior_liveness;
mod front2_linear;
mod front2_needs_drop;
mod front2_precise_capture_borrows;
mod front2_region_rules;

#[path = "../support/assertions.rs"]
mod assertions;
use assertions::{must_err, must_ok, must_some};
