// The twin: the same test leaves out a fault kind its folder can meet, a failed effect.
#![feature(macro_attr)]
use blaze_runtime::{Cx, fs::{Dir, ReadOnly}};

#[blaze_runtime::test(without(IoFailures))]
fn reads_a_ledger(_cx: &Cx, data: Dir<ReadOnly>) {
    let _ = data;
}
