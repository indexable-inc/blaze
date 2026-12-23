//! blaze's `cargo fmt` as a binary taking the arguments after `fmt`, for the parity harness to
//! run before `blaze fmt` dispatches to it.

#![forbid(unsafe_code)]

fn main() {
    // The program's entry: the one place the process's heap is taken (`Heap::process`).
    let alloc = blaze_own::Heap::process().alloc();
    std::process::exit(blaze_fmt::cargo_fmt::main(
        std::env::args().skip(1).collect(),
        alloc,
    ));
}
