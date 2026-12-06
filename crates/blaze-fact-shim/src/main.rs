//! Multi-call fact shim binary (`cargo`, `pkg-config`, `pkgconf`, `rustc`, `sw_vers`)
//! (`blaze_build_script::fact_shim::PROGRAMS`).
//!
//! Answers only from the pins file, static probe table, or parent `ProbeRpcServer` that blaze's
//! native runner wrote for the run and refuses anything else with exit 127 naming the program and
//! its arguments; it never runs the machine's tool. Shipped beside `blaze`; `blaze` copies it into
//! its native work folder at the command's start (`blaze_proc_macro::native_facts::place_shim`).
#![forbid(unsafe_code)]

fn main() {
    // The program's entry: the one place this process's heap is taken (D102).
    let code = blaze_fact_shim::shim_main(blaze_own::Heap::process());
    std::process::exit(code);
}
