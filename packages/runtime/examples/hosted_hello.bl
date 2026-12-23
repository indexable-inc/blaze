//! The hosted hello with both sides in one process, for measuring what it executes
//! (crates/blaze-cli/tests/ladder/README.md, "What the hosted hello executes"): the program is
//! the owner's hello under `#[blaze_runtime::main]`, exactly as `blaze run` compiles it, and the host is
//! a [`Hosting`] over a simulated world, standing in for the driver inside `blaze`. The host
//! calls the program's `blaze_hosted_start` with its table, as `blaze run` does; a debugger
//! counts every function between that call and its return.

#![feature(macro_attr)]

use blaze_wire::HostTable;
use blaze_runtime::{Io, hosting::Hosting};

mod program {
    use blaze_runtime::{Cx, entry::Error, out::Out};

    #[blaze_runtime::main]
    pub fn main(cx: &Cx, out: Out) -> Result<(), Error> {
        out.line(cx, "Hello, world!")?;
        Ok(())
    }
}

// SAFETY: the single #[blaze_runtime::main] above exports this symbol with this C ABI and signature.
unsafe extern "C" {
    /// The program's hosted start, made by `#[blaze_runtime::main]` above.
    fn blaze_hosted_start(table: *const HostTable) -> i32;
}

/// The host's side, outside the measured stretch: a world, the host over it, the call.
#[inline(never)]
fn host(heap: blaze_runtime::mem::Heap) -> (i32, Option<Vec<u8>>) {
    let io = Io::sim(1);
    // No grant: `out` fills itself (D104; `Kind::fills_itself`), so the host answers it unasked.
    let hosting = Hosting::new(io.clone(), vec![String::from("hello")], Vec::new(), 4096, heap.shared());
    let table = hosting.table();
    // SAFETY: the aligned local table and its boxed host outlive this synchronous call.
    // Only this guest uses the host's exchange, and it keeps no pointers after return.
    let status = unsafe { blaze_hosted_start(&raw const table) };
    (status, io.script(|host| host.out.clone()))
}

fn main() -> blaze_runtime::entry::Exit {
    // The host's heap is a grant runtime's entry hands its `main` (D120), as the program's is.
    blaze_runtime::entry::run_with_heap(blaze_runtime::entry::Os::process(), |_cx, _io, heap| {
        let (status, out) = host(heap);
        let out = out.ok_or("hosted hello lost its simulated host")?;
        println!("hosted hello: status {status}, the host's standard output holds {:?}", String::from_utf8_lossy(&out));
        if status != 0 {
            return Err("hosted hello returned a nonzero status");
        }
        if out != b"Hello, world!\n" {
            return Err("hosted hello did not write the expected line");
        }
        Ok(())
    })
}
