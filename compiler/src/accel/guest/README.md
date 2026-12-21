# Guest test batches on Apple silicon

## Where it stands

The [batch API](../sfi_test_runner.zig) works independently of CLI routing.
Compile with `aarch64.compileModule(a, &lowered.module, .guest)` and pass the
unpatched result to `sfi_test_runner.runGuestTests(a, &compiled, lowered.test_fns.items, timeout_ms)`.
Release the report with `deinit()`. Outcomes correspond to input indices.
Send only `.worker` entries to a separate process and preserve the reason.
A trap fails even a test marked `should_panic`. A watchdog timeout is separate.

The [translator](translate.zig) walks reachable native instructions. It uses
ordinary registers for Guest SP and LR so the signal handler always has a
host stack. Returns dispatch by continuation ID. Indirect calls compare the
projected address against address-taken functions and vtable relocations.
This avoids placing MAP_JIT inside the data reservation. It can reject a test
when another address-taken function needs Worker. The [verifier](verify.zig)
checks the final words including every back-edge watchdog before publication.

## Measurements on 2026-12-21

Mac, six performance cores, Zig 0.17.1 Debug. From `compiler/` run

```sh
export PATH=~/.local/zig:$PATH
export BLAZE_GUEST_FIXTURES=/private/tmp/claude-501/s/307694864028/scratchpad
BLAZE_GUEST_INVENTORY=1 zig build test -Dfilter='Guest fixtures' -Dfilter=SfiTestPool --summary all
zig build test -j6 --summary all && zig fmt --check .
zig build check
zig build check -Dtarget=x86_64-linux-gnu
zig build check -Dtarget=x86_64-windows-gnu
```

The [fixture timer](fixtures.zig) includes translation, pool setup, execution
and teardown after native compilation. Each batch starts with a fresh pool.
The focused run passed 23 checks. All 500 manytests passed in 1.458 ms.
Crashtest took 0.913250 ms in one process. a_ok, c_after and e_last passed.
b_null and d_overflow failed. The full run measured 2.060875 ms and
22.549292 ms respectively. It passed 1,259 checks and skipped five x86 tests.
Formatting and both cross-target checks passed. Cross-target execution was
not tested. With the fixture variables unset, `zig build test-bench` passed
132 and skipped four including the three opt-in Guest tests and a bulk benchmark.

The previous CLI dispatched zero ordinary Rust tests to SFI. There was no
comparable pre-change eligibility measurement. The [inventory](inventory.zig)
uses the e2e Rust test selections, including a reconstruction of the generated
runtime cases, and the climb DAG's 23 leaf directories. The sets overlap.

| Selection | Discovered | Compiled | Guest | Guest results | Worker reasons |
| --- | ---: | ---: | ---: | --- | --- |
| E2e | 83 | 83 | 40 | 39 passed, one expected timeout | 28 raw syscalls, 11 indirect calls, four unsupported opcodes |
| Leaves | 391 | 45 | 8 | Eight passed | 26 foreign calls, six raw syscalls, four unsupported opcodes, one indirect call |

Fifteen leaves were blocked. Registry sources were missing for glob, itoa,
log, memchr, textwrap, unicode-ident and zmij. Lowering reported unknown
functions in anyhow, crossbeam-utils, regex-syntax, rustversion, scopeguard
and simdutf8, and unsupported constructs in lexopt and libc. Discovered counts
exclude suites that could not load. No eligibility is inferred for uncompiled tests.

## Limits

* CLI default routing, Worker replacement and removal of the old SFI entry points remain outside this change. No CLI timing was measured.
* Eight embedded tests compare directly with native outcomes. Differential coverage of every runtime program, broad SIMD coverage and a complete isolation proof remain open. [Single-bit checks](mutations.zig) exercise the call and crash fixtures only.
* [Heap](heap.zig) calls are bounded to 4 MiB and 4,096 allocation records per test. Non-top frees reclaim storage at reset. The allocator uses a fresh anonymous mapping. Stack and globals each clear 64 KiB per test. Dirty-page-only reset remains open.
* Captured output is unavailable through this API. Raw syscalls, unresolved indirect targets and unsupported instructions require Worker. Some panic and allocator recognition depends on compiler emission patterns. The separate Guard4g wire format remains intact.
