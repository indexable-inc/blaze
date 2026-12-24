// Everything else, for who wants to know. Each line leads to the test or the code that shows it, at one commit, so that the line stays right.
{
const AT = 'https://github.com/indexable-inc/blaze/blob/4a7f5171/', L = 'compiler/src/rust/tests/', P = 'compiler/src/project/';
// What it looks like, what it does, what one has to add to be fair, where it is shown
const ALL = {
  'The language': [
    ['Result<File, Missing | Denied>', 'List the possible errors directly in the return type. Here, opening a file can fail because it’s missing or access was denied.', '', L + 'unions.zig#L17'],
    ['Result<File, _>', 'Let the compiler infer the error type.', 'Mutually recursive functions need explicit error types.', L + 'unions.zig#L65'],
    ['#[blaze::linear]', 'The compiler rejects paths that drop a linear value without consuming it.', 'Closures and async functions can’t hold these values yet.', L + 'linear.zig#L275'],
    ['#![blaze::limit(alloc, panic)]', 'Forbid allocation and panics across a module.', 'The compiler takes trusted functions at their word.', L + 'effects.zig#L7'],
    ['a + b', 'Integer overflow stops the program, even in an optimised build.', '', L + 'safe.zig#L449'],
    ['.where(.size > 10k)', 'Keep rows whose size exceeds 10,000. The dot refers to the current row.', '', L + 'row.zig#L55'],
    ['.Some(1)', 'Blaze infers which type the variant belongs to from the surrounding code.', '', L + 'row.zig#L41'],
    ['inline for f in fields_of::<T>()', 'The compiler expands the loop once for each field of the type.', '', L + 'comptime.zig#L357'],
    ['unsafe(ptr) { }', 'Allow unsafe pointer operations in this block. Other safety checks still apply.', '', L + 'safe.zig#L99'],
    ['match shape { }', 'Add a variant and the compiler flags every match that needs a new case.', '', L + 'safe.zig#L128'],
    ['u7', 'Choose the width of an integer in bits. A u7 holds values from 0 to 127.', 'Support for custom widths is partial.', L + 'body/integers.zig#L3'],
  ],
  'The compiler': [
    ['', 'Blaze has its own optimiser, code generator and linker. You can use it without installing LLVM or a C toolchain.', 'The compiler is written in Zig.', 'compiler/README.md#L4'],
    ['', 'Blaze checks the emitted machine code for instructions that read the wrong value from a register or stack slot.', '', 'compiler/src/codegen/regalloc_check.zig#L1'],
    ['', 'The tests compare incremental builds with clean builds, byte for byte.', 'Coverage includes sample programs and one of our own tools.', L + 'native_edits.zig#L109'],
    ['', 'In this test, checking an edit to one function costs about the same in a program ten times as large.', 'The test measures checking time only.', P + 'program_image.zig#L863'],
    ['', 'Cross-compile for macOS, Linux or Windows from any supported host.', 'Targets include Apple silicon, Linux on ARM64 and x86-64, and Windows on x86-64.', P + 'commands.zig#L2828'],
    ['', 'Blaze tries a suggested fix and checks that the edited code compiles before offering it.', '', P + 'recheck.zig#L109'],
  ],
  'Tests': [
    ['blaze test', 'After an edit, rerun tests that can call the code you changed, even indirectly.', 'Available on the development branch. The release at the time of the test still ran the full suite.', P + 'commands.zig#L3141'],
    ['sleep(1 h)', 'An hour passes on a simulated clock without an hour’s wait. A seed controls randomness and threads run in a fixed order.', 'Direct calls to C or the operating system can bypass the simulation.', P + 'passed.rs#L174'],
    ['blaze test --weak', 'Introduce small changes to the code and report which ones the tests missed.', 'Checks up to 50 sites at a time.', P + 'weak.zig#L334'],
    ['', 'When a simulation crashes, use the seed it prints to reproduce the run.', 'The program must get its external inputs from the simulator.', 'packages/sim-test/src/tests/simtest.bl#L175'],
    ['', 'The simulator shrinks a failing input while preserving the failure.', '', 'packages/sim/src/kept/tests.bl#L83'],
    ['', 'Try different thread schedules and replay the one that caused a failure.', 'The search stops at a preset limit.', 'packages/check/src/lib.bl#L1'],
  ],
  'Tools and compatibility': [
    ['blaze run --caps parser=none', 'Revoke all permissions for the parser package. Other packages keep theirs.', '', P + 'caps.zig#L173'],
    ['blaze sig', 'Inspect the errors and effects of a function, including those the compiler inferred.', '', 'compiler/src/cli/sig_cmd.zig#L194'],
    ['blaze merge-file', 'Merge changes by matching functions and types across versions.', '', P + 'merge.zig#L88'],
    ['blaze know', 'Look up notes about the code. Blaze hides a note when the code contradicts it.', '', 'compiler/src/know/mod.zig#L283'],
    ['', 'Programs run from GitHub need explicit permission to use the network.', 'Requires macOS or Linux 6.2 or later.', P + 'commands.zig#L2553'],
    ['', 'Blaze can build many Rust crates and runs their build scripts and macros in a sandbox.', 'The compatibility suite includes ripgrep.', 'compiler/tools/ci/ecosystem.json#L25'],
  ],
  'Still in development': [
    ['', 'Stop runaway tests after a fixed amount of work. A slower machine should reach the same stopping point.', '', 'compiler/src/rust/code/eval.zig#L283'],
    ['Table<Sailor>', 'Store each field in its own column with the proposed Table syntax.', 'The columns package already supports column storage.', 'compiler/design/tables.md'],
    ['', 'Apply a set of edits to the project as one transaction.', 'Git still stores the source files.', 'compiler/design/code-store.md'],
    ['', 'Upgrade existing projects automatically as the language evolves, so they can share one edition.', '', 'compiler/design/one-blaze.md'],
    ['', 'Compile a project with multiple source files to WebAssembly.', '', 'packages/site-web/guides/usage.md'],
  ],
};
const box = document.querySelector('#rest .all'), b = document.querySelector('#rest button'), el = (n, t, k) => { const e = document.createElement(n); if (t) e.textContent = t; if (k) e.className = k; return e; };
const fill = () => { for (const [name, rows] of Object.entries(ALL)) { const s = el('section'); s.append(el('h3', name)); const l = el('ul'); for (const [code, what, but, where] of rows) { const r = el('li'), c = el('pre', code), w = el('p', what), a = el('a', where.includes('/tests/') || /tests\.bl|simtest/.test(where) ? 'View test' : where.endsWith('.md') || where.includes('.md#') ? 'Read notes' : 'View source'); a.href = AT + where; a.setAttribute('aria-label', `${a.textContent}: ${what}`); const n = el('p', but ? but + ' ' : '', 'but'); n.append(a); if (code) Stage.ink?.(c); r.append(c, w, n); l.append(r); } s.append(l); box.append(s); } };
b.onclick = () => { if (!box.children.length) fill(); box.hidden = !box.hidden; b.setAttribute('aria-expanded', String(!box.hidden)); b.textContent = box.hidden ? 'Show features and limits' : 'Hide features and limits'; };
window.Rest = ALL;
}
