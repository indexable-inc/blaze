const std = @import("std");
const debug = std.debug;
const mem = std.mem;
const testing = std.testing;
const heap = std.heap;

test "a C main's result is the exit status on Linux" {
    const mono = @import("../mono/mod.zig");
    const prefix = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?];
    for ([_]struct { []const u8, u8 }{
        .{ "fn status()->i32 { 0 }", 0 },
        .{ "fn status()->i32 { let mut i=0; let mut n=0; while i<10 {i=i+1; n=n+i;} n }", 55 },
    }) |row| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{};
        try @import("../compile.zig").single(
            a,
            try mem.concat(
                a,
                u8,
                &.{ prefix, row[0], "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 { status() }" },
            ),
            null,
            &product,
        );
        try @import("../../codegen/tests/linux.zig").expectRun(a, &product.module, product.entry, .{ .code = row[1] });
    }
}

test "a program for Linux loads ALSA of its machine and hears its errors" {
    const mono = @import("../mono/mod.zig");
    const elf64 = @import("../../codegen/elf64.zig");
    const x86_64 = @import("../../codegen/x86_64.zig");
    const aarch64 = @import("../../codegen/aarch64.zig");
    const images = @import("../../codegen/tests/linux.zig");
    // The second block says no library, as a crate whose build script does. Before 0.9.0rc4 `get_channels_max` gave the
    // number back and wrote nothing, and a program without a version would get that one.
    const source = mono.fixture[0..comptime mem.indexOf(u8, mono.fixture, "fn leaf").?] ++
        \\#[link(name = "asound")] unsafe extern "C" { fn snd_pcm_open(pcm: *mut *mut u8, name: *const u8, stream: i32, mode: i32) -> i32; }
        \\unsafe extern "C" {
        \\    fn snd_pcm_hw_params_malloc(to: *mut *mut u8) -> i32;
        \\    fn snd_pcm_hw_params_any(pcm: *mut u8, params: *mut u8) -> i32;
        \\    fn snd_pcm_hw_params_get_channels_max(params: *const u8, to: *mut u32) -> i32;
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    let mut pcm = 0usize as *mut u8;
        \\    let mut params = 0usize as *mut u8;
        \\    let mut channels = 0u32;
        \\    // `?` and `null`.
        \\    let none = [63u8, 0u8];
        \\    let null = [110u8, 117u8, 108u8, 108u8, 0u8];
        \\    unsafe {
        \\        if snd_pcm_open(&mut pcm as *mut *mut u8, &none as *const [u8; 2] as *const u8, 0, 0) >= 0 { return 1; }
        \\        if snd_pcm_open(&mut pcm as *mut *mut u8, &null as *const [u8; 5] as *const u8, 0, 0) < 0 { return 36; }
        \\        if snd_pcm_hw_params_malloc(&mut params as *mut *mut u8) < 0 { return 2; }
        \\        if snd_pcm_hw_params_any(pcm, params) < 0 { return 3; }
        \\        if snd_pcm_hw_params_get_channels_max(params as *const u8, &mut channels as *mut u32) != 0 { return 4; }
        \\    }
        \\    if channels == 0 { 5 } else { 37 }
        \\}
    ;
    for (std.enums.values(elf64.Machine)) |machine| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{ .target = switch (machine) {
            .x86_64 => .sysv,
            .aarch64 => .aapcs64,
        } };
        errdefer debug.print("{?s}\n", .{product.fault});
        try @import("../compile.zig").single(a, source, null, &product);
        const asked = [_][]const u8{"libasound.so.2"};
        const bytes = switch (machine) {
            .x86_64 => blk: {
                var code = try x86_64.compileModule(a, &product.module, .native);
                code.libraries = &asked;
                break :blk try elf64.emitExecutable(a, .{ .x86_64 = &code }, product.entry);
            },
            .aarch64 => blk: {
                var code = try aarch64.compileModule(a, &product.module, .linux, .{});
                code.libraries = &asked;
                break :blk try elf64.emitExecutable(a, .{ .aarch64 = &code }, product.entry);
            },
        };
        try (try images.Reader.init(bytes)).check(machine);
        if (images.here != machine) continue;
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(testing.io, .{
            .sub_path = "program",
            .data = bytes,
            .flags = .{ .permissions = .executable_file },
        });
        const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(testing.io, ".", a), "program" });
        const got = try std.process.run(a, testing.io, .{ .argv = &.{path} });
        errdefer debug.print("{any}: {s}\n", .{ got.term, got.stderr });
        if (mem.find(u8, got.stderr, "libasound.so.2: cannot open shared object file") != null) {
            try testing.expectEqual(127, got.term.exited);
            continue;
        }
        try testing.expect(mem.find(u8, got.stderr, "ALSA lib ") != null);
        // The description of `null` is a file of ALSA's own data.
        const described = if (std.Io.Dir.cwd().access(testing.io, "/usr/share/alsa/alsa.conf", .{})) |_|
            true
        else |_|
            false;
        try testing.expectEqual(@as(u8, if (described) 37 else 36), got.term.exited);
    }
}

test "a program for Linux has its own copy of what only the static part of the C library has" {
    const mono = @import("../mono/mod.zig");
    const elf64 = @import("../../codegen/elf64.zig");
    const images = @import("../../codegen/tests/linux.zig");
    const declared = mono.fixture[0..comptime mem.find(u8, mono.fixture, "fn leaf").?] ++
        \\unsafe extern "C" {
        \\    fn atexit(f: extern "C" fn()) -> i32;
        \\    fn at_quick_exit(f: extern "C" fn()) -> i32;
        \\    fn pthread_atfork(before: extern "C" fn(), parent: extern "C" fn(), child: extern "C" fn()) -> i32;
        \\    fn quick_exit(code: i32) -> !;
        \\    fn _exit(code: i32) -> !;
        \\    fn fork() -> i32;
        \\}
        \\extern "C" fn bye() { unsafe { _exit(41) } }
        \\extern "C" fn never() { unsafe { _exit(3) } }
        \\
    ;
    for ([_]struct { []const u8, []const u8, []const u8 }{
        .{ "atexit", "__cxa_atexit", "if atexit(bye) != 0 { return 1; } 2" },
        .{ "at_quick_exit", "__cxa_at_quick_exit", "if at_quick_exit(bye) != 0 { return 1; } quick_exit(2)" },
        .{ "pthread_atfork", "__register_atfork", "if pthread_atfork(bye, never, never) != 0 { return 1; } fork(); 2" },
        // The address of one is the program's own too.
        .{
            "atexit",
            "__cxa_atexit",
            "let f: unsafe extern \"C\" fn(extern \"C\" fn()) -> i32 = atexit; if f(bye) != 0 { return 1; } 2",
        },
    }) |case| {
        for (std.enums.values(elf64.Machine)) |machine| {
            var arena = heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            var product: mono.Product = .{ .target = switch (machine) {
                .x86_64 => .sysv,
                .aarch64 => .aapcs64,
            } };
            errdefer debug.print("{s} {t} {?s}\n", .{ case[0], machine, product.fault });
            const source = try mem.concat(
                a,
                u8,
                &.{ declared, "#[unsafe(no_mangle)] pub extern \"C\" fn main() -> i32 { unsafe { ", case[2], " } }" },
            );
            try @import("../compile.zig").single(a, source, null, &product);
            const bytes = switch (machine) {
                .x86_64 => try elf64.emitExecutable(
                    a,
                    .{ .x86_64 = &try @import("../../codegen/x86_64.zig").compileModule(a, &product.module, .native) },
                    product.entry,
                ),
                .aarch64 => try elf64.emitExecutable(
                    a,
                    .{ .aarch64 = &try @import("../../codegen/aarch64.zig").compileModule(
                        a,
                        &product.module,
                        .linux,
                        .{},
                    ) },
                    product.entry,
                ),
            };
            try (try images.Reader.init(bytes)).check(machine);
            try testing.expect(mem.find(u8, bytes, try mem.concat(a, u8, &.{ "\x00", case[0], "\x00" })) == null);
            try testing.expect(mem.find(u8, bytes, try mem.concat(a, u8, &.{ "\x00", case[1], "\x00" })) != null);
            if (images.here != machine) continue;
            var tmp = testing.tmpDir(.{});
            defer tmp.cleanup();
            try tmp.dir.writeFile(testing.io, .{
                .sub_path = "program",
                .data = bytes,
                .flags = .{ .permissions = .executable_file },
            });
            const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(testing.io, ".", a), "program" });
            const got = try std.process.run(a, testing.io, .{ .argv = &.{path} });
            errdefer debug.print("{any}: {s}\n", .{ got.term, got.stderr });
            try testing.expectEqual(41, got.term.exited);
        }
    }
}

test "a program for Linux unwinds exceptions across naked_asm! and multi-proc global_asm! CFI frames" {
    const mono = @import("../mono/mod.zig");
    const elf64 = @import("../../codegen/elf64.zig");
    const images = @import("../../codegen/tests/linux.zig");
    const common =
        mono.closure_fixture[0..comptime mem.indexOf(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
        \\#[lang="drop"] trait Dispose { fn drop(&mut self); }
        \\#[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
        \\#[lang="panic_cannot_unwind"] fn cannot() -> ! { loop {} }
        \\#[lang="panic_in_cleanup"] fn twice() -> ! { loop {} }
        \\#[rustc_builtin_macro] macro_rules! naked_asm { () => {} }
        \\#[rustc_builtin_macro] macro_rules! global_asm { () => {} }
        \\#[rustc_intrinsic] unsafe fn catch_unwind<D>(f: unsafe fn(*mut D), d: *mut D, c: unsafe fn(*mut D, *mut u8)) -> bool;
        \\#[repr(C)] struct Raised { class: u64, cleanup: usize, private: [u64; 6], code: i32 }
        \\unsafe extern "C-unwind" { fn _Unwind_RaiseException(x: *mut Raised) -> i32; }
        \\unsafe extern "C" {
        \\    fn _Unwind_GetIP(ctx: *mut u8) -> usize;
        \\    fn _Unwind_GetRegionStart(ctx: *mut u8) -> usize;
        \\    fn _Unwind_GetLanguageSpecificData(ctx: *mut u8) -> *const u8;
        \\    fn _Unwind_SetGR(ctx: *mut u8, index: i32, val: usize);
        \\    fn _Unwind_SetIP(ctx: *mut u8, val: usize);
        \\}
        \\unsafe fn uleb(p: &mut *const u8) -> usize {
        \\    let mut v = 0usize;
        \\    let mut shift = 0u32;
        \\    loop {
        \\        let b = **p;
        \\        *p = (*p as usize + 1) as *const u8;
        \\        v |= ((b & 0x7f) as usize) << shift;
        \\        if b & 0x80 == 0 { return v; }
        \\        shift += 7;
        \\    }
        \\}
        \\#[lang="eh_personality"]
        \\unsafe extern "C" fn personality(_ver: i32, actions: i32, _class: u64, exc: *mut u8, ctx: *mut u8) -> i32 {
        \\    let lsda = _Unwind_GetLanguageSpecificData(ctx);
        \\    if (lsda as usize) == 0 { return 8; }
        \\    let start = _Unwind_GetRegionStart(ctx);
        \\    let ip = _Unwind_GetIP(ctx) - 1 - start;
        \\    let mut p = (lsda as usize + 3) as *const u8;
        \\    let len = uleb(&mut p);
        \\    let end = (p as usize) + len;
        \\    while (p as usize) < end {
        \\        let cs_start = uleb(&mut p);
        \\        let cs_len = uleb(&mut p);
        \\        let cs_pad = uleb(&mut p);
        \\        let cs_action = uleb(&mut p);
        \\        if ip >= cs_start && ip < cs_start + cs_len {
        \\            if cs_pad == 0 { return 8; }
        \\            if (actions & 1) != 0 { return if cs_action != 0 { 6 } else { 8 }; }
        \\            _Unwind_SetGR(ctx, 0, exc as usize);
        \\            _Unwind_SetIP(ctx, start + cs_pad);
        \\            return 7;
        \\        }
        \\    }
        \\    8
        \\}
        \\struct Guard(*mut i32, i32);
        \\impl Dispose for Guard { fn drop(&mut self) { unsafe { *self.0 += self.1; } } }
        \\struct State { x: *mut Raised, log: i32, caught: i32 }
        \\#[unsafe(no_mangle)] extern "C-unwind" fn rust_throw(x: *mut Raised) {
        \\    let mut dummy = 0i32;
        \\    let _g = Guard(&raw mut dummy, 1);
        \\    unsafe { _Unwind_RaiseException(x); }
        \\}
        \\unsafe extern "C-unwind" { fn asm_outer(x: *mut Raised); }
        \\unsafe fn run_inner(state: *mut State) {
        \\    let _g = Guard(&raw mut (*state).log, 10);
        \\    naked_tramp(asm_outer, (*state).x);
        \\}
        \\unsafe fn on_catch(state: *mut State, exc: *mut u8) {
        \\    (*state).caught = (*(exc as *mut Raised)).code;
        \\}
        \\#[unsafe(no_mangle)] pub extern "C" fn main() -> i32 {
        \\    let mut raised = Raised { class: 0x424c5a00, cleanup: 0, private: [0; 6], code: 27 };
        \\    let mut state = State { x: &raw mut raised, log: 0, caught: 0 };
        \\    let hit = unsafe { catch_unwind(run_inner, &raw mut state, on_catch) };
        \\    if !hit { return 1; }
        \\    state.log + state.caught
        \\}
        ;
    const x86_asm =
        \\#[unsafe(naked)] extern "C-unwind" fn naked_tramp(f: unsafe extern "C-unwind" fn(*mut Raised), x: *mut Raised) {
        \\    naked_asm!(
        \\        ".cfi_startproc",
        \\        "push rbp",
        \\        ".cfi_def_cfa_offset 16",
        \\        ".cfi_offset rbp, -16",
        \\        "mov rbp, rsp",
        \\        ".cfi_def_cfa_register rbp",
        \\        "push rbx",
        \\        ".cfi_offset rbx, -24",
        \\        "push r12",
        \\        ".cfi_offset r12, -32",
        \\        "mov rbx, 111",
        \\        "mov r12, 222",
        \\        "mov rax, rdi",
        \\        "mov rdi, rsi",
        \\        "call rax",
        \\        "pop r12",
        \\        ".cfi_restore r12",
        \\        "pop rbx",
        \\        ".cfi_restore rbx",
        \\        "pop rbp",
        \\        ".cfi_def_cfa rsp, 8",
        \\        ".cfi_restore rbp",
        \\        "ret",
        \\        ".cfi_endproc",
        \\    )
        \\}
        \\global_asm!(
        \\    ".globl asm_outer",
        \\    "asm_outer:",
        \\    ".cfi_startproc",
        \\    "push rbp",
        \\    ".cfi_def_cfa_offset 16",
        \\    ".cfi_offset rbp, -16",
        \\    "mov rbp, rsp",
        \\    ".cfi_def_cfa_register rbp",
        \\    "call .Lasm_inner",
        \\    "pop rbp",
        \\    ".cfi_def_cfa rsp, 8",
        \\    ".cfi_restore rbp",
        \\    "ret",
        \\    ".cfi_endproc",
        \\    ".Lasm_inner:",
        \\    ".cfi_startproc",
        \\    "push rbp",
        \\    ".cfi_def_cfa_offset 16",
        \\    ".cfi_offset rbp, -16",
        \\    "mov rbp, rsp",
        \\    ".cfi_def_cfa_register rbp",
        \\    "call rust_throw",
        \\    "pop rbp",
        \\    ".cfi_def_cfa rsp, 8",
        \\    ".cfi_restore rbp",
        \\    "ret",
        \\    ".cfi_endproc",
        \\);
    ;
    const arm_asm =
        \\#[unsafe(naked)] extern "C-unwind" fn naked_tramp(f: unsafe extern "C-unwind" fn(*mut Raised), x: *mut Raised) {
        \\    naked_asm!(
        \\        ".cfi_startproc",
        \\        "stp x29, x30, [sp, #-32]!",
        \\        ".cfi_def_cfa_offset 32",
        \\        ".cfi_offset x29, -32",
        \\        ".cfi_offset x30, -24",
        \\        "mov x29, sp",
        \\        ".cfi_def_cfa_register x29",
        \\        "stp x19, x20, [sp, #16]",
        \\        ".cfi_offset x19, -16",
        \\        ".cfi_offset x20, -8",
        \\        "mov x19, #111",
        \\        "mov x20, #222",
        \\        "mov x9, x0",
        \\        "mov x0, x1",
        \\        "blr x9",
        \\        "ldp x19, x20, [sp, #16]",
        \\        ".cfi_restore x20",
        \\        ".cfi_restore x19",
        \\        "ldp x29, x30, [sp], #32",
        \\        ".cfi_def_cfa sp, 0",
        \\        ".cfi_restore x30",
        \\        ".cfi_restore x29",
        \\        "ret",
        \\        ".cfi_endproc",
        \\    )
        \\}
        \\global_asm!(
        \\    ".globl asm_outer",
        \\    "asm_outer:",
        \\    ".cfi_startproc",
        \\    "stp x29, x30, [sp, #-16]!",
        \\    ".cfi_def_cfa_offset 16",
        \\    ".cfi_offset x29, -16",
        \\    ".cfi_offset x30, -8",
        \\    "mov x29, sp",
        \\    ".cfi_def_cfa_register x29",
        \\    "bl .Lasm_inner",
        \\    "ldp x29, x30, [sp], #16",
        \\    ".cfi_def_cfa sp, 0",
        \\    ".cfi_restore x30",
        \\    ".cfi_restore x29",
        \\    "ret",
        \\    ".cfi_endproc",
        \\    ".Lasm_inner:",
        \\    ".cfi_startproc",
        \\    "stp x29, x30, [sp, #-16]!",
        \\    ".cfi_def_cfa_offset 16",
        \\    ".cfi_offset x29, -16",
        \\    ".cfi_offset x30, -8",
        \\    "mov x29, sp",
        \\    ".cfi_def_cfa_register x29",
        \\    "bl rust_throw",
        \\    "ldp x29, x30, [sp], #16",
        \\    ".cfi_def_cfa sp, 0",
        \\    ".cfi_restore x30",
        \\    ".cfi_restore x29",
        \\    "ret",
        \\    ".cfi_endproc",
        \\);
    ;
    for (std.enums.values(elf64.Machine)) |machine| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var product: mono.Product = .{
            .target = switch (machine) {
                .x86_64 => .sysv,
                .aarch64 => .aapcs64,
            },
            .cfg = &.{.{ .key = "panic", .value = "unwind" }},
        };
        errdefer debug.print("{t} {?s}\n", .{ machine, product.fault });
        const source = try mem.concat(a, u8, &.{ common, if (machine == .x86_64) x86_asm else arm_asm });
        try @import("../compile.zig").single(a, source, null, &product);
        const bytes = switch (machine) {
            .x86_64 => try elf64.emitExecutable(
                a,
                .{ .x86_64 = &try @import("../../codegen/x86_64.zig").compileModule(a, &product.module, .native) },
                product.entry,
            ),
            .aarch64 => try elf64.emitExecutable(
                a,
                .{ .aarch64 = &try @import("../../codegen/aarch64.zig").compileModule(
                    a,
                    &product.module,
                    .linux,
                    .{},
                ) },
                product.entry,
            ),
        };
        try (try images.Reader.init(bytes)).check(machine);
        if (images.here != machine) continue;
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(testing.io, .{
            .sub_path = "unwind_asm",
            .data = bytes,
            .flags = .{ .permissions = .executable_file },
        });
        const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(testing.io, ".", a), "unwind_asm" });
        const got = try std.process.run(a, testing.io, .{ .argv = &.{path} });
        errdefer debug.print("{any}: {s}\n", .{ got.term, got.stderr });
        try testing.expectEqual(37, got.term.exited);
    }
}
