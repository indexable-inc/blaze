const std = @import("std");
const t = std.testing;
const gpa = t.allocator;
const io = t.io;
const write = @import("tests.zig").write;
fn expectSysrootConsumer(crate_name: []const u8, src: []const u8, comptime consumer: enum { mix, sort_slice, allocate }) !void {
    const Workspace = @import("../sema/workspace/mod.zig").Workspace;
    const sysroot_loader = @import("../sema/sysroot_loader.zig");
    const resolve = @import("../sema/resolve/mod.zig");
    const typeck = @import("../sema/typeck.zig");
    const lower = @import("../sema/lower.zig");
    const opt = @import("../ir/opt.zig");
    const aarch64 = @import("../codegen/aarch64.zig");
    const jit = @import("../codegen/jit.zig");

    var ws = try Workspace.loadFromSourceWithOptions(gpa, io, crate_name, src, .{});
    defer ws.deinit(gpa);
    const sysroot = try sysroot_loader.attachSysroot(gpa, io, &ws, ".") orelse return error.MissingSysroot;
    if (consumer == .allocate) {
        try ws.crate_dep_edges.append(gpa, .{ .from = 0, .to = sysroot, .alias = ws.crates.items(.name)[sysroot] });
        ws.crates.items(.dep_len)[0] = 1;
    }
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    if (consumer == .allocate and sysroot_loader.findAllocFn(&ws, &res, "allocate") == null)
        return error.MissingSlabAllocate;
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = false });
    defer lowered.deinit(gpa);

    // Check the consumer's call before optimization can inline the sysroot body.
    try opt.validateModule(gpa, &lowered.module);
    const main = lowered.main_fn orelse return error.MissingMain;
    const ir_funcs = lowered.module.functions.items;
    const insts = ir_funcs[main].insts.slice();
    for (insts.items(.op), insts.items(.aux)) |op, id| {
        if (op != .call) continue;
        const callee = &ir_funcs[id];
        if (callee.insts.len != 0 and std.mem.indexOf(u8, callee.name, @tagName(consumer)) != null) break;
    } else return error.MissingCompiledSysrootCall;

    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);
    var compiled = try aarch64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);
    try @import("../e2e_tests.zig").requireArmImage(&compiled);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled, &lowered.module);
    defer arena.deinit();
    try t.expectEqual(@as(u64, 42), try arena.call0(main));
    if (consumer == .allocate) {
        // Warm repeated Pool creation and destruction too. MallocScribble touches
        // new host allocator pages across the first few pool lifetimes.
        for (0..16) |_| try t.expectEqual(@as(u64, 42), try arena.call0(main));
        const before = try residentBytes();
        const start = std.Io.Clock.Timestamp.now(io, .boot);
        for (0..4) |_| try t.expectEqual(@as(u64, 42), try arena.call0(main));
        const elapsed = start.durationTo(.now(io, .boot)).raw.nanoseconds;
        const after = try residentBytes();
        std.debug.print("slab: 100000 recycle pairs in {d} ns, RSS {d} -> {d} bytes\n", .{ elapsed, before, after });
        // Permit one incidental page fault after the warm-up run.
        try t.expect(after <= before + std.heap.pageSize());
    }
}

fn residentBytes() !u64 {
    var count = std.c.TASK.VM.INFO_COUNT;
    var info: std.c.task_vm_info_data_t = undefined;
    if (std.c.task_info(std.c.mach_task_self(), std.c.TASK.VM.INFO, @ptrCast(&info), &count) != 0)
        return error.TaskInfoFailed;
    return info.resident_size;
}

test "compiled sysroot sort_slice executes for consumer Vec and slice sort" {
    const src =
        \\fn main() -> i32 {
        \\    let mut v: Vec<i32> = Vec::new();
        \\    let mut i = 0usize;
        \\    while i < 31 {
        \\        v.push(((i * 13) % 31) as i32);
        \\        i += 1;
        \\    }
        \\    v.sort();
        \\    if v.len() != 31 { return 1; }
        \\    i = 0;
        \\    while i < 31 {
        \\        if v[i] != (i as i32) { return 2; }
        \\        i += 1;
        \\    }
        \\    let mut a = [3i32, 1, 2, 0];
        \\    a[..3].sort();
        \\    if a[0] != 1 || a[1] != 2 || a[2] != 3 || a[3] != 0 { return 3; }
        \\    42
        \\}
    ;
    try expectSysrootConsumer("sysroot_sort_consumer", src, .sort_slice);
}

test "compiled sysroot hash_map::mix executes for consumer HashMap" {
    const src =
        \\use std::collections::HashMap;
        \\fn main() -> i32 {
        \\    let mut m: HashMap<i64, i64> = HashMap::new();
        \\    let mut i = 0i64;
        \\    while i < 50 {
        \\        m.insert(i, i + 100);
        \\        i += 1;
        \\    }
        \\    if m.len() != 50 { return 1; }
        \\    i = 0;
        \\    while i < 50 {
        \\        m.insert(i, i + 200);
        \\        i += 2;
        \\    }
        \\    i = 0;
        \\    while i < 50 {
        \\        let expected = if i % 2 == 0 { i + 200 } else { i + 100 };
        \\        match m.remove(&i) {
        \\            Some(value) => if value != expected { return 2; },
        \\            None => return 7,
        \\        }
        \\        i += 5;
        \\    }
        \\    if m.len() != 40 { return 3; }
        \\    i = 0;
        \\    while i < 50 {
        \\        if i % 5 == 0 {
        \\            if m.get(&i).is_some() { return 4; }
        \\        } else {
        \\            let expected = if i % 2 == 0 { i + 200 } else { i + 100 };
        \\            match m.get(&i) {
        \\                Some(value) => if *value != expected { return 5; },
        \\                None => return 6,
        \\            }
        \\        }
        \\        i += 1;
        \\    }
        \\    42
        \\}
    ;
    try expectSysrootConsumer("sysroot_map_consumer", src, .mix);
}

test "climb compiled sysroot slab reuses zeroed blocks with flat resident memory" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const src =
        \\use blaze_sysroot::alloc::slab::{Pool, allocate, release};
        \\fn main() -> i32 {
        \\    let mut pool = Pool::new();
        \\    unsafe {
        \\        let first = allocate(&mut pool, 32usize);
        \\        if first as usize == 0 || first as usize % 32 != 0 { return 1; }
        \\        let mut p = first;
        \\        let mut i = 0usize;
        \\        while i < 25000 {
        \\            let mut j = 0usize;
        \\            while j < 32 {
        \\                *p.add(j) = 255u8;
        \\                j += 1;
        \\            }
        \\            release(&mut pool, p, 32usize);
        \\            p = allocate(&mut pool, 32usize);
        \\            if p != first { return 2; }
        \\            j = 0;
        \\            while j < 32 {
        \\                if *p.add(j) != 0 { return 3; }
        \\                j += 1;
        \\            }
        \\            i += 1;
        \\        }
        \\        release(&mut pool, p, 32usize);
        \\    }
        \\    if pool.slab_count() != 1 { return 4; }
        \\    42
        \\}
    ;
    try expectSysrootConsumer("sysroot_slab_consumer", src, .allocate);
}

test "static table borrows survive a second getter" {
    var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromSourceWithOptions(gpa, io, "static_tables",
        \\static A: &[(&str, Option<&[&str]>)] = &[("one", Some(&["first"]))];
        \\static B: &[(&str, Option<&[&str]>)] = &[("two", Some(&["second"]))];
        \\#[test] fn check_tables() {
        \\    let a = A;
        \\    assert_eq!(B[0].0, "two");
        \\    assert_eq!(a[0].0, "one");
        \\    assert_eq!(a[0].1, Some(&["first"][..]));
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try @import("../sema/lower/tests.zig").runLoweredTests(&ws, "check_tables", 1);
}

test "integration target expands exported library macros with the caller cfg" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.createDirPath(io, "tests");
    try write(tmp.dir, "Cargo.toml", "[package]\nname = \"branch-lib\"\nversion = \"0.1.0\"\n");
    try write(tmp.dir, "src/lib.rs",
        \\#[macro_export]
        \\macro_rules! choose { () => { #[cfg(test)] fn selected() -> bool { true } } }
    );
    try write(tmp.dir, "tests/client.rs",
        \\branch_lib::choose! {}
        \\#[test] fn integration_choice() { assert!(selected()); }
    );
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromPathWithOptions(gpa, io, root, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try @import("../sema/lower/tests.zig").runLoweredTests(&ws, "integration_choice", 1);
}

test "climb directory keeps member and integration tests but excludes external dependency tests" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    inline for (.{ "app/src", "app/tests", "app/member/src", "dep/src" }) |path| try tmp.dir.createDirPath(io, path);
    try write(tmp.dir, "app/Cargo.toml",
        \\[package]
        \\name = "app"
        \\version = "0.1.0"
        \\[workspace]
        \\members = ["member"]
        \\[dependencies]
        \\dep = { path = "../dep" }
    );
    try write(tmp.dir, "dep/Cargo.toml", "[package]\nname = \"dep\"\nversion = \"0.1.0\"\n");
    try write(tmp.dir, "app/member/Cargo.toml", "[package]\nname = \"member\"\nversion = \"0.1.0\"\n");
    try write(tmp.dir, "dep/src/lib.rs", "pub fn value() -> i32 { 42 } #[test] fn suite_private() { assert!(false); }");
    try write(tmp.dir, "app/src/lib.rs", "#[test] fn suite_unit() { assert_eq!(dep::value(), 42); }");
    try write(tmp.dir, "app/tests/client.rs", "#[test] fn suite_client() {}");
    try write(tmp.dir, "app/member/src/lib.rs", "#[test] fn suite_member() {}");
    const root = try tmp.dir.realPathFileAlloc(io, "app", gpa);
    defer gpa.free(root);
    var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromPathWithOptions(gpa, io, root, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try @import("../sema/lower/tests.zig").runLoweredTests(&ws, "suite_", 3);
}

test "climb diverging assignment leaves slice SSA slots untouched" {
    var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromSourceWithOptions(gpa, io, "slice_exit",
        \\fn choose(stop: bool) -> usize {
        \\    let mut text = "abc";
        \\    if stop { text = return 7; }
        \\    text.len()
        \\}
        \\#[test] fn slice_exit() {
        \\    assert_eq!(choose(true), 7);
        \\    assert_eq!(choose(false), 3);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try @import("../sema/lower/tests.zig").runLoweredTests(&ws, "slice_exit", 1);
}

test "climb follows active Cargo modules before reporting compile_error" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "app/src");
    try write(tmp.dir, "app/Cargo.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\n");
    try write(tmp.dir, "app/src/lib.rs", "#[cfg(any())] mod absent; mod enabled;");
    try write(tmp.dir, "app/src/absent.rs", "compile_error!(\"inactive\");");
    try write(tmp.dir, "app/src/enabled.rs", "#[test] fn active_module() { assert_eq!(2 + 2, 4); }");
    const root = try tmp.dir.realPathFileAlloc(io, "app", gpa);
    defer gpa.free(root);
    const Workspace = @import("../sema/workspace/mod.zig").Workspace;
    var ws = try Workspace.loadFromPathWithOptions(gpa, io, root, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try t.expectEqual(3, ws.files.len);
    try @import("../sema/lower/tests.zig").runLoweredTests(&ws, "active_module", 1);
    try write(tmp.dir, "app/src/lib.rs", "mod absent;");
    try t.expectError(error.CompileError, Workspace.loadFromPath(gpa, io, root));
}

test "climb inner cfg disables only its module and its children" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "app/src/disabled");
    try write(tmp.dir, "app/Cargo.toml", "[package]\nname = \"suite\"\nversion = \"0.1.0\"\n");
    try write(tmp.dir, "app/src/lib.rs", "mod disabled; #[test] fn cfg_visible() { assert!(true); }");
    try write(tmp.dir, "app/src/disabled.rs", "#![cfg(any())] mod child; #[test] fn cfg_hidden() { assert!(false); }");
    try write(tmp.dir, "app/src/disabled/child.rs", "compile_error!(\"inactive child\");");
    const root = try tmp.dir.realPathFileAlloc(io, "app", gpa);
    defer gpa.free(root);
    var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromPathWithOptions(gpa, io, root, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try @import("../sema/lower/tests.zig").runLoweredTests(&ws, "cfg_", 1);
}

test "climb assertion operands constrain unsuffixed array locals in either order" {
    var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromSourceWithOptions(gpa, io, "array_peer",
        \\#[test] fn array_peer() {
        \\    let bytes: [u8; 4] = [17, 129, 3, 255];
        \\    let right = [17, 129, 3, 255];
        \\    assert_eq!(bytes, right);
        \\    let left = [17, 129, 3, 255];
        \\    assert_eq!(left, bytes);
        \\    let different = [17, 129, 3, 254];
        \\    assert_ne!(bytes, different);
        \\    assert_eq!(different[3], 254u8);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try @import("../sema/lower/tests.zig").runLoweredTests(&ws, "array_peer", 1);
}

test "climb raw slice constructors infer pointer casts from the slice element" {
    var ws = try @import("../sema/workspace/mod.zig").Workspace.loadFromSourceWithOptions(gpa, io, "cast_slice",
        \\#[test] fn cast_slice() {
        \\    let mut words = [0u32; 2];
        \\    let bytes: &mut [u8] = unsafe { std::slice::from_raw_parts_mut(words.as_mut_ptr().cast(), 8) };
        \\    bytes[7] = 93;
        \\    let view: &[u8] = unsafe { std::slice::from_raw_parts(words.as_ptr().cast(), 8) };
        \\    assert_eq!(view[7], 93);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    try @import("../sema/lower/tests.zig").runLoweredTests(&ws, "cast_slice", 1);
}

test "test command accepts empty and test-free library crates after validation" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    try tmp.dir.createDirPath(io, "src");
    try write(tmp.dir, "Cargo.toml", "[package]\nname = \"empty\"\nversion = \"1.0.0\"\n");
    for ([_][]const u8{ "", "pub fn value() -> u32 { 1 }" }) |source| {
        try write(tmp.dir, "src/lib.rs", source);
        var out: std.Io.Writer.Allocating = .init(gpa);
        defer out.deinit();
        try t.expectEqual(0, try @import("../cli/run_cmd.zig").execute(gpa, io, .empty, &.{root}, &out.writer, true, null));
        try t.expect(std.mem.find(u8, out.written(), "0 passed; 0 failed") != null);
    }
}
