//! Test handover. BZJIT03 already carries relative vtables inside rodata.
//! All child allocations live until process exit.
const std = @import("std");
const builtin = @import("builtin");
const arm = @import("../../codegen/aarch64.zig");
const jit = @import("../../codegen/jit.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const images = @import("../../codegen/jit_image.zig");
const Allocator = std.mem.Allocator;
const Arg = ?[*:0]const u8;

fn containsCallback(info: *std.c.dl_phdr_info, _: usize, ctx: ?*anyopaque) callconv(.c) c_int {
    const value: *const u64 = @ptrCast(@alignCast(ctx.?));
    var anchor = false;
    var found = false;
    for (info.phdr[0..info.phnum]) |segment| {
        if (segment.type != .LOAD) continue;
        const start = info.addr + segment.vaddr;
        anchor = anchor or @intFromPtr(&jit.blazeTestPanicUnwind) -% start < segment.memsz;
        found = found or value.* -% start < segment.memsz;
    }
    return @intFromBool(anchor and found);
}

fn hostPointer(value: u64) bool {
    if (comptime !jit.arm_host) return false;
    if (value == @intFromPtr(&jit.blazeTestPanicUnwind)) return true;
    if (value == 0) return false;
    if (comptime builtin.os.tag == .linux) {
        var candidate = value;
        return std.c.dl_iterate_phdr(containsCallback, &candidate) != 0;
    }
    var anchor: std.c.dl_info = undefined;
    var candidate: std.c.dl_info = undefined;
    return std.c.dladdr(@ptrFromInt(value), &candidate) != 0 and std.c.dladdr(@ptrCast(&jit.blazeTestPanicUnwind), &anchor) != 0 and candidate.fbase == anchor.fbase;
}

// Compiler callbacks, including the panic landing pad, move across exec.
// Request real four-word relocations before selection. A raw immediate may
// be shorter than the new address and cannot be patched after selection.
const relative = "\x00self";
pub fn compile(a: Allocator, module: *const ssa.Module) !arm.CompiledModule {
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    var input = module.*;
    input.functions = try module.functions.clone(tmp);
    input.extern_syms = try module.extern_syms.clone(tmp);
    input.extern_sym_map = .empty;
    var reporter: u64 = 0;
    if (comptime jit.arm_host and std.options.enable_segfault_handler) {
        var action: std.posix.Sigaction = undefined;
        std.posix.sigaction(.SEGV, null, &action);
        reporter = @intFromPtr(action.handler.sigaction);
    }
    for (input.functions.items) |*f| {
        var copied = false;
        for (f.insts.items(.op), f.insts.items(.ty), 0..) |op, ty, i| {
            if (op != .const_u64) continue;
            const address = f.constValueAt(i);
            if (ty != .ptr and address != reporter and address != @intFromPtr(&jit.blazeTestPanicUnwind)) continue;
            if (!hostPointer(address)) continue;
            if (!copied) {
                f.insts = try f.insts.clone(tmp);
                copied = true;
            }
            var name: [relative.len + 8]u8 = undefined;
            @memcpy(name[0..relative.len], relative);
            std.mem.writeInt(u64, name[relative.len..], address -% @intFromPtr(&jit.blazeTestPanicUnwind), .little);
            f.insts.set(i, .{ .op = .extern_addr, .ty = .ptr, .lhs = try input.internExternSym(tmp, &name) });
        }
    }
    const native = @import("../../codegen/native.zig");
    const target = comptime if (builtin.os.tag == .linux) .aarch64_linux else .aarch64_macos;
    return @field(try native.emit(a, target, &input, .build), @tagName(target));
}

fn relocate(m: *arm.CompiledModule) !void {
    var first = m.extern_syms.items.len;
    for (m.extern_syms.items, 0..) |name, i| {
        if (std.mem.startsWith(u8, name, relative)) {
            if (name.len != relative.len + 8) return error.Corrupt;
            first = @min(i, first);
        } else if (i >= first) return error.Corrupt;
    }
    var used: usize = 0;
    for (m.extern_patches.items) |p| {
        if (p.sym_id < first) {
            m.extern_patches.items[used] = p;
            used += 1;
            continue;
        }
        const delta = std.mem.readInt(u64, m.extern_syms.items[p.sym_id][relative.len..][0..8], .little);
        const address = @intFromPtr(&jit.blazeTestPanicUnwind) +% delta;
        if (!hostPointer(address)) return error.Corrupt;
        const words = m.words.items[p.word_idx..][0..4];
        words[0] = arm.enc.movz(p.rd, @truncate(address), 0);
        inline for (1..4) |i| words[i] = arm.enc.movk(p.rd, @truncate(address >> (16 * i)), i);
    }
    m.extern_patches.items.len = used;
    m.extern_syms.items.len = first;
}

pub fn encode(a: Allocator, compiled: *const arm.CompiledModule, ids: []const u32, argc: u64, argv_ptr: u64) ![]const u8 {
    if (ids.len == 0 or (argv_ptr == 0 and argc != 0)) return error.InvalidTestImage;
    var buf = std.Io.Writer.Allocating.init(a);
    errdefer buf.deinit();
    const w = &buf.writer;
    try w.splatByteAll(0, 8);
    try images.put(w, ids.len);
    for (ids) |id| try images.put(w, id);
    try images.put(w, argc);
    if (argv_ptr != 0) {
        const argv: [*]const Arg = @ptrFromInt(argv_ptr);
        if (argv[argc] != null) return error.InvalidTestImage;
        var envc: usize = 0;
        while (argv[argc + 1 + envc] != null) envc += 1;
        try images.put(w, envc);
        for (argv[0 .. argc + 1 + envc], 0..) |arg, i| {
            if (i == argc) continue;
            const str = std.mem.span(arg orelse return error.InvalidTestImage);
            try images.put(w, str.len);
            try w.writeAll(str);
        }
    } else try images.put(w, 0);
    const image = try images.encode(a, .{ .compiled = compiled.*, .main = ids[0], .kind = .void_ret, .size = 0 });
    defer a.free(image);
    try w.writeAll(image);
    const data = buf.written();
    std.mem.writeInt(u64, data[0..8], std.hash.Wyhash.hash(0, data[8..]), .little);
    return buf.toOwnedSlice();
}

pub const Loaded = struct { arena: jit.JitArena, ids: []const u32 };

pub fn load(a: Allocator, bytes: []const u8) !Loaded {
    if (bytes.len < 24 or std.mem.readInt(u64, bytes[0..8], .little) != std.hash.Wyhash.hash(0, bytes[8..])) return error.Corrupt;
    var r = std.Io.Reader.fixed(bytes[8..]);
    const n = try images.get(&r);
    if (n == 0 or n > r.bufferedLen() / 4) return error.Corrupt;
    const ids = try a.alloc(u32, n);
    for (ids) |*id| id.* = try images.get(&r);
    const argc: usize = try images.get(&r);
    const envc: usize = try images.get(&r);
    if (argc + envc > r.bufferedLen() / 4) return error.Corrupt;
    const argv = try a.alloc(Arg, argc + envc + 2);
    for (argv, 0..) |*arg, i| {
        if (i == argc or i == argv.len - 1) {
            arg.* = null;
            continue;
        }
        const len = try images.get(&r);
        if (len > r.bufferedLen()) return error.Corrupt;
        const value = try r.take(len);
        if (std.mem.findScalar(u8, value, 0) != null) return error.Corrupt;
        arg.* = (try a.dupeSentinel(u8, value, 0)).ptr;
    }
    if (r.bufferedLen() < 7) return error.Corrupt;
    var image = try images.decode(a, r.buffered());
    if (!std.mem.eql(u8, image.target_tag, images.target_tag) or image.main != ids[0]) return error.Corrupt;
    const m = &image.compiled;
    for (ids) |id| {
        if (id >= m.fn_byte_offsets.items.len or m.fn_byte_offsets.items[id] / 4 >= m.code_words) return error.Corrupt;
    }
    try relocate(m);
    const arena = try jit.JitArena.loadNamed(a, m, null);
    std.mem.writeInt(u64, arena.globals[0..8], argc, .little);
    std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(argv.ptr), .little);
    return .{ .arena = arena, .ids = ids };
}

test "main.worker refuses truncated and corrupted test handover" {
    if (comptime !jit.arm_host) return error.SkipZigTest;
    var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer scratch.deinit();
    const a = scratch.allocator();
    var code: arm.CompiledModule = .{ .code_words = 1 };
    try code.words.append(a, arm.enc.RET);
    try code.fn_byte_offsets.append(a, 0);
    try code.fn_frame_sizes.append(a, 0);
    const data = try encode(a, &code, &.{0}, 0, 0);
    for (0..data.len) |n| try std.testing.expectError(error.Corrupt, load(a, data[0..n]));
    const damaged = try a.dupe(u8, data);
    damaged[8] ^= 1;
    try std.testing.expectError(error.Corrupt, load(a, damaged));
    std.mem.writeInt(u64, damaged[0..8], std.hash.Wyhash.hash(0, damaged[8..]), .little);
    try std.testing.expectError(error.Corrupt, load(a, damaged));
}

test "main.worker relocates compiler callbacks and rebuilds argv and envp" {
    if (comptime !jit.arm_host) return error.SkipZigTest;
    const t = std.testing;
    var scratch = std.heap.ArenaAllocator.init(t.allocator);
    defer scratch.deinit();
    const a = scratch.allocator();
    var module: ssa.Module = .{};
    var b = try ssa.SsaBuilder.init(a, "callback", &.{}, .void);
    defer b.deinit();
    const block = try b.createBlock();
    b.switchToBlock(block);
    try b.sealBlock(block);
    const target = try b.constTyped(.ptr, @intFromPtr(&jit.blazeTestPanicUnwind));
    _ = try b.callIndirect(target, .void, &.{try b.constU64(7)});
    try b.ret(null);
    const id = try module.addFunction(a, try b.finish());
    const code = try compile(a, &module);
    try t.expectEqual(1, code.extern_patches.items.len);
    const args = [_]Arg{ "sample", "", null, "KEY=value", null };
    const bytes = try encode(a, &code, &.{id}, 2, @intFromPtr(&args));
    var loaded = try load(a, bytes);
    defer loaded.arena.deinit();
    const globals = loaded.arena.globals;
    try t.expectEqual(2, std.mem.readInt(u64, globals[0..8], .little));
    const argv: [*]const Arg = @ptrFromInt(std.mem.readInt(u64, globals[8..16], .little));
    for (args, argv[0..args.len]) |expected, actual| {
        if (expected) |value| try t.expectEqualStrings(std.mem.span(value), std.mem.span(actual.?)) else try t.expect(actual == null);
    }
}
