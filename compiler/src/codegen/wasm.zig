//! Import-free WebAssembly. Function indices match SSA IDs. ABI wrappers follow them.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const Allocator = std.mem.Allocator;

pub const Writer = struct {
    a: Allocator,
    bytes: std.ArrayList(u8) = .empty,

    fn deinit(self: *Writer) void {
        self.bytes.deinit(self.a);
    }

    pub fn byte(self: *Writer, b: u8) !void {
        try self.bytes.append(self.a, b);
    }

    pub fn slice(self: *Writer, data: []const u8) !void {
        try self.bytes.appendSlice(self.a, data);
    }

    fn leb(self: *Writer, v: anytype) !void {
        var buf: [10]u8 = undefined;
        var w = std.Io.Writer.fixed(&buf);
        w.writeLeb128(v) catch unreachable; // ceil(64 / 7)
        try self.slice(w.buffered());
    }

    pub fn uleb(self: *Writer, v: u32) !void {
        try self.leb(v);
    }

    pub fn sleb(self: *Writer, v: i64) !void {
        try self.leb(v);
    }

    // Rust places float bits in word-sized argument slots. The Wasm ABI
    // exposes the source type, including the 32-bit width of an f32.
    pub fn reinterpret(self: *Writer, from: ssa.IrType, to: ssa.IrType) !void {
        if (from == .f32 and (to == .u32 or to == .u64)) {
            try self.byte(0xbc);
            if (to == .u64) try self.byte(0xad);
        } else if (from == .f64 and to == .u64) {
            try self.byte(0xbd);
        } else if ((from == .u32 or from == .u64) and to == .f32) {
            if (from == .u64) try self.byte(0xa7);
            try self.byte(0xbe);
        } else if (from == .u64 and to == .f64) {
            try self.byte(0xbf);
        } else return error.WasmTypeMismatch;
    }

    fn vector(self: *Writer, data: []const u8) !void {
        try self.uleb(try size(data.len));
        try self.slice(data);
    }

    fn section(self: *Writer, id: u8, payload: *Writer) !void {
        try self.byte(id);
        try self.vector(payload.bytes.items);
        payload.bytes.clearRetainingCapacity();
    }
};

fn size(n: usize) !u32 {
    return std.math.cast(u32, n) orelse error.WasmTooLarge;
}

pub fn valueType(t: ssa.IrType) !u8 {
    return switch (t) {
        .i1, .u32 => 0x7f,
        .u64 => 0x7e,
        .f32 => 0x7d,
        .f64 => 0x7c,
        .void, .u8, .u16, .ptr, .u8x8, .u8x16, .u16x4, .u16x8, .u32x2, .u32x4, .u64x1, .u64x2, .f32x2, .f32x4, .f64x1, .f64x2, .pair64, .pair_ff, .pair_if, .pair_fi, .pair_quad, .floats3, .floats4, .quad_lo, .quad_hi, .arm_result, .variadic_ptr, .sysv_ptr, .win64_ptr => error.UnsupportedWasmType,
    };
}

pub const Signature = struct {
    params: []const ssa.IrType,
    result: ssa.IrType,
    signed_mask: u64 = 0,

    fn encode(s: Signature, out: *Writer) !void {
        try out.byte(0x60);
        try out.uleb(try size(s.params.len));
        for (s.params) |p| try out.byte(try valueType(p));
        try out.byte(@intFromBool(s.result != .void));
        if (s.result != .void) try out.byte(try valueType(s.result));
    }

    fn signed(s: Signature, i: usize) bool {
        return s.signed_mask & (@as(u64, 1) << @intCast(i)) != 0;
    }

    fn needsWrapper(s: Signature, f: *const ssa.Function) !bool {
        if (s.params.len != f.param_count or s.signed_mask >> @intCast(s.params.len) != 0) return error.InvalidWasmSignature;
        var wrap = s.result != f.ret_type;
        if (wrap and !(f.ret_type == .u64 and (s.result == .u32 or s.result.isFloat()))) return error.InvalidWasmSignature;
        for (s.params, 0..) |p, i| {
            if (s.signed(i) and p != .u32 and p != .u64) return error.InvalidWasmSignature;
            if (p == f.param_types[i]) continue;
            if (f.param_types[i] != .u64 or !(p == .u32 or p.isFloat())) return error.InvalidWasmSignature;
            wrap = true;
        }
        return wrap;
    }

    fn wrapper(s: Signature, out: *Writer, id: u32, f: *const ssa.Function) !void {
        try out.byte(0); // no locals
        for (s.params, 0..) |p, i| {
            try out.byte(0x20); // local.get
            try out.uleb(@intCast(i));
            if (p == f.param_types[i]) continue;
            if (p.isFloat()) try out.reinterpret(p, f.param_types[i]) else try out.byte(if (s.signed(i)) 0xac else 0xad);
        }
        try out.byte(0x10); // call
        try out.uleb(id);
        if (s.result != f.ret_type) {
            if (s.result.isFloat()) try out.reinterpret(f.ret_type, s.result) else try out.byte(0xa7);
        }
        try out.byte(0x0b);
    }
};

pub fn emit(a: Allocator, module: *const ssa.Module, exports: []const []const u8) ![]const u8 {
    return emitTyped(a, module, exports, &.{});
}

pub fn emitTyped(a: Allocator, module: *const ssa.Module, exports: []const []const u8, signatures: []const Signature) ![]const u8 {
    const functions = module.functions.items;
    if (exports.len == 0 or exports.len > functions.len) return error.InvalidWasmExport;
    if (signatures.len != 0 and signatures.len != exports.len) return error.InvalidWasmSignature;
    if (module.extern_syms.items.len != 0) return error.UnresolvedWasmExternal;
    var count = try size(functions.len);
    for (functions) |*f| {
        if (f.machine != null) return error.UnsupportedWasmFunction;
        if (f.param_count > f.param_types.len) return error.InvalidWasmSignature;
    }

    var wrappers: std.ArrayList(u32) = .empty;
    defer wrappers.deinit(a);
    var names: std.StringHashMapUnmanaged(void) = .empty;
    defer names.deinit(a);
    var table = Writer{ .a = a };
    defer table.deinit();
    try table.uleb(try size(exports.len));
    for (exports, 0..) |name, i| {
        if (name.len == 0 or std.mem.indexOfScalar(u8, name, 0) != null or !std.unicode.utf8ValidateSlice(name)) return error.InvalidWasmExport;
        if ((try names.getOrPut(a, name)).found_existing) return error.DuplicateWasmExport;
        try table.vector(name);
        try table.byte(0); // function
        if (signatures.len != 0 and try signatures[i].needsWrapper(&functions[i])) {
            try wrappers.append(a, @intCast(i));
            try table.uleb(count);
            count = std.math.add(u32, count, 1) catch return error.WasmTooLarge;
        } else try table.uleb(@intCast(i));
    }

    var out = Writer{ .a = a };
    defer out.deinit();
    var payload = Writer{ .a = a };
    defer payload.deinit();
    try out.slice("\x00asm\x01\x00\x00\x00");
    // One type per function keeps the two index spaces identical.
    try payload.uleb(count);
    for (functions) |*f| {
        const sig: Signature = .{ .params = f.signature().params, .result = f.ret_type };
        try sig.encode(&payload);
    }
    for (wrappers.items) |id| try signatures[id].encode(&payload);
    try out.section(1, &payload);
    try payload.uleb(count);
    for (0..count) |i| try payload.uleb(@intCast(i));
    try out.section(3, &payload);
    try out.section(7, &table);

    var body = Writer{ .a = a };
    defer body.deinit();
    try payload.uleb(count);
    for (functions) |*f| {
        body.bytes.clearRetainingCapacity();
        try @import("wasm_body.zig").write(a, &body, module, f);
        try payload.vector(body.bytes.items);
    }
    for (wrappers.items) |id| {
        body.bytes.clearRetainingCapacity();
        try signatures[id].wrapper(&body, id, &functions[id]);
        try payload.vector(body.bytes.items);
    }
    try out.section(10, &payload);
    return out.bytes.toOwnedSlice(a);
}

test "wasm module rejects malformed export tables and imports" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, .{ .name = "a" });
    _ = try m.addFunction(a, .{ .name = "b" });
    try std.testing.expectError(error.InvalidWasmExport, emit(a, &m, &.{}));
    try std.testing.expectError(error.InvalidWasmExport, emit(a, &m, &.{ "a", "b", "c" }));
    for ([_][]const u8{ "", "\xff", "a\x00b" }) |bad| {
        try std.testing.expectError(error.InvalidWasmExport, emit(a, &m, &.{bad}));
    }
    try std.testing.expectError(error.DuplicateWasmExport, emit(a, &m, &.{ "a", "a" }));
    const sig: Signature = .{ .params = &.{.u64}, .result = .f64 };
    try std.testing.expectError(error.InvalidWasmSignature, emitTyped(a, &m, &.{ "a", "b" }, &.{sig}));
    try std.testing.expectError(error.InvalidWasmSignature, emitTyped(a, &m, &.{"a"}, &.{sig}));
    _ = try m.internExternSym(a, "host");
    try std.testing.expectError(error.UnresolvedWasmExternal, emit(a, &m, &.{"a"}));
}

test "wasm module exports an i32 wrapper over wide slots with both extensions" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "sum", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.add(try b.param(0), try b.param(1)));
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try b.finish());
    const sig: Signature = .{ .params = &.{ .u32, .u32 }, .result = .u32, .signed_mask = 1 };
    const bytes = try emitTyped(a, &m, &.{"sum"}, &.{sig});
    defer a.free(bytes);

    var reader = std.Io.Reader.fixed(bytes);
    try std.testing.expectEqualSlices(u8, "\x00asm\x01\x00\x00\x00", try reader.take(8));
    for ([_]u8{ 1, 3, 7, 10 }) |section| {
        try std.testing.expectEqual(section, try reader.takeByte());
        const len = try reader.takeLeb128(u32);
        var payload = std.Io.Reader.fixed(try reader.take(len));
        const count = try payload.takeLeb128(u32);
        try std.testing.expectEqual(@as(u32, if (section == 7) 1 else 2), count);
        if (section == 7) {
            try std.testing.expectEqualSlices(u8, "\x03sum\x00\x01", payload.buffered());
        } else if (section == 10) {
            const first = try payload.takeLeb128(u32);
            _ = try payload.take(first);
            const second = try payload.takeLeb128(u32);
            try std.testing.expectEqualSlices(u8, "\x00\x20\x00\xac\x20\x01\xad\x10\x00\xa7\x0b", try payload.take(second));
            try std.testing.expectEqual(@as(usize, 0), payload.bufferedLen());
        }
    }
    try std.testing.expectEqual(@as(usize, 0), reader.bufferedLen());
}
