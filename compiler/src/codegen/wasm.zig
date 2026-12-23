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
        // Rust reifies function items into word slots. Table indices and
        // pointers already have that representation until checked narrowing.
        if (try valueType(from) == try valueType(to)) return;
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
        .u64, .ptr => 0x7e,
        .f32 => 0x7d,
        .f64 => 0x7c,
        .void, .u8, .u16, .u8x8, .u8x16, .u16x4, .u16x8, .u32x2, .u32x4, .u64x1, .u64x2, .f32x2, .f32x4, .f64x1, .f64x2, .pair64, .pair_ff, .pair_if, .pair_fi, .pair_quad, .floats3, .floats4, .quad_lo, .quad_hi, .arm_result, .variadic_ptr, .sysv_ptr, .win64_ptr => error.UnsupportedWasmType,
    };
}

pub const Signature = struct {
    params: []const ssa.IrType,
    result: ssa.IrType,
    signed_mask: u64 = 0,

    fn internal(f: *const ssa.Function) Signature {
        return .{ .params = f.signature().params, .result = f.ret_type };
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

    fn wrapper(s: Signature, out: *Writer, id: u32, f: *const ssa.Function, stack: bool) !void {
        try out.byte(0); // no locals
        for (s.params, 0..) |p, i| {
            try out.byte(0x20); // local.get
            try out.uleb(@intCast(i));
            if (p == f.param_types[i]) continue;
            if (p.isFloat()) try out.reinterpret(p, f.param_types[i]) else try out.byte(if (s.signed(i)) 0xac else 0xad);
        }
        if (stack) {
            try out.byte(0x42);
            try out.sleb(Layout.page);
        }
        try out.byte(0x10); // call
        try out.uleb(id);
        if (s.result != f.ret_type) {
            if (s.result.isFloat()) try out.reinterpret(f.ret_type, s.result) else try out.byte(0xa7);
        }
        try out.byte(0x0b);
    }
};

/// Only address-taken functions enter the private table. Zero is null and
/// public ABI wrappers cannot be called with the internal frame convention.
pub const Calls = struct {
    a: Allocator,
    functions: usize,
    targets: std.array_hash_map.Auto(u32, void) = .empty,
    types: std.array_hash_map.Auto([ssa.MAX_PARAMS + 3]u8, void) = .empty,
    indirect: bool = false,

    fn deinit(c: *Calls) void {
        c.targets.deinit(c.a);
        c.types.deinit(c.a);
    }

    pub fn slot(c: *Calls, id: u32) !u32 {
        if (id >= c.functions) return error.InvalidWasmCall;
        return size((try c.targets.getOrPut(c.a, id)).index + 1);
    }

    pub fn typeId(c: *Calls, sig: Signature, stack: bool) !u32 {
        if (sig.params.len > ssa.MAX_PARAMS) return error.InvalidWasmSignature;
        var key: [ssa.MAX_PARAMS + 3]u8 = @splat(0);
        key[0] = @intCast(sig.params.len + @intFromBool(stack));
        if (sig.result != .void) key[1] = try valueType(sig.result);
        for (sig.params, 2..) |p, i| key[i] = try valueType(p);
        if (stack) key[sig.params.len + 2] = 0x7e;
        return size((try c.types.getOrPut(c.a, key)).index);
    }

    fn writeTypes(c: *const Calls, w: *Writer) !void {
        try w.uleb(try size(c.types.count()));
        for (c.types.keys()) |key| {
            try w.byte(0x60);
            try w.uleb(key[0]);
            try w.slice(key[2..][0..key[0]]);
            try w.byte(@intFromBool(key[1] != 0));
            if (key[1] != 0) try w.byte(key[1]);
        }
    }
};

/// Page zero remains available for host buffers. The internal ABI passes
/// each frame base by value, so traps cannot leak stack space across calls.
pub const Layout = struct {
    pub const page = 65536;
    pub const stack_limit = page + 1024 * 1024;
    pages: u32 = 0,
    stack_align: u32 = 0,
    rodata: u32 = 0,
    globals: u32 = 0,

    pub fn stack(l: Layout) bool {
        return l.stack_align != 0;
    }

    fn plan(m: *const ssa.Module) !Layout {
        if (m.threads.size != 0 or m.sections.items.len != 0) return error.UnsupportedWasmData;
        if (!ssa.Module.validGlobalAlignment(m.globals_alignment) or m.rodata_alignment == 0 or
            !std.math.isPowerOfTwo(m.rodata_alignment) or m.rodata_alignment > page) return error.InvalidWasmAlignment;
        var l: Layout = .{};
        var memory = m.rodata.items.len != 0 or m.globals.items.len != 0;
        for (m.functions.items) |*f| {
            if (f.machine != null) return error.UnsupportedWasmFunction;
            if (f.param_count > f.param_types.len) return error.InvalidWasmSignature;
            for (f.insts.items(.op), f.insts.items(.rhs)) |op, rhs| {
                if (op == .stack_alloc) {
                    if (rhs == 0 or !std.math.isPowerOfTwo(rhs) or rhs > page) return error.InvalidWasmAlignment;
                    l.stack_align = @max(l.stack_align, rhs);
                }
                memory = memory or op.accessWidth() != 0 or op == .global_addr or op == .str_ptr;
            }
        }
        l.rodata = if (l.stack()) stack_limit else page;
        const end = @as(u64, l.rodata) + try size(m.rodata.items.len);
        l.globals = try size(std.mem.alignForward(u64, end, m.globals_alignment));
        const limit = @as(u64, l.globals) + try size(m.globals.items.len);
        if (limit > 1 << 32) return error.WasmTooLarge;
        if (memory or l.stack()) l.pages = @intCast((limit + page - 1) / page);
        return l;
    }

    pub fn address(base: u32, bytes: []const u8, offset: u32, len: u32) !u32 {
        if (offset > bytes.len or len > bytes.len - offset) return error.InvalidDataPointer;
        return std.math.add(u32, base, offset) catch error.InvalidDataPointer;
    }

    fn segment(w: *Writer, base: u32, bytes: []const u8) !void {
        if (bytes.len == 0) return;
        try w.slice(&.{ 0, 0x41 }); // active segment, i32.const
        try w.sleb(@as(i32, @bitCast(base)));
        try w.byte(0x0b);
        try w.vector(bytes);
    }

    fn data(l: Layout, w: *Writer, m: *const ssa.Module, calls: *Calls) !void {
        const ro = m.rodata.items;
        const rw = m.globals.items;
        try w.uleb(@as(u32, @intFromBool(ro.len != 0)) + @intFromBool(rw.len != 0));
        try segment(w, l.rodata, ro);
        // Virtual calls add a signed 32-bit displacement to the slot address.
        const ro_start = w.bytes.items.len - ro.len;
        for (m.vtable_entries.items) |entry| {
            const offset = entry.rodata_offset;
            if (offset % 4 != 0) return error.InvalidDataPointer;
            const addr = try address(l.rodata, ro, offset, 4);
            const delta = @as(i64, try calls.slot(entry.callee)) - addr;
            const encoded = std.math.cast(i32, delta) orelse return error.WasmTooLarge;
            std.mem.writeInt(i32, w.bytes.items[ro_start + offset ..][0..4], encoded, .little);
        }
        try segment(w, l.globals, rw);
        // Relocate the emitted copy. The same module may be emitted again.
        const start = w.bytes.items.len - rw.len;
        var next: usize = 0;
        for (m.data_pointers.items) |p| {
            if (p.at < next or p.at % 8 != 0 or @as(usize, p.at) + 8 > rw.len) return error.InvalidDataPointer;
            const value = switch (p.target) {
                .rodata => |offset| try address(l.rodata, ro, offset, 0),
                .global => |offset| try address(l.globals, rw, offset, 0),
                .function => |id| try calls.slot(id),
                .external => return error.UnsupportedWasmData,
            };
            std.mem.writeInt(u64, w.bytes.items[start + p.at ..][0..8], value, .little);
            next = @as(usize, p.at) + 8;
        }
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
    const layout = try Layout.plan(module);
    const memory = layout.pages != 0;

    const Wrapper = struct { id: u32, sig: Signature };
    var wrappers: std.ArrayList(Wrapper) = .empty;
    defer wrappers.deinit(a);
    var names: std.StringHashMapUnmanaged(void) = .empty;
    defer names.deinit(a);
    var table = Writer{ .a = a };
    defer table.deinit();
    try table.uleb(try size(exports.len + @intFromBool(memory)));
    if (memory) {
        try names.put(a, "memory", {});
        try table.vector("memory");
        try table.slice(&.{ 2, 0 }); // memory index 0
    }
    for (exports, 0..) |name, i| {
        if (name.len == 0 or std.mem.indexOfScalar(u8, name, 0) != null or !std.unicode.utf8ValidateSlice(name)) return error.InvalidWasmExport;
        if ((try names.getOrPut(a, name)).found_existing) return error.DuplicateWasmExport;
        try table.vector(name);
        try table.byte(0); // function
        const sig = if (signatures.len == 0) Signature.internal(&functions[i]) else signatures[i];
        if (try sig.needsWrapper(&functions[i]) or layout.stack()) {
            try wrappers.append(a, .{ .id = @intCast(i), .sig = sig });
            try table.uleb(count);
            count = std.math.add(u32, count, 1) catch return error.WasmTooLarge;
        } else try table.uleb(@intCast(i));
    }

    var calls = Calls{ .a = a, .functions = functions.len };
    defer calls.deinit();
    var declarations = Writer{ .a = a };
    defer declarations.deinit();
    try declarations.uleb(count);
    for (functions) |*f| try declarations.uleb(try calls.typeId(Signature.internal(f), layout.stack()));
    for (wrappers.items) |wrap| try declarations.uleb(try calls.typeId(wrap.sig, false));

    var code = Writer{ .a = a };
    defer code.deinit();
    var body = Writer{ .a = a };
    defer body.deinit();
    try code.uleb(count);
    for (functions) |*f| {
        body.bytes.clearRetainingCapacity();
        try @import("wasm_body.zig").write(a, &body, module, f, layout, &calls);
        try code.vector(body.bytes.items);
    }
    for (wrappers.items) |wrap| {
        body.bytes.clearRetainingCapacity();
        try wrap.sig.wrapper(&body, wrap.id, &functions[wrap.id], layout.stack());
        try code.vector(body.bytes.items);
    }

    var data = Writer{ .a = a };
    defer data.deinit();
    if (module.globals.items.len != 0 or module.rodata.items.len != 0 or module.data_pointers.items.len != 0 or module.vtable_entries.items.len != 0) {
        try layout.data(&data, module, &calls);
    }

    var out = Writer{ .a = a };
    defer out.deinit();
    var payload = Writer{ .a = a };
    defer payload.deinit();
    try out.slice("\x00asm\x01\x00\x00\x00");
    try calls.writeTypes(&payload);
    try out.section(1, &payload);
    try out.section(3, &declarations);
    const targets = calls.targets.keys();
    if (calls.indirect or targets.len != 0) {
        try payload.slice(&.{ 1, 0x70, 0 }); // one funcref table
        try payload.uleb(try size(targets.len + 1));
        try out.section(4, &payload);
    }
    if (memory) {
        try payload.slice(&.{ 1, 0 });
        try payload.uleb(layout.pages);
        try out.section(5, &payload);
    }
    try out.section(7, &table);
    if (targets.len != 0) {
        try payload.slice(&.{ 1, 0, 0x41, 1, 0x0b }); // active segment at slot one
        try payload.uleb(try size(targets.len));
        for (targets) |target| try payload.uleb(target);
        try out.section(9, &payload);
    }
    try out.section(10, &code);
    if (data.bytes.items.len != 0) try out.section(11, &data);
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

test "wasm back edges read every incoming phi before assigning swapped locals" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "rotate", &.{ .u64, .u64, .u64 }, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    const head = try b.createBlock();
    const body = try b.createBlock();
    const exit = try b.createBlock();
    b.switchToBlock(entry);
    for (0..3) |i| try b.writeVar(@intCast(i), entry, try b.param(@intCast(i)));
    try b.jump(head);
    b.switchToBlock(head);
    const x = try b.readVar(0, head);
    const y = try b.readVar(1, head);
    const count = try b.readVar(2, head);
    try b.branch(try b.cmp(.cmp_ne, count, try b.constU64(0)), body, exit);
    b.switchToBlock(body);
    try b.writeVar(0, body, y);
    try b.writeVar(1, body, x);
    try b.writeVar(2, body, try b.sub(count, try b.constU64(1)));
    try b.jump(head);
    b.switchToBlock(exit);
    try b.ret(x);
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try b.finish());
    const bytes = try emit(a, &m, &.{"rotate"});
    defer a.free(bytes);
    try std.testing.expect(std.mem.indexOf(u8, bytes, &.{ 0x0e, 4, 0, 1, 2, 3, 0 }) != null);
    // Two sets of three reads followed by three writes, at entry and on the back edge.
    var moves: usize = 0;
    for (0..bytes.len - 11) |i| {
        if (bytes[i] == 0x20 and bytes[i + 2] == 0x20 and bytes[i + 4] == 0x20 and
            bytes[i + 6] == 0x21 and bytes[i + 8] == 0x21 and bytes[i + 10] == 0x21) moves += 1;
    }
    try std.testing.expectEqual(2, moves);
}

test "wasm memory guards wide addresses and reserves the export only for memory users" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "move", &.{ .u64, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const base = try b.param(0);
    const ptr = try b.gep(base, try b.param(1), 2);
    const x = try b.load16(ptr, 3);
    try b.store32(base, x, 7);
    try b.ret(x);
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try b.finish());
    try std.testing.expectError(error.DuplicateWasmExport, emit(a, &m, &.{"memory"}));
    const bytes = try emit(a, &m, &.{"move"});
    defer a.free(bytes);
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x06memory\x02\x00") != null);
    try std.testing.expectEqual(2, std.mem.count(u8, bytes, "\x56\x04\x40\x00\x0b"));
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x33\x01\x03") != null);
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x3e\x02\x07") != null);
}

test "wasm nested frames pass the next aligned base privately and check exhaustion" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var outer = try ssa.SsaBuilder.init(a, "outer", &.{}, .u64);
    defer outer.deinit();
    outer.switchToBlock(try outer.createBlock());
    const slot = try outer.stackAlloc(8, 8);
    try outer.store64(slot, try outer.constU64(40), 0);
    const result = try outer.call(1, .u64, &.{});
    try outer.ret(try outer.add(try outer.load64(slot, 0), result));
    _ = try m.addFunction(a, try outer.finish());
    var inner = try ssa.SsaBuilder.init(a, "inner", &.{}, .u64);
    defer inner.deinit();
    inner.switchToBlock(try inner.createBlock());
    const local = try inner.stackAlloc(8, 32);
    try inner.store64(local, try inner.constU64(2), 0);
    try inner.ret(try inner.load64(local, 0));
    _ = try m.addFunction(a, try inner.finish());
    const bytes = try emit(a, &m, &.{"outer"});
    defer a.free(bytes);
    // 8-byte caller plus alignment padding before the call to inner.
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x20\x00\x42\x20\x7c\x10\x01") != null);
    // The export wrapper takes no stack argument and starts at 65536.
    try std.testing.expect(std.mem.endsWith(u8, bytes, "\x00\x42\x80\x80\x04\x10\x00\x0b"));
    const f = &m.functions.items[1];
    const id = std.mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc).?;
    f.insts.items(.lhs)[id] = Layout.stack_limit - Layout.page + 1;
    try std.testing.expectError(error.WasmFrameTooLarge, emit(a, &m, &.{"outer"}));
    f.insts.items(.rhs)[id] = 0;
    try std.testing.expectError(error.InvalidWasmAlignment, emit(a, &m, &.{"outer"}));
}

test "wasm data segments relocate static addresses without mutating the module" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const offset = try m.addRodata(a, "hi");
    const slot = try m.addGlobal(a, &@as([16]u8, @splat(0)), 16);
    try m.addDataPointer(a, .{ .at = slot, .target = .{ .rodata = offset + 1 } });
    try m.addDataPointer(a, .{ .at = slot + 8, .target = .{ .global = slot } });
    var b = try ssa.SsaBuilder.init(a, "read", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const chars = try b.strPtr(offset, 2);
    const address = try b.load64(try b.globalAddr(slot), 0);
    try b.ret(try b.add(try b.load8(chars, 0), try b.load8(address, 0)));
    _ = try m.addFunction(a, try b.finish());
    const bytes = try emit(a, &m, &.{"read"});
    defer a.free(bytes);
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x00\x41\x80\x80\x04\x0b\x02hi") != null);
    try std.testing.expectEqual(Layout.page + 1, std.mem.readInt(u64, bytes[bytes.len - 16 ..][0..8], .little));
    try std.testing.expectEqual(Layout.page + 16 + slot, std.mem.readInt(u64, bytes[bytes.len - 8 ..][0..8], .little));
    try std.testing.expect(std.mem.allEqual(u8, m.globals.items, 0));
    m.data_pointers.items[0].target = .{ .rodata = 3 };
    try std.testing.expectError(error.InvalidDataPointer, emit(a, &m, &.{"read"}));
    m.data_pointers.items[0].target = .{ .function = 1 };
    try std.testing.expectError(error.InvalidWasmCall, emit(a, &m, &.{"read"}));
}

test "wasm function pointers share a private table across globals and virtual calls" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const methods = try m.addVtable(a, &.{}, &.{1});
    const pointer = try m.addGlobal(a, &@as([8]u8, @splat(0)), 8);
    try m.addDataPointer(a, .{ .at = pointer, .target = .{ .function = 1 } });
    var b = try ssa.SsaBuilder.init(a, "invoke", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const reified = try b.reinterpret(try b.fnPtr(1), .u64);
    const first = try b.callIndirect(reified, .u64, &.{try b.constU64(39)});
    const second = try b.callIndirect(try b.load64(try b.globalAddr(pointer), 0), .u64, &.{first});
    const entry = try b.strPtr(methods, 4);
    const shift = try b.constU64(32);
    const delta = try b.binop(.asr, .u64, try b.binop(.shl, .u64, try b.load32(entry, 0), shift), shift);
    try b.ret(try b.callIndirect(try b.add(entry, delta), .u64, &.{second}));
    _ = try m.addFunction(a, try b.finish());
    var target = try ssa.SsaBuilder.init(a, "increment", &.{.u64}, .u64);
    defer target.deinit();
    target.switchToBlock(try target.createBlock());
    const local = try target.stackAlloc(8, 8);
    try target.store64(local, try target.param(0), 0);
    try target.ret(try target.add(try target.load64(local, 0), try target.constU64(1)));
    _ = try m.addFunction(a, try target.finish());
    const bytes = try emit(a, &m, &.{"invoke"});
    defer a.free(bytes);
    // Only the null slot and increment. The export and its wrapper stay private to direct calls.
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x04\x04\x01\x70\x00\x02") != null);
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x09\x07\x01\x00\x41\x01\x0b\x01\x01") != null);
    try std.testing.expectEqual(3, std.mem.count(u8, bytes, "\x11\x01\x00"));
    try std.testing.expectEqual(1, std.mem.readInt(u64, bytes[bytes.len - 8 ..][0..8], .little));
    const offset = std.mem.toBytes(std.mem.nativeToLittle(i32, 1 - Layout.stack_limit));
    try std.testing.expect(std.mem.indexOf(u8, bytes, &offset) != null);
    try std.testing.expect(std.mem.allEqual(u8, m.rodata.items, 0));
    m.vtable_entries.items[0].rodata_offset = 4;
    try std.testing.expectError(error.InvalidDataPointer, emit(a, &m, &.{"invoke"}));
}

test "wasm a dynamic call with no address-taken function still checks its table" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "invoke", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.callIndirect(try b.param(0), .u64, &.{}));
    _ = try m.addFunction(a, try b.finish());
    const bytes = try emit(a, &m, &.{"invoke"});
    defer a.free(bytes);
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x04\x04\x01\x70\x00\x01") != null);
    try std.testing.expect(std.mem.indexOf(u8, bytes, "\x56\x04\x40\x00\x0b\x20\x00\xa7\x11\x01\x00") != null);
}
