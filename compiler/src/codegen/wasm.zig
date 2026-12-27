//! Import-free WebAssembly. Number functions as exports, data and calls reach them. ABI wrappers follow them.
/// The body writer lowers vector values and their loads and stores to SIMD128.
pub const VECTOR_VALUES = true;
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const Allocator = std.mem.Allocator;
const math = std.math;
const mem = std.mem;
const testing = std.testing;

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
        if (from.isIntOrPtr() and to.isIntOrPtr()) {
            // An atomic or a comparison has an i32 result, even when its caller takes a whole word.
            try self.byte(if (try valueType(to) == i64_type) 0xad else 0xa7);
        } else if (from == .f32 and (to == .u32 or to == .u64)) {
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

/// (a, b, n) -> the difference of the first bytes that differ, or zero.
const compare_bytes = "\x01\x01\x7f" ++ // one more i32: the difference
    "\x02\x40\x03\x40" ++ // block, loop
    "\x20\x02\x45\x0d\x01" ++ // leave if n is zero
    "\x20\x00\x2d\x00\x00\x20\x01\x2d\x00\x00\x6b\x22\x03\x0d\x01" ++ // leave if the bytes differ
    "\x20\x00\x41\x01\x6a\x21\x00\x20\x01\x41\x01\x6a\x21\x01\x20\x02\x41\x01\x6b\x21\x02" ++ // the next byte
    "\x0c\x00\x0b\x0b\x20\x03\x0b";

fn size(n: usize) !u32 {
    return math.cast(u32, n) orelse error.WasmTooLarge;
}

pub const i64_type = 0x7e;

pub fn valueType(t: ssa.IrType) !u8 {
    return switch (t) {
        .i1, .u8, .u16, .u32 => 0x7f,
        .u64, .ptr => i64_type,
        .f32 => 0x7d,
        .f64 => 0x7c,
        .u8x16, .u16x8, .u32x4, .u64x2, .f32x4, .f64x2 => 0x7b,
        .void,
        .u8x8,
        .u16x4,
        .u32x2,
        .u64x1,
        .f32x2,
        .f64x1,
        .pair64,
        .pair_ff,
        .pair_if,
        .pair_fi,
        .pair_quad,
        .floats3,
        .floats4,
        .quad_lo,
        .quad_hi,
        .arm_result,
        .variadic_ptr,
        .sysv_ptr,
        .win64_ptr,
        => error.UnsupportedWasmType,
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
        if (s.params.len != f.param_count or s.signed_mask >> @intCast(s.params.len) != 0) {
            return error.InvalidWasmSignature;
        }
        var wrap = s.result != f.ret_type;
        if (wrap and !(f.ret_type == .u64 and (s.result == .u32 or s.result.isFloat()))) {
            return error.InvalidWasmSignature;
        }
        for (s.params, 0..) |p, i| {
            if (s.signed(i) and p != .u32 and p != .u64) return error.InvalidWasmSignature;
            if (p == f.param_types[i]) continue;
            if (f.param_types[i] != .u64 or !(p == .u32 or p.isFloat())) return error.InvalidWasmSignature;
            wrap = true;
        }
        return wrap;
    }

    fn wrapper(s: Signature, out: *Writer, at: u32, f: *const ssa.Function, stack: bool) !void {
        try out.byte(0); // no locals
        for (s.params, 0..) |p, i| {
            try out.byte(0x20); // local.get
            try out.uleb(@intCast(i));
            if (p == f.param_types[i]) continue;
            if (p.isFloat()) {
                try out.reinterpret(p, f.param_types[i]);
            } else {
                try out.byte(if (s.signed(i)) 0xac else 0xad);
            }
        }
        if (stack) {
            try out.byte(0x42);
            try out.sleb(Layout.page);
        }
        try out.byte(0x10); // call
        try out.uleb(at);
        if (s.result != f.ret_type) {
            if (s.result.isFloat()) try out.reinterpret(f.ret_type, s.result) else try out.byte(0xa7);
        }
        try out.byte(0x0b);
    }
};

/// What C programs take from a library and every compiler asks for. The first three are instructions here.
pub const Routine = enum {
    memcpy,
    memmove,
    memset,
    memcmp,
    bcmp,

    pub fn of(import: ssa.Import) ?Routine {
        return if (import.library == null) std.meta.stringToEnum(Routine, import.symbol()) else null;
    }
};

/// Only address-taken functions enter the private table. Zero is null and
/// public ABI wrappers cannot be called with the internal frame convention.
pub const Calls = struct {
    a: Allocator,
    /// Of the module. The image has only those that something in it names.
    functions: usize,
    /// In the order of the image. `functions` itself is the one that compares bytes.
    numbers: std.array_hash_map.Auto(u32, void) = .empty,
    targets: std.array_hash_map.Auto(u32, void) = .empty,
    types: std.array_hash_map.Auto([ssa.MAX_PARAMS + 3]u8, void) = .empty,
    indirect: bool = false,

    /// Where the image has function `id`. The first who asks brings it in.
    pub fn number(c: *Calls, id: usize) !u32 {
        if (id > c.functions) return error.InvalidWasmCall;
        return size((try c.numbers.getOrPut(c.a, try size(id))).index);
    }

    pub fn compare(c: *Calls) !u32 {
        return c.number(c.functions);
    }

    fn deinit(c: *Calls) void {
        c.numbers.deinit(c.a);
        c.targets.deinit(c.a);
        c.types.deinit(c.a);
    }

    pub fn slot(c: *Calls, id: u32) !u32 {
        if (id >= c.functions) return error.InvalidWasmCall;
        _ = try c.number(id);
        return size((try c.targets.getOrPut(c.a, id)).index + 1);
    }

    pub fn typeId(c: *Calls, sig: Signature, stack: bool) !u32 {
        if (sig.params.len > ssa.MAX_PARAMS) return error.InvalidWasmSignature;
        var key: [ssa.MAX_PARAMS + 3]u8 = @splat(0);
        key[0] = @intCast(sig.params.len + @intFromBool(stack));
        if (sig.result != .void) key[1] = if (sig.result == .pair64) pair else try valueType(sig.result);
        for (sig.params, 2..) |p, i| key[i] = try valueType(p);
        if (stack) key[sig.params.len + 2] = 0x7e;
        return size((try c.types.getOrPut(c.a, key)).index);
    }

    /// Of the result, where that is two words.
    const pair = 2;

    fn writeTypes(c: *const Calls, w: *Writer) !void {
        try w.uleb(try size(c.types.count()));
        for (c.types.keys()) |key| {
            try w.byte(0x60);
            try w.uleb(key[0]);
            try w.slice(key[2..][0..key[0]]);
            switch (key[1]) {
                0 => try w.byte(0),
                pair => try w.slice(&.{ 2, i64_type, i64_type }),
                else => |t| try w.slice(&.{ 1, t }),
            }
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
        if (m.sections.items.len != 0) return error.UnsupportedWasmData;
        if (!ssa.Module.validGlobalAlignment(m.globals_alignment) or m.rodata_alignment == 0 or
            !math.isPowerOfTwo(m.rodata_alignment) or m.rodata_alignment > page) return error.InvalidWasmAlignment;
        var l: Layout = .{};
        var memory = m.rodata.items.len != 0 or m.globals.items.len != 0;
        for (m.functions.items) |*f| {
            memory = memory or f.machine != null;
            if (f.param_count > f.param_types.len) return error.InvalidWasmSignature;
            for (f.insts.items(.op), f.insts.items(.rhs)) |op, rhs| {
                if (op == .stack_alloc) {
                    if (rhs == 0 or !math.isPowerOfTwo(rhs) or rhs > page) return error.InvalidWasmAlignment;
                    l.stack_align = @max(l.stack_align, rhs);
                }
                memory = memory or op.accessWidth() != 0 or switch (op) {
                    .global_addr, .str_ptr, .thread_addr, .extern_addr, .peek128, .memchr, .vector => true,
                    .atomic_load, .atomic_store, .atomic_cas => true,
                    .atomic_rmw_add,
                    .atomic_rmw_sub,
                    .atomic_rmw_xchg,
                    .atomic_rmw_and,
                    .atomic_rmw_or,
                    .atomic_rmw_xor,
                    => true,
                    else => false,
                };
            }
        }
        l.rodata = if (l.stack()) stack_limit else page;
        const end = @as(u64, l.rodata) + try size(m.rodata.items.len);
        l.globals = try size(mem.alignForward(u64, end, m.globals_alignment));
        // There is one thread, so the first copy of its variables is the only one. Memory starts as zeros.
        if (m.threads.size != 0) _ = try m.threads.template(m.globals.items.len);
        const limit = @as(u64, l.globals) + try size(@max(
            m.globals.items.len,
            @as(u64, m.threads.at) + m.threads.size,
        ));
        if (limit > 1 << 32) return error.WasmTooLarge;
        if (memory or l.stack()) l.pages = @intCast((limit + page - 1) / page);
        return l;
    }

    pub fn address(base: u32, bytes: usize, offset: u32, len: u32) !u32 {
        if (offset > bytes or len > bytes - offset) return error.InvalidDataPointer;
        return math.add(u32, base, offset) catch error.InvalidDataPointer;
    }

    /// Memory starts as zeros, so a long run of them is left out.
    fn segments(w: *Writer, base: u32, bytes: []const u8) !u32 {
        const gap = 16; // more than another segment costs
        var count: u32 = 0;
        var at: usize = 0;
        while (mem.findNonePos(u8, bytes, at, &.{0})) |start| {
            var end = start + 1;
            while (mem.findNonePos(u8, bytes, end, &.{0})) |next| {
                if (next - end > gap) break;
                end = next + 1;
            }
            try w.slice(&.{ 0, 0x41 }); // active segment, i32.const
            try w.sleb(@as(i32, @bitCast(base + @as(u32, @intCast(start)))));
            try w.byte(0x0b);
            try w.vector(bytes[start..end]);
            count += 1;
            at = end;
        }
        return count;
    }

    /// Writes the segments and returns their number. The module may be emitted again, so only copies are relocated.
    fn data(l: Layout, a: Allocator, w: *Writer, m: *const ssa.Module, calls: *Calls) !u32 {
        const ro = try a.dupe(u8, m.rodata.items);
        defer a.free(ro);
        const rw = try a.dupe(u8, m.globals.items);
        defer a.free(rw);
        // Virtual calls add a signed 32-bit displacement to the slot address.
        for (m.vtable_entries.items) |entry| {
            const offset = entry.rodata_offset;
            if (offset % 4 != 0) return error.InvalidDataPointer;
            const addr = try address(l.rodata, ro.len, offset, 4);
            const delta = @as(i64, try calls.slot(entry.callee)) - addr;
            const encoded = math.cast(i32, delta) orelse return error.WasmTooLarge;
            mem.writeInt(i32, ro[offset..][0..4], encoded, .little);
        }
        if (m.word != 4 and m.word != 8) return error.InvalidDataPointer;
        var next: usize = 0;
        for (m.data_pointers.items) |p| {
            if (p.at < next or p.at % m.word != 0 or @as(usize, p.at) + m.word > rw.len) {
                return error.InvalidDataPointer;
            }
            const value = switch (p.target) {
                .rodata => |offset| try address(l.rodata, ro.len, offset, 0),
                .global => |offset| try address(l.globals, rw.len, offset, 0),
                .function => |id| try calls.slot(id),
                .external => return error.UnsupportedWasmData,
            };
            mem.writeInt(u32, rw[p.at..][0..4], value, .little);
            if (m.word == 8) mem.writeInt(u32, rw[p.at + 4 ..][0..4], 0, .little);
            next = @as(usize, p.at) + m.word;
        }
        return try segments(w, l.rodata, ro) + try segments(w, l.globals, rw);
    }
};

/// A finished module. Nothing is left to link.
pub const CompiledModule = struct {
    bytes: []const u8,
    fn_byte_offsets: std.ArrayListUnmanaged(u32) = .empty,
    /// One for each function, or none at all. The caller keeps them.
    names: []const []const u8 = &.{},

    pub fn deinit(m: *CompiledModule, a: Allocator) void {
        a.free(m.bytes);
        m.fn_byte_offsets.deinit(a);
    }
};

/// What `Module.exports` names, and all that this needs.
pub fn compileModule(a: Allocator, module: *const ssa.Module) !CompiledModule {
    const list = try a.alloc(Exported, module.exports.len);
    defer a.free(list);
    for (list, module.exports) |*to, x| {
        to.* = .{ .name = x.name, .function = x.function, .signature = .{ .params = x.params, .result = x.result } };
    }
    var out: CompiledModule = .{ .bytes = &.{} };
    errdefer out.deinit(a);
    out.bytes = try image(a, module, list, &out.fn_byte_offsets);
    return out;
}

const Exported = struct { name: []const u8, function: u32, signature: Signature };

pub fn emit(a: Allocator, module: *const ssa.Module, exports: []const []const u8) ![]const u8 {
    return emitTyped(a, module, exports, &.{});
}

/// Export `i` is function `i`.
pub fn emitTyped(
    a: Allocator,
    module: *const ssa.Module,
    exports: []const []const u8,
    signatures: []const Signature,
) ![]const u8 {
    if (exports.len > module.functions.items.len) return error.InvalidWasmExport;
    if (signatures.len != 0 and signatures.len != exports.len) return error.InvalidWasmSignature;
    const list = try a.alloc(Exported, exports.len);
    defer a.free(list);
    for (list, exports, 0..) |*to, name, i| {
        to.* = .{
            .name = name,
            .function = @intCast(i),
            .signature = if (signatures.len == 0) .internal(&module.functions.items[i]) else signatures[i],
        };
    }
    return image(a, module, list, null);
}

fn image(
    a: Allocator,
    module: *const ssa.Module,
    exports: []const Exported,
    offsets: ?*std.ArrayListUnmanaged(u32),
) ![]const u8 {
    const functions = module.functions.items;
    if (exports.len == 0) return error.InvalidWasmExport;
    for (module.extern_syms.items) |text| {
        if (Routine.of(try ssa.Import.parse(text)) == null) return error.UnresolvedWasmExternal;
    }
    const layout = try Layout.plan(module);
    const memory = layout.pages != 0;

    var calls = Calls{ .a = a, .functions = functions.len };
    defer calls.deinit();
    var names: std.StringHashMapUnmanaged(void) = .empty;
    defer names.deinit(a);
    for (exports) |x| {
        if (x.function >= functions.len) return error.InvalidWasmExport;
        _ = try calls.number(x.function);
    }
    var data = Writer{ .a = a };
    defer data.deinit();
    const segments = try layout.data(a, &data, module, &calls);

    if (offsets) |list| try list.appendNTimes(a, 0, functions.len);
    var code = Writer{ .a = a };
    defer code.deinit();
    var body = Writer{ .a = a };
    defer body.deinit();
    var declarations = Writer{ .a = a };
    defer declarations.deinit();
    var next: usize = 0;
    while (next < calls.numbers.count()) : (next += 1) {
        const id = calls.numbers.keys()[next];
        if (id == functions.len) {
            try declarations.uleb(try calls.typeId(.{ .params = &.{ .u32, .u32, .u32 }, .result = .u32 }, false));
            try code.vector(compare_bytes);
            continue;
        }
        const f = &functions[id];
        try declarations.uleb(try calls.typeId(Signature.internal(f), layout.stack()));
        body.bytes.clearRetainingCapacity();
        try @import("wasm_body.zig").write(a, &body, module, f, layout, &calls);
        if (offsets) |list| list.items[id] = try size(code.bytes.items.len);
        try code.vector(body.bytes.items);
    }

    var count = try size(calls.numbers.count());
    var table = Writer{ .a = a };
    defer table.deinit();
    try table.uleb(try size(exports.len + @intFromBool(memory)));
    if (memory) {
        try names.put(a, "memory", {});
        try table.vector("memory");
        try table.slice(&.{ 2, 0 }); // memory index 0
    }
    for (exports) |x| {
        const name = x.name;
        const f = &functions[x.function];
        const at = try calls.number(x.function);
        if (name.len == 0 or mem.indexOfScalar(u8, name, 0) != null or !std.unicode.utf8ValidateSlice(name)) {
            return error.InvalidWasmExport;
        }
        if ((try names.getOrPut(a, name)).found_existing) return error.DuplicateWasmExport;
        try table.vector(name);
        try table.byte(0); // function
        if (try x.signature.needsWrapper(f) or layout.stack()) {
            body.bytes.clearRetainingCapacity();
            try x.signature.wrapper(&body, at, f, layout.stack());
            try code.vector(body.bytes.items);
            try declarations.uleb(try calls.typeId(x.signature, false));
            try table.uleb(count);
            count = math.add(u32, count, 1) catch return error.WasmTooLarge;
        } else try table.uleb(at);
    }

    var out = Writer{ .a = a };
    defer out.deinit();
    var payload = Writer{ .a = a };
    defer payload.deinit();
    try out.slice("\x00asm\x01\x00\x00\x00");
    try calls.writeTypes(&payload);
    try out.section(1, &payload);
    try payload.uleb(count);
    try payload.slice(declarations.bytes.items);
    try out.section(3, &payload);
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
        for (targets) |target| try payload.uleb(try calls.number(target));
        try out.section(9, &payload);
    }
    try payload.uleb(count);
    try payload.slice(code.bytes.items);
    try out.section(10, &payload);
    if (segments != 0) {
        try payload.uleb(segments);
        try payload.slice(data.bytes.items);
        try out.section(11, &payload);
    }
    return out.bytes.toOwnedSlice(a);
}

test "wasm module rejects malformed export tables and imports" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, .{ .name = "a" });
    _ = try m.addFunction(a, .{ .name = "b" });
    try testing.expectError(error.InvalidWasmExport, emit(a, &m, &.{}));
    try testing.expectError(error.InvalidWasmExport, emit(a, &m, &.{ "a", "b", "c" }));
    for ([_][]const u8{ "", "\xff", "a\x00b" }) |bad| {
        try testing.expectError(error.InvalidWasmExport, emit(a, &m, &.{bad}));
    }
    try testing.expectError(error.DuplicateWasmExport, emit(a, &m, &.{ "a", "a" }));
    const sig: Signature = .{ .params = &.{.u64}, .result = .f64 };
    try testing.expectError(error.InvalidWasmSignature, emitTyped(a, &m, &.{ "a", "b" }, &.{sig}));
    try testing.expectError(error.InvalidWasmSignature, emitTyped(a, &m, &.{"a"}, &.{sig}));
    _ = try m.internExternSym(a, "host");
    try testing.expectError(error.UnresolvedWasmExternal, emit(a, &m, &.{"a"}));
}

test "wasm an atomic value widens to its word without a sign and a word narrows to its low bits" {
    const a = testing.allocator;
    var out = Writer{ .a = a };
    defer out.deinit();
    try out.reinterpret(.u32, .u64);
    try out.reinterpret(.ptr, .u32);
    try out.reinterpret(.i1, .ptr);
    try out.reinterpret(.u64, .ptr);
    try testing.expectEqualSlices(u8, &.{ 0xad, 0xa7, 0xad }, out.bytes.items);
}

test "wasm converts comparison results and unsigned narrow words directly to floats" {
    const a = testing.allocator;
    for ([_]ssa.IrType{ .f32, .f64 }) |result| {
        for ([_]bool{ false, true }) |signed| {
            var b = try ssa.SsaBuilder.init(a, "score", &.{.u32}, result);
            defer b.deinit();
            b.switchToBlock(try b.createBlock());
            const word = try b.param(0);
            const nonzero = try b.cmp(.cmp_ne, word, try b.constU64(0));
            const flag = try b.convertFloat(nonzero, result, signed);
            try b.ret(try b.fadd(flag, try b.convertFloat(word, result, signed)));
            var m: ssa.Module = .{};
            defer m.deinit(a);
            _ = try m.addFunction(a, try b.finish());
            const bytes = try emit(a, &m, &.{"score"});
            defer a.free(bytes);
            // Neither input can have the sign bit of an SSA word set.
            try testing.expectEqual(2, mem.countScalar(u8, bytes, if (result == .f32) 0xb3 else 0xb8));
        }
    }
}

test "wasm bit counts keep shared arithmetic and return the word width for zero" {
    const Bits = @import("../ir/opt.zig").BitCount;
    const Build = struct {
        b: *ssa.SsaBuilder,
        predecessor: ssa.ValueId = ssa.NONE,

        pub fn binary(e: *@This(), op: ssa.Op, x: u32, y: u32) !u32 {
            return e.b.binop(op, .u64, x, y);
        }

        pub fn immediate(e: *@This(), op: ssa.Op, x: u32, value: u64) !u32 {
            const result = try e.binary(op, x, try e.b.constU64(value));
            if (op == .sub and value == 1) e.predecessor = result;
            return result;
        }
    };
    const a = testing.allocator;
    const Case = enum { first, last, shared, zero };
    for ([_]Case{ .first, .last, .shared, .zero }) |case| {
        var b = try ssa.SsaBuilder.init(a, "bits", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = if (case == .zero) try b.constU64(0) else try b.param(0);
        var e = Build{ .b = &b };
        const n = if (case == .last) try Bits.highest(&e, x) else try Bits.trailing(&e, x);
        try b.ret(if (case == .shared) try b.add(n, e.predecessor) else n);
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const bytes = try emit(a, &m, &.{"bits"});
        defer a.free(bytes);
        if (case == .last) {
            try testing.expect(mem.indexOf(u8, bytes, &.{ 0x20, 0, 0x79 }) != null);
        } else {
            // i64.clz followed by i64.sub. The subtraction forming x-1
            // remains shared with the other reader of the predecessor.
            try testing.expect(mem.indexOf(u8, bytes, &.{ 0x79, 0x7d }) != null);
            try testing.expectEqual(2, mem.countScalar(u8, bytes, 0x7d));
        }
        var multiplier = Writer{ .a = a };
        defer multiplier.deinit();
        try multiplier.sleb(0x0101_0101_0101_0101);
        try testing.expect(mem.indexOf(u8, bytes, multiplier.bytes.items) == null);
        var interp = ssa.Interp.init(a, &m, .{});
        const result = try interp.call(0, &.{.{ .word = 0 }});
        try testing.expectEqual(@as(u64, if (case == .shared) 63 else 64), result.word);
    }
}

test "wasm bit counts take only the low word and require a truncated product" {
    const a = testing.allocator;
    for ([_]bool{ false, true }) |truncated| {
        var b = try ssa.SsaBuilder.init(a, "ones", &.{.u64}, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const mask = try b.constU64(math.maxInt(u32));
        const x = try b.bitAnd(try b.param(0), mask);
        const halves = try b.bitAnd(try b.lsr(x, try b.constU64(1)), try b.constU64(0x5555_5555));
        const pairs = try b.bitAnd(try b.sub(x, halves), mask);
        const m4 = try b.constU64(0x3333_3333);
        const low = try b.bitAnd(pairs, m4);
        const high = try b.bitAnd(try b.lsr(pairs, try b.constU64(2)), m4);
        const groups = try b.bitAnd(try b.add(low, high), mask);
        const sum = try b.bitAnd(try b.add(groups, try b.lsr(groups, try b.constU64(4))), mask);
        const bytes = try b.bitAnd(sum, try b.constU64(0x0f0f_0f0f));
        const product = try b.mul(bytes, try b.constU64(0x0101_0101));
        try b.ret(try b.lsr(if (truncated) try b.bitAnd(product, mask) else product, try b.constU64(24)));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const image_bytes = try emit(a, &m, &.{"ones"});
        defer a.free(image_bytes);
        // local.get 0, i32.wrap_i64, i32.popcnt, i64.extend_i32_u.
        const selected = mem.indexOf(u8, image_bytes, "\x20\x00\xa7\x69\xad") != null;
        try testing.expectEqual(truncated, selected);
    }
}

test "wasm module exports an i32 wrapper over wide slots with both extensions" {
    const a = testing.allocator;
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
    try testing.expectEqualSlices(u8, "\x00asm\x01\x00\x00\x00", try reader.take(8));
    for ([_]u8{ 1, 3, 7, 10 }) |section| {
        try testing.expectEqual(section, try reader.takeByte());
        const len = try reader.takeLeb128(u32);
        var payload = std.Io.Reader.fixed(try reader.take(len));
        const count = try payload.takeLeb128(u32);
        try testing.expectEqual(@as(u32, if (section == 7) 1 else 2), count);
        if (section == 7) {
            try testing.expectEqualSlices(u8, "\x03sum\x00\x01", payload.buffered());
        } else if (section == 10) {
            const first = try payload.takeLeb128(u32);
            _ = try payload.take(first);
            const second = try payload.takeLeb128(u32);
            try testing.expectEqualSlices(u8, "\x00\x20\x00\xac\x20\x01\xad\x10\x00\xa7\x0b", try payload.take(second));
            try testing.expectEqual(@as(usize, 0), payload.bufferedLen());
        }
    }
    try testing.expectEqual(@as(usize, 0), reader.bufferedLen());
}

test "wasm back edges read every incoming phi before assigning swapped locals" {
    const a = testing.allocator;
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
    // One loop, and no table of blocks.
    try testing.expectEqual(1, mem.count(u8, bytes, &.{ 0x03, 0x40 }));
    try testing.expect(mem.indexOf(u8, bytes, &.{ 0x0e, 4, 0, 1, 2, 3, 0 }) == null);
    // Two sets of three reads followed by three writes, at entry and on the back edge.
    var moves: usize = 0;
    for (0..bytes.len - 11) |i| {
        if (bytes[i] == 0x20 and bytes[i + 2] == 0x20 and bytes[i + 4] == 0x20 and
            bytes[i + 6] == 0x21 and bytes[i + 8] == 0x21 and bytes[i + 10] == 0x21) moves += 1;
    }
    try testing.expectEqual(2, moves);
}

test "wasm memory takes an address of 32 bits as it is and reserves the export only for memory users" {
    const a = testing.allocator;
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
    try testing.expectError(error.DuplicateWasmExport, emit(a, &m, &.{"memory"}));
    const bytes = try emit(a, &m, &.{"move"});
    defer a.free(bytes);
    try testing.expect(mem.indexOf(u8, bytes, "\x06memory\x02\x00") != null);
    // No test before an access: a register holds no more than an address has.
    try testing.expectEqual(0, mem.count(u8, bytes, "\x56\x04\x40\x00\x0b"));
    try testing.expect(mem.indexOf(u8, bytes, "\x33\x01\x03") != null);
    try testing.expect(mem.indexOf(u8, bytes, "\x3e\x02\x07") != null);
}

test "wasm unsigned vector comparisons require zero and matching unsigned widths" {
    const a = testing.allocator;
    const Case = struct {
        sub: ssa.VectorOp = .vqsub_u8x16,
        eq: ssa.VectorOp = .veq_u8x16,
        splat: ssa.VectorOp = .vsplat64,
        zero: u64 = 0,
        invert: ?u64 = null,
        shared: bool = false,
        retain_eq: bool = false,
        unsupported: bool = false,
        want: ?u8 = null,
    };
    const all = math.maxInt(u64);
    for ([_]Case{
        .{ .want = 42 },
        .{ .invert = all, .want = 40 },
        .{ .splat = .splat, .invert = 0xff, .want = 40 },
        .{ .splat = .vsplat32, .invert = 0xffffffff, .want = 40 },
        .{ .sub = .vqsub_u16x8, .eq = .veq_u16x8, .want = 52 },
        .{ .sub = .vqsub_u16x8, .eq = .veq_u16x8, .invert = all, .want = 50 },
        .{ .zero = 1 },
        .{ .eq = .veq_u16x8 },
        .{ .sub = .vqsub_i8x16 },
        .{ .invert = all - 1, .want = 42 },
        .{ .invert = 0xff, .want = 42 },
        .{ .shared = true, .invert = all, .want = 40 },
        .{ .retain_eq = true, .invert = all, .want = 40 },
        .{ .unsupported = true, .invert = all },
    }) |case| {
        var b = try ssa.SsaBuilder.init(a, "order", &.{ .u64, .u64 }, .u64);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const first = try b.param(0);
        const x = try b.v128(.vsplat64, first, ssa.NONE);
        const y = try b.v128(.vsplat64, try b.param(1), ssa.NONE);
        const sub = try b.v128(case.sub, x, y);
        const zero = try b.v128(case.splat, try b.constU64(case.zero), ssa.NONE);
        const eq = try b.v128(case.eq, zero, sub);
        const mask = if (case.invert) |bits|
            try b.v128(.vxor128, try b.v128(case.splat, try b.constU64(bits), ssa.NONE), eq)
        else
            eq;
        const result = if (case.shared or case.retain_eq)
            try b.v128(.vor128, if (case.shared) sub else eq, mask)
        else
            mask;
        // An unrelated shift with a runtime count still needs the normal backend check.
        if (case.unsupported) _ = try b.v128(.shrn, x, first);
        try b.ret(try b.v128(.vword0, result, ssa.NONE));
        var m: ssa.Module = .{};
        defer m.deinit(a);
        _ = try m.addFunction(a, try b.finish());
        const bytes = emit(a, &m, &.{"order"}) catch |err| {
            if (case.unsupported and err == error.UnsupportedWasmOperation) continue;
            return err;
        };
        defer a.free(bytes);
        try testing.expect(!case.unsupported);
        for ([_]u8{ 40, 42, 50, 52 }) |op| {
            const want = case.want == op or (case.retain_eq and op == 42);
            try testing.expectEqual(want, mem.indexOf(u8, bytes, &.{ 0xfd, op }) != null);
        }
        if (case.want != null) {
            const subtract = if (case.sub == .vqsub_u16x8) "\xfd\x93\x01" else "\xfd\x73";
            try testing.expectEqual(case.shared, mem.indexOf(u8, bytes, subtract) != null);
            const partial = case.invert != null and (case.want == 42 or case.want == 52);
            try testing.expectEqual(partial, mem.indexOf(u8, bytes, "\xfd\x51") != null);
        }
    }
}

test "wasm horizontal double sum adds the low lane to the high lane" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "sum", &.{.ptr}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const x = try b.load128(.f64x2, try b.param(0), 0);
    const sum = try b.v128(.vsum_f64x2, x, ssa.NONE);
    const both = try b.v128(.vsplat64, sum, ssa.NONE);
    try b.ret(try b.v128(.vword1, both, ssa.NONE));
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try b.finish());
    const bytes = try emit(a, &m, &.{"sum"});
    defer a.free(bytes);
    try testing.expect(mem.indexOf(u8, bytes, "\xfd\x1d\x00\xbf") != null);
    try testing.expect(mem.indexOf(u8, bytes, "\xfd\x1d\x01\xbf\xa0") != null);
    try testing.expect(mem.indexOf(u8, bytes, "\xfd\x14") != null);
}

test "wasm a store reads the bits of a float that already left the operand stack" {
    const a = testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "write", &.{ .u64, .f64 }, .void);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const address = try b.param(0);
    const value = try b.fneg(try b.param(1));
    try b.store64(address, try b.reinterpret(value, .u64), 0);
    try b.ret(null);
    var m: ssa.Module = .{};
    defer m.deinit(a);
    _ = try m.addFunction(a, try b.finish());
    const bytes = try emit(a, &m, &.{"write"});
    defer a.free(bytes);
    // The negation has no local.set. The store must read the local that held its bits.
    try testing.expect(mem.endsWith(u8, bytes, "\x9a\xbd\x21\x02\x20\x00\xa7\x20\x02\x37\x03\x00\x0b"));
}

test "wasm nested frames pass the next aligned base privately and check exhaustion" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var outer = try ssa.SsaBuilder.init(a, "outer", &.{}, .u64);
    defer outer.deinit();
    outer.switchToBlock(try outer.createBlock());
    const slot = try outer.stackAlloc(8, 8);
    try outer.store64(slot, try outer.constU64(40), 0);
    const result = try outer.call(2, .u64, &.{});
    try outer.ret(try outer.add(try outer.load64(slot, 0), result));
    _ = try m.addFunction(a, try outer.finish());
    // Function 1 goes uncalled. Its result cannot cross this ABI, and it should occupy no slot in the image.
    _ = try m.addFunction(a, .{ .name = "unused", .ret_type = .u8x8 });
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
    try testing.expect(mem.indexOf(u8, bytes, "\x20\x00\x42\x20\x7c\x10\x01") != null);
    // The export wrapper takes no stack argument and starts at 65536.
    try testing.expect(mem.endsWith(u8, bytes, "\x00\x42\x80\x80\x04\x10\x00\x0b"));
    const f = &m.functions.items[2];
    const id = mem.findScalar(ssa.Op, f.insts.items(.op), .stack_alloc).?;
    f.insts.items(.lhs)[id] = Layout.stack_limit - Layout.page + 1;
    try testing.expectError(error.WasmFrameTooLarge, emit(a, &m, &.{"outer"}));
    f.insts.items(.rhs)[id] = 0;
    try testing.expectError(error.InvalidWasmAlignment, emit(a, &m, &.{"outer"}));
}

test "wasm data segments relocate static addresses without mutating the module" {
    const a = testing.allocator;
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
    try testing.expect(mem.indexOf(u8, bytes, "\x00\x41\x80\x80\x04\x0b\x02hi") != null);
    // The zeros before and behind the two addresses are not in the file.
    var words: [16]u8 = undefined;
    mem.writeInt(u64, words[0..8], Layout.page + 1, .little);
    mem.writeInt(u64, words[8..], Layout.page + 16 + slot, .little);
    const kept = mem.trimEnd(u8, &words, "\x00");
    try testing.expect(mem.endsWith(u8, bytes, kept));
    try testing.expectEqual(kept.len, bytes[bytes.len - kept.len - 1]);
    try testing.expect(mem.allEqual(u8, m.globals.items, 0));
    m.data_pointers.items[0].target = .{ .rodata = 3 };
    try testing.expectError(error.InvalidDataPointer, emit(a, &m, &.{"read"}));
    m.data_pointers.items[0].target = .{ .function = 1 };
    try testing.expectError(error.InvalidWasmCall, emit(a, &m, &.{"read"}));
}

test "wasm function pointers share a private table across globals and virtual calls" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    const methods = try m.addVtable(a, &.{}, &.{2});
    const pointer = try m.addGlobal(a, &@as([8]u8, @splat(0)), 8);
    try m.addDataPointer(a, .{ .at = pointer, .target = .{ .function = 2 } });
    var b = try ssa.SsaBuilder.init(a, "invoke", &.{}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    const reified = try b.reinterpret(try b.fnPtr(2), .u64);
    const first = try b.callIndirect(reified, .u64, &.{try b.constU64(39)});
    const second = try b.callIndirect(try b.load64(try b.globalAddr(pointer), 0), .u64, &.{first});
    const entry = try b.strPtr(methods, 4);
    const shift = try b.constU64(32);
    const delta = try b.binop(.asr, .u64, try b.binop(.shl, .u64, try b.load32(entry, 0), shift), shift);
    try b.ret(try b.callIndirect(try b.add(entry, delta), .u64, &.{second}));
    _ = try m.addFunction(a, try b.finish());
    // Sparse IDs must agree in each of the table, data and code.
    _ = try m.addFunction(a, .{ .name = "unused" });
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
    try testing.expect(mem.indexOf(u8, bytes, "\x04\x04\x01\x70\x00\x02") != null);
    try testing.expect(mem.indexOf(u8, bytes, "\x09\x07\x01\x00\x41\x01\x0b\x01\x01") != null);
    try testing.expectEqual(3, mem.count(u8, bytes, "\x11\x01\x00"));
    // One byte is all of the pointer that is not zero.
    try testing.expect(mem.endsWith(u8, bytes, "\x0b\x01\x01"));
    const offset = mem.toBytes(mem.nativeToLittle(i32, 1 - Layout.stack_limit));
    try testing.expect(mem.indexOf(u8, bytes, &offset) != null);
    try testing.expect(mem.allEqual(u8, m.rodata.items, 0));
    m.vtable_entries.items[0].rodata_offset = 4;
    try testing.expectError(error.InvalidDataPointer, emit(a, &m, &.{"invoke"}));
}

test "wasm a dynamic call with no address-taken function still checks its table" {
    const a = testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "invoke", &.{.u64}, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.ret(try b.callIndirect(try b.param(0), .u64, &.{}));
    _ = try m.addFunction(a, try b.finish());
    const bytes = try emit(a, &m, &.{"invoke"});
    defer a.free(bytes);
    try testing.expect(mem.indexOf(u8, bytes, "\x04\x04\x01\x70\x00\x01") != null);
    try testing.expect(mem.indexOf(u8, bytes, "\x20\x00\xa7\x11\x01\x00") != null);
}
