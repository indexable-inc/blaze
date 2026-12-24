//! Takes out of a program what `Module.entries` cannot reach: functions, constants, statics, thread-locals and
//! imports. The front end asks for an instance once anything names it, and the optimizer then inlines most of them
//! away, so this runs after inlining too. It knows no name and no library: something stays only if an entry, or
//! something that stays, holds its address. A vtable holds the addresses of all methods of a trait, and most of them
//! are never called through one: there an entry also needs a call that asks for its method.
//!
//! A function that goes keeps its number and loses its body, so that every table by function stays right.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const A = std.mem.Allocator;
const Module = ssa.Module;
const Piece = Module.Piece;

pub const What = enum {
    /// Bodies, and the addresses in data that nobody can read any more.
    functions,
    /// Also closes the gaps in the data, and leaves out imports that nothing names.
    all,
};

/// `m` owns the list of its functions. All else may belong to someone else, and is replaced instead of changed.
/// `a` is an arena.
pub fn run(a: A, m: *Module, what: What) !void {
    if (!@import("passes.zig").runs(.reach)) return;
    const entries = m.entries orelse return;
    std.debug.assert(entries.len != 0);
    var temp = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer temp.deinit();
    var r: Reach = try .init(temp.allocator(), m);
    try r.walk(entries);
    for (m.functions.items, r.functions) |*f, there| if (!there and !f.absent()) {
        f.* = .{ .name = f.name };
    };
    if (what == .functions or r.fixed) return r.unlink(a);
    try r.close(a);
}

/// Marks the functions as cold that nothing calls or names but code that cannot return any more: what makes the text of
/// a panic, the backtrace, the unwinder's questions. They are most of a small program, and are then compiled to be small.
/// The mark is a price and no fact: a program does the same with any other marks. `m` owns the list of its functions.
pub fn markDoomed(m: *Module) !void {
    if (!@import("passes.zig").runs(.doomed)) return;
    const entries = m.entries orelse return;
    var temp = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer temp.deinit();
    var r: Reach = try .init(temp.allocator(), m);
    var blocks = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
    defer blocks.deinit();
    r.returns = &blocks;
    try r.walk(entries);
    for (m.functions.items, r.functions) |*f, there| {
        // Who measured the program knows better.
        if (!there and !f.absent() and f.profile_count == 0) f.attrs.cold = true;
    }
}

/// Constants or globals.
const Area = struct {
    global: bool,
    /// By place. None overlap.
    pieces: []const Piece,
    there: []bool,
    /// Where each piece comes to lie.
    to: []u32 = &.{},

    fn init(a: A, m: *const Module, global: bool) !Area {
        var list: std.ArrayList(Piece) = .empty;
        for (m.pieces.items) |p| if (p.global == global) try list.append(a, p);
        std.mem.sortUnstable(Piece, list.items, {}, struct {
            fn less(_: void, x: Piece, y: Piece) bool {
                return if (x.at != y.at) x.at < y.at else x.len < y.len;
            }
        }.less);
        var n: usize = 0;
        for (list.items) |p| {
            if (n != 0) {
                const last = &list.items[n - 1];
                // Two constants can share bytes.
                if (p.at < last.at + last.len or p.at == last.at) {
                    last.len = @max(last.len, p.at + p.len - last.at);
                    last.alignment = @max(last.alignment, p.alignment);
                    last.kept = last.kept or p.kept;
                    last.writable = last.writable or p.writable;
                    continue;
                }
            }
            list.items[n] = p;
            n += 1;
        }
        const there = try a.alloc(bool, n);
        @memset(there, false);
        return .{ .global = global, .pieces = list.items[0..n], .there = there };
    }

    fn holds(x: Area, at: u32) ?u32 {
        const i = x.find(at) orelse return null;
        return if (at < x.pieces[i].at + x.pieces[i].len) i else null;
    }

    /// The piece that holds `at`, or else the one that ends there.
    fn find(x: Area, at: u32) ?u32 {
        const i = std.sort.upperBound(Piece, x.pieces, at, struct {
            fn order(place: u32, p: Piece) std.math.Order {
                return std.math.order(place, p.at);
            }
        }.order);
        if (i == 0) return null;
        const p = x.pieces[i - 1];
        return if (at <= p.at + p.len) @intCast(i - 1) else null;
    }
};

const Reach = struct {
    a: A,
    m: *Module,
    functions: []bool,
    imports: []bool,
    threads: []bool,
    constants: Area,
    globals: Area,
    work: std.ArrayList(union(enum) { function: u32, constant: u32, global: u32 }) = .empty,
    /// Something here holds a place that cannot change: compiled C, assembly, or an address in no piece.
    fixed: bool,
    /// Then only what a function does before it is lost counts. Holds what is known of one function at a time.
    returns: ?*std.heap.ArenaAllocator = null,
    /// By `VtableEntry.asked`: whether some function here asks for it, and else which entries wait for that.
    methods: std.AutoHashMapUnmanaged(u32, Method) = .empty,

    const Method = struct { asked: bool = false, waiting: std.ArrayList(u32) = .empty };

    fn init(a: A, m: *Module) !Reach {
        const r: Reach = .{
            .a = a,
            .m = m,
            .functions = try a.alloc(bool, m.functions.items.len),
            .imports = try a.alloc(bool, m.extern_syms.items.len),
            .threads = try a.alloc(bool, m.threads.offsets.len),
            .constants = try .init(a, m, false),
            .globals = try .init(a, m, true),
            // The program finds what is in a section by where the section starts and ends.
            .fixed = m.sections.items.len != 0,
        };
        @memset(r.functions, false);
        @memset(r.imports, false);
        @memset(r.threads, false);
        return r;
    }

    fn area(r: *Reach, global: bool) *Area {
        return if (global) &r.globals else &r.constants;
    }

    fn function(r: *Reach, id: u32) !void {
        if (id >= r.functions.len) return error.InvalidFunctionReference;
        if (r.functions[id]) return;
        r.functions[id] = true;
        try r.work.append(r.a, .{ .function = id });
    }

    /// An entry of a table that is here.
    fn entry(r: *Reach, s: ssa.VtableEntry) !void {
        if (s.asked == ssa.NONE) return r.function(s.callee);
        const m = try r.methods.getOrPutValue(r.a, s.asked, .{});
        if (m.value_ptr.asked) return r.function(s.callee);
        try m.value_ptr.waiting.append(r.a, s.callee);
    }

    fn ask(r: *Reach, method: u32) !void {
        const m = try r.methods.getOrPutValue(r.a, method, .{});
        if (m.value_ptr.asked) return;
        m.value_ptr.asked = true;
        for (m.value_ptr.waiting.items) |id| try r.function(id);
        m.value_ptr.waiting = .empty;
    }

    fn data(r: *Reach, global: bool, at: u32) !void {
        const x = r.area(global);
        // The addresses outside all pieces stay in any case.
        const i = x.find(at) orelse {
            r.fixed = true;
            return;
        };
        if (x.there[i]) return;
        x.there[i] = true;
        try r.work.append(r.a, if (global) .{ .global = i } else .{ .constant = i });
    }

    /// The same for an address that does not say what it belongs to: also what ends there.
    fn around(r: *Reach, global: bool, at: u32) !void {
        try r.data(global, at);
        const x = r.area(global);
        const i = x.find(at -| 1) orelse return;
        if (x.pieces[i].at + x.pieces[i].len == at) try r.data(global, x.pieces[i].at);
    }

    fn import(r: *Reach, sym: u32) !void {
        if (sym >= r.imports.len) return error.InvalidSymbol;
        if (r.imports[sym]) return;
        r.imports[sym] = true;
        // The program itself can define what it imports.
        for (r.m.definitions.items) |d| if (d.sym == sym) switch (d.at) {
            .code => |c| try r.function(c.function),
            .global => |at| try r.around(true, at),
        };
    }

    fn pointer(r: *Reach, p: ssa.DataPointer) !void {
        switch (p.target) {
            .function => |id| try r.function(id),
            .external => |to| try r.import(to.sym),
            .rodata, .global => |at| if (p.object == ssa.NONE)
                try r.around(p.target == .global, at)
            else
                try r.data(p.target == .global, p.object),
        }
    }

    fn thread(r: *Reach, number: u32) !void {
        if (number >= r.threads.len) return error.InvalidThreadLocal;
        if (r.threads[number]) return;
        r.threads[number] = true;
        const start = r.m.threads.at + r.m.threads.offsets[number];
        for (r.pointersIn(start, start + r.m.threads.shapes[number].len)) |p| try r.pointer(p);
    }

    fn pointersIn(r: *const Reach, start: usize, end: usize) []const ssa.DataPointer {
        const list = r.m.data_pointers.items;
        const order = struct {
            fn order(at: usize, p: ssa.DataPointer) std.math.Order {
                return std.math.order(at, p.at);
            }
        }.order;
        const first = std.sort.lowerBound(ssa.DataPointer, list, start, order);
        return list[first..][0..std.sort.lowerBound(ssa.DataPointer, list[first..], end, order)];
    }

    /// Whether the thread-locals' first bytes are here.
    fn threaded(t: ssa.Threads, at: u32) bool {
        return t.offsets.len != 0 and at >= t.at;
    }

    fn walk(r: *Reach, entries: []const ssa.FnId) !void {
        const m = r.m;
        for (entries) |id| try r.function(id);
        if (r.returns == null) if (m.personality) |id| try r.function(id);
        for (r.constants.pieces, 0..) |p, i| if (p.kept) try r.data(false, r.constants.pieces[i].at);
        for (r.globals.pieces, 0..) |p, i| if (p.kept) try r.data(true, r.globals.pieces[i].at);
        for (m.data_pointers.items) |p| if (r.globals.holds(p.at) == null and !threaded(m.threads, p.at)) {
            r.fixed = true;
            try r.pointer(p);
        };
        // By place, as they are made.
        const slots = m.vtable_entries.items;
        std.debug.assert(std.sort.isSorted(ssa.VtableEntry, slots, {}, struct {
            fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
                return x.rodata_offset < y.rodata_offset;
            }
        }.less));
        for (slots) |s| if (r.constants.holds(s.rodata_offset) == null) {
            r.fixed = true;
            try r.function(s.callee);
        };
        // Ends, as each function and each piece comes in once.
        while (r.work.pop()) |next| switch (next) {
            .function => |id| try r.body(&m.functions.items[id]),
            .global => |i| {
                const p = r.globals.pieces[i];
                for (r.pointersIn(p.at, p.at + p.len)) |x| try r.pointer(x);
            },
            .constant => |i| {
                const p = r.constants.pieces[i];
                const first = std.sort.lowerBound(ssa.VtableEntry, slots, p.at, struct {
                    fn order(at: u32, s: ssa.VtableEntry) std.math.Order {
                        return std.math.order(at, s.rodata_offset);
                    }
                }.order);
                for (slots[first..]) |s| {
                    if (s.rodata_offset >= p.at + p.len) break;
                    try r.entry(s);
                }
            },
        };
    }

    fn body(r: *Reach, f: *const ssa.Function) !void {
        if (f.machine) |x| {
            for (x.refs) |ref| switch (ref.kind) {
                .call, .function => |id| try r.function(id),
                .external => |sym| {
                    try r.import(sym);
                    r.fixed = true;
                },
                .rodata, .global => |at| {
                    try r.around(ref.kind == .global, at);
                    r.fixed = true;
                },
                // Its number and its distance stand in the bytes of the code.
                .thread => |t| {
                    try r.thread(t.number);
                    r.fixed = true;
                },
            };
            for (x.fields) |field| {
                r.fixed = true;
                switch (field.target) {
                    .global => |at| try r.around(true, at),
                    .symbol => |sym| try r.import(sym),
                    .thread => |t| try r.thread(t.number),
                    .code, .absolute, .tls_index => {},
                }
            }
            return;
        }
        const lost = if (r.returns) |temp| blk: {
            _ = temp.reset(.retain_capacity);
            break :blk try @import("dce_layout.zig").doomed(temp.allocator(), f);
        } else null;
        const lhs = f.insts.items(.lhs);
        const aux = f.insts.items(.aux);
        for (f.insts.items(.op), 0..) |op, i| if (lost == null or !lost.?.get(i)) switch (op) {
            .call, .fn_ptr => try r.function(aux[i]),
            .str_ptr, .global_addr => try r.data(op == .global_addr, lhs[i]),
            .extern_addr => try r.import(lhs[i]),
            .thread_addr => try r.thread(lhs[i]),
            .load32 => if (aux[i] != ssa.NONE) try r.ask(aux[i]),
            else => {},
        };
    }

    fn slotStays(r: *const Reach, s: ssa.VtableEntry) bool {
        const i = r.constants.holds(s.rodata_offset) orelse return true;
        return r.constants.there[i] and (s.asked == ssa.NONE or r.methods.get(s.asked).?.asked);
    }

    fn pointerStays(r: *const Reach, p: ssa.DataPointer) bool {
        if (r.globals.holds(p.at)) |i| return r.globals.there[i];
        if (!threaded(r.m.threads, p.at)) return true;
        return r.threads[local(r.m.threads, p.at).?];
    }

    /// The thread-local whose first bytes hold `at`.
    fn local(t: ssa.Threads, at: u32) ?usize {
        for (t.offsets, t.shapes, 0..) |offset, shape, i| {
            const start = t.at + offset;
            if (at >= start and at < start + shape.len) return i;
        }
        return null;
    }

    /// The data stays where it is. Its addresses of functions that are gone become zeros.
    fn unlink(r: *Reach, a: A) !void {
        const m = r.m;
        var slots: std.ArrayListUnmanaged(ssa.VtableEntry) = try .initCapacity(a, m.vtable_entries.items.len);
        // From here on a call can be inlined and its load may go, so no mark says who reads what stays.
        for (m.vtable_entries.items) |s| if (r.slotStays(s)) slots.appendAssumeCapacity(.{ .rodata_offset = s.rodata_offset, .callee = s.callee });
        m.vtable_entries = slots;
        var pointers: std.ArrayListUnmanaged(ssa.DataPointer) = try .initCapacity(a, m.data_pointers.items.len);
        for (m.data_pointers.items) |p| if (r.pointerStays(p)) pointers.appendAssumeCapacity(p);
        m.data_pointers = pointers;
    }

    /// What stays moves together. Neighbours that both stay keep their distance, because the end of one can be the start
    /// of the next and an address there does not say which of them it means.
    fn layout(r: *Reach, x: *Area) !u32 {
        x.to = try r.a.alloc(u32, x.pieces.len);
        var end: u32 = 0;
        var i: usize = 0;
        while (i < x.pieces.len) {
            if (!x.there[i]) {
                i += 1;
                continue;
            }
            var last = i;
            var alignment: u32 = 1;
            while (last < x.pieces.len and x.there[last]) : (last += 1) alignment = @max(alignment, x.pieces[last].alignment);
            // The first place behind `end` that lies as the old one did.
            const start = end + ((x.pieces[i].at -% end) & (alignment - 1));
            for (x.pieces[i..last], x.to[i..last]) |p, *to| to.* = start + (p.at - x.pieces[i].at);
            end = x.to[last - 1] + x.pieces[last - 1].len;
            i = last;
        }
        return end;
    }

    fn moved(x: Area, at: u32) u32 {
        const i = x.find(at).?;
        std.debug.assert(x.there[i]);
        return x.to[i] + (at - x.pieces[i].at);
    }

    fn copy(r: *Reach, a: A, x: *Area, from: []const u8) !std.ArrayListUnmanaged(u8) {
        const out = try a.alloc(u8, try r.layout(x));
        @memset(out, 0);
        for (x.pieces, x.there, x.to) |p, there, to| if (there) @memcpy(out[to..][0..p.len], from[p.at..][0..p.len]);
        return .fromOwnedSlice(out);
    }

    fn numbers(a: A, there: []const bool) ![]u32 {
        const out = try a.alloc(u32, there.len);
        var n: u32 = 0;
        for (there, out) |yes, *to| {
            to.* = if (yes) n else ssa.NONE;
            n += @intFromBool(yes);
        }
        return out;
    }

    fn close(r: *Reach, a: A) !void {
        const m = r.m;
        const old = m.*;
        m.rodata = try r.copy(a, &r.constants, old.rodata.items);
        m.globals = try r.copy(a, &r.globals, old.globals.items);
        const syms = try numbers(r.a, r.imports);
        m.extern_syms = .empty;
        m.extern_sym_map = .empty;
        for (old.extern_syms.items, r.imports) |name, there| if (there) try m.extern_syms.append(a, name);
        const locals = try numbers(r.a, r.threads);
        var images: std.ArrayList(ssa.ThreadImage) = .empty;
        for (old.threads.offsets, old.threads.shapes, r.threads) |offset, shape, there| if (there) {
            const bytes = try r.a.alloc(u8, shape.len);
            // What the globals do not hold starts as zeros.
            const from = old.globals.items[@min(old.globals.items.len, old.threads.at + offset)..];
            const n = @min(from.len, bytes.len);
            @memcpy(bytes[0..n], from[0..n]);
            @memset(bytes[n..], 0);
            try images.append(r.a, .{ .bytes = bytes, .alignment = shape.alignment, .linked = r.pointersIn(old.threads.at + offset, old.threads.at + offset + shape.len).len != 0 });
        };
        m.threads = .{};
        try m.placeThreads(a, images.items);

        m.vtable_entries = .empty;
        for (old.vtable_entries.items) |s| if (r.slotStays(s)) try m.vtable_entries.append(a, .{ .rodata_offset = moved(r.constants, s.rodata_offset), .callee = s.callee });
        // Only the optimizer asks what is fixed, and it is done.
        m.fixed = .empty;
        m.data_pointers = .empty;
        for (old.data_pointers.items) |p| if (r.pointerStays(p)) {
            var to = p;
            to.at = if (threaded(old.threads, p.at)) at: {
                const number = local(old.threads, p.at).?;
                break :at m.threads.at + m.threads.offsets[locals[number]] + (p.at - old.threads.at - old.threads.offsets[number]);
            } else moved(r.globals, p.at);
            switch (to.target) {
                .function => {},
                .external => |*x| x.sym = syms[x.sym],
                inline .rodata, .global => |*at, tag| {
                    const x = if (tag == .global) r.globals else r.constants;
                    const object = if (p.object == ssa.NONE) at.* else p.object;
                    to.object = moved(x, object);
                    at.* = at.* -% object +% to.object;
                },
            }
            if (p.tables.len != 0) to.tables.offset = moved(r.constants, p.tables.offset);
            try m.data_pointers.append(a, to);
        };
        m.definitions = .empty;
        for (old.definitions.items) |d| if (r.imports[d.sym]) {
            var to = d;
            to.sym = syms[d.sym];
            if (d.at == .global) to.at.global = moved(r.globals, d.at.global);
            try m.definitions.append(a, to);
        };
        m.pieces = .empty;
        for ([_]Area{ r.constants, r.globals }) |x| for (x.pieces, x.there, x.to) |p, there, to| if (there) {
            var own = p;
            own.at = to;
            try m.pieces.append(a, own);
        };

        for (m.functions.items) |*f| {
            const names = for (f.insts.items(.op)) |op| switch (op) {
                .str_ptr, .global_addr, .extern_addr, .thread_addr => break true,
                else => {},
            } else false;
            if (!names) continue;
            f.insts = try f.insts.clone(a);
            for (f.insts.items(.op), f.insts.items(.lhs)) |op, *lhs| switch (op) {
                .str_ptr => lhs.* = moved(r.constants, lhs.*),
                .global_addr => lhs.* = moved(r.globals, lhs.*),
                .extern_addr => lhs.* = syms[lhs.*],
                .thread_addr => lhs.* = locals[lhs.*],
                else => {},
            };
        }
    }
};

const testing = std.testing;

/// What a test's function does before it returns its number.
const Step = union(enum) {
    call: u32,
    address: u32,
    constant: u32,
    global: u32,
    import: u32,
    thread: u32,
};

fn testFunction(a: A, m: *Module, number: u64, steps: []const Step) !void {
    var b = try ssa.SsaBuilder.init(a, "node", &.{}, .u64);
    b.switchToBlock(try b.createBlock());
    for (steps) |s| switch (s) {
        .call => |id| _ = try b.call(id, .u64, &.{}),
        .address => |id| _ = try b.fnPtr(id),
        .constant => |at| _ = try b.strPtr(at, 1),
        .global => |at| _ = try b.globalAddr(at),
        .import => |sym| _ = try b.externAddr(sym),
        .thread => |n| _ = try b.threadAddr(n),
    };
    try b.ret(try b.constU64(number));
    _ = try m.addFunction(a, try b.finish());
}

fn testPiece(a: A, m: *Module, global: bool, bytes: []const u8, alignment: u32) !u32 {
    const at = if (global) try m.addGlobal(a, bytes, alignment) else try m.addAlignedRodata(a, bytes, alignment);
    try m.pieces.append(a, .{ .at = at, .len = @intCast(bytes.len), .alignment = alignment, .global = global });
    return at;
}

fn testTable(a: A, m: *Module, callees: []const u32) !u32 {
    const at = try m.addVtable(a, &@as([8]u8, @splat(0)), callees);
    try m.pieces.append(a, .{ .at = at, .len = @intCast(m.rodata.items.len - at), .alignment = 8, .global = false });
    return at;
}

/// The operand of the first `op` in function `id`.
fn testPlace(m: *const Module, id: usize, op: ssa.Op) u32 {
    const f = &m.functions.items[id];
    return f.insts.items(.lhs)[std.mem.findScalar(ssa.Op, f.insts.items(.op), op).?];
}

test "reach: functions stay that calls, addresses, tables, data, imports and threads name" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const idle = try testTable(a, &m, &.{9});
    const read = try testTable(a, &m, &.{ 4, 5 });
    const linked = try testTable(a, &m, &.{6});
    const lost = try testPiece(a, &m, true, &@as([8]u8, @splat(0)), 8);
    const held = try testPiece(a, &m, true, &@as([16]u8, @splat(0)), 8);
    const sym = try m.internExternSym(a, "own");
    try m.definitions.append(a, .{ .sym = sym, .at = .{ .code = .{ .function = 7, .offset = 0 } } });
    try m.placeThreads(a, &.{ .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true }, .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true } });
    try m.addDataPointer(a, .{ .at = lost, .target = .{ .rodata = idle }, .tables = .{ .offset = idle, .len = 12 } });
    try m.addDataPointer(a, .{ .at = held, .target = .{ .rodata = linked }, .tables = .{ .offset = linked, .len = 12 } });
    for ([_]u32{ 10, 8 }, m.threads.offsets) |id, offset| try m.addDataPointer(a, .{ .at = m.threads.at + offset, .target = .{ .function = id } });
    try testFunction(a, &m, 0, &.{ .{ .call = 1 }, .{ .address = 3 } });
    try testFunction(a, &m, 1, &.{ .{ .constant = read + 8 }, .{ .global = held } });
    try testFunction(a, &m, 2, &.{.{ .call = 2 }});
    try testFunction(a, &m, 3, &.{ .{ .import = sym }, .{ .thread = 1 } });
    for (4..11) |i| try testFunction(a, &m, i, &.{});

    try run(a, &m, .functions);
    for (m.functions.items) |*f| try testing.expect(!f.absent());
    m.entries = &.{0};
    try run(a, &m, .functions);
    for (m.functions.items, 0..) |*f, i| try testing.expectEqual(i == 2 or i > 8, f.absent());
    try testing.expectEqual(3, m.vtable_entries.items.len);
    try testing.expectEqual(2, m.data_pointers.items.len);
    try testing.expectEqual(lost, m.pieces.items[3].at);
}

test "reach: an entry of a vtable stays only if someone asks for its method" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const table = try testTable(a, &m, &.{ 2, 3, 4, 5 });
    // The table of a type that is never made.
    _ = try testTable(a, &m, &.{ 6, 7 });
    const flush = ssa.VtableEntry.mark("flush");
    const write = ssa.VtableEntry.mark("write");
    const close = ssa.VtableEntry.mark("close");
    for (m.vtable_entries.items, [_]u32{ flush, write, close, ssa.NONE, flush, close }) |*e, mark| e.asked = mark;
    // 0 names the table and calls 1, which asks for `flush` through any pointer. Only what `flush` is asks for `write`.
    // 8 would ask for `close`, but nothing calls it.
    try testFunction(a, &m, 0, &.{ .{ .constant = table }, .{ .call = 1 } });
    for (1..9) |i| {
        var b = try ssa.SsaBuilder.init(a, "node", &.{.ptr}, .u64);
        b.switchToBlock(try b.createBlock());
        const mark = switch (i) {
            1 => flush,
            2 => write,
            8 => close,
            else => null,
        };
        try b.ret(if (mark) |x| try b.loadEntry(try b.param(0), x) else try b.constU64(i));
        _ = try m.addFunction(a, try b.finish());
    }
    m.entries = &.{0};
    try run(a, &m, .functions);
    for (m.functions.items, 0..) |*f, i| try testing.expectEqual(i == 4 or i > 5, f.absent());
    try testing.expectEqual(3, m.vtable_entries.items.len);
    for (m.vtable_entries.items, [_]u32{ 2, 3, 5 }) |e, id| {
        try testing.expectEqual(id, e.callee);
        try testing.expectEqual(ssa.NONE, e.asked);
    }
    // The call is inlined and its load is folded: the entries that are left stay.
    try testFunction(a, &m, 0, &.{.{ .constant = table }});
    m.functions.items[0] = m.functions.pop().?;
    try run(a, &m, .all);
    for ([_]u32{ 2, 3, 5 }) |id| try testing.expect(!m.functions.items[id].absent());
    try testing.expectEqual(3, m.vtable_entries.items.len);
}

test "reach: what only a lost run comes to is cold, and stays" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    // 0 calls 1 on its way, 2 and 3 before it traps, and 4 in the pad of a call to 5. 2 calls 1 and 6.
    var b = try ssa.SsaBuilder.init(a, "start", &.{.u64}, .u64);
    b.switchToBlock(try b.createBlock());
    const fails = try b.createBlock();
    const goes = try b.createBlock();
    const pad = try b.createBlock();
    const done = try b.createBlock();
    try b.branch(try b.param(0), fails, goes);
    b.switchToBlock(fails);
    _ = try b.call(2, .u64, &.{});
    _ = try b.callIndirect(try b.fnPtr(3), .u64, &.{});
    try b.trap();
    b.switchToBlock(goes);
    _ = try b.call(1, .u64, &.{});
    _ = try b.call(5, .u64, &.{});
    try b.unwind(done, pad);
    b.switchToBlock(pad);
    _ = try b.call(4, .u64, &.{});
    try b.trap();
    b.switchToBlock(done);
    try b.ret(try b.constU64(1));
    _ = try m.addFunction(a, try b.finish());
    try testFunction(a, &m, 1, &.{});
    try testFunction(a, &m, 2, &.{ .{ .call = 1 }, .{ .call = 6 } });
    for (3..8) |i| try testFunction(a, &m, i, &.{});
    m.functions.items[6].profile_count = 9;
    m.personality = 7;

    try markDoomed(&m);
    for (m.functions.items) |*f| try testing.expect(!f.attrs.cold);
    m.entries = &.{0};
    try markDoomed(&m);
    for (m.functions.items, 0..) |*f, i| try testing.expectEqual(i == 2 or i == 3 or i == 4 or i == 7, f.attrs.cold);
    try run(a, &m, .functions);
    for (m.functions.items) |*f| try testing.expect(!f.absent());
}

test "reach: data that stays closes up, keeps its alignment and is named by its new place" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    _ = try testPiece(a, &m, false, "gone", 1);
    const x = try testPiece(a, &m, false, "abc", 1);
    // An address behind the end of one constant is the start of the next.
    const y = try testPiece(a, &m, false, "defg", 1);
    _ = try testPiece(a, &m, false, &@as([40]u8, @splat(1)), 16);
    const wide = try testPiece(a, &m, false, "0123456789abcdef", 16);
    const table = try testTable(a, &m, &.{1});
    _ = try testPiece(a, &m, true, &@as([4096]u8, @splat(2)), 4096);
    const first = try testPiece(a, &m, true, &@as([8]u8, @splat(3)), 8);
    const slot = try testPiece(a, &m, true, &@as([8]u8, @splat(0)), 64);
    for ([_][]const u8{ "unused", "used" }) |name| _ = try m.internExternSym(a, name);
    try m.placeThreads(a, &.{ .{ .bytes = &@as([8]u8, @splat(4)), .alignment = 8 }, .{ .bytes = &@as([4]u8, @splat(0)), .alignment = 4 }, .{ .bytes = &@as([8]u8, @splat(5)), .alignment = 8 } });
    // Behind the end of what it points at.
    try m.addDataPointer(a, .{ .at = slot, .target = .{ .global = first + 8 }, .object = first });
    try testFunction(a, &m, 0, &.{ .{ .constant = x }, .{ .constant = wide }, .{ .global = slot }, .{ .import = 1 }, .{ .thread = 2 }, .{ .address = 2 } });
    try testFunction(a, &m, 1, &.{});
    try testFunction(a, &m, 2, &.{ .{ .constant = y }, .{ .constant = table } });
    m.entries = &.{0};
    const input = m;
    m.functions = try m.functions.clone(a);
    try run(a, &m, .all);
    try ssa.validateModule(a, &m);
    // The kept product still reads the columns that this view borrowed.
    try testing.expectEqual(x, testPlace(&input, 0, .str_ptr));
    try testing.expectEqual(slot, testPlace(&input, 0, .global_addr));

    const near = testPlace(&m, 0, .str_ptr);
    try testing.expectEqualStrings("abcdefg", m.rodata.items[near..][0..7]);
    try testing.expectEqual(near + 3, testPlace(&m, 2, .str_ptr));
    try testing.expect(std.mem.find(u8, m.rodata.items, "gone") == null);
    const at = m.vtable_entries.items[0].rodata_offset - 8;
    try testing.expectEqual(0, at % 8);
    try testing.expectEqual(16 + 16 + 12, m.rodata.items.len);
    try testing.expectEqual(1, m.data_pointers.items.len);
    const p = m.data_pointers.items[0];
    try testing.expectEqual(testPlace(&m, 0, .global_addr), p.at);
    try testing.expectEqual(0, p.at % 64);
    try testing.expectEqualSlices(u8, &@as([8]u8, @splat(3)), m.globals.items[p.object..][0..8]);
    try testing.expectEqual(p.object + 8, p.target.global);
    try testing.expectEqual(1, m.extern_syms.items.len);
    try testing.expectEqualStrings("used", m.extern_syms.items[testPlace(&m, 0, .extern_addr)]);
    try testing.expectEqual(1, m.threads.offsets.len);
    try testing.expectEqual(0, testPlace(&m, 0, .thread_addr));
    try testing.expectEqualSlices(u8, &@as([8]u8, @splat(5)), m.globals.items[m.threads.at..]);
}

test "reach: a thread-local that only C names stays with its number and its first addresses" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const zeros: [8]u8 = @splat(0);
    try m.placeThreads(a, &.{ .{ .bytes = &zeros, .alignment = 8, .linked = true }, .{ .bytes = &zeros, .alignment = 8, .linked = true } });
    for ([_]u32{ 3, 2 }, m.threads.offsets) |id, offset| try m.addDataPointer(a, .{ .at = m.threads.at + offset, .target = .{ .function = id } });
    try testFunction(a, &m, 0, &.{.{ .call = 1 }});
    var refs = [_]ssa.Machine.Ref{.{ .at = 0, .kind = .{ .thread = .{ .number = 1, .offset = 0 } } }};
    const code: ssa.Machine = .{ .code = &@as([4]u8, @splat(0)), .refs = &refs, .frame = 0 };
    _ = try m.addFunction(a, .{ .name = "assembly", .machine = &code });
    for (2..4) |i| try testFunction(a, &m, @intCast(i), &.{});
    m.entries = &.{0};
    try run(a, &m, .all);
    try testing.expectEqual(2, m.threads.offsets.len);
    try testing.expectEqual(1, refs[0].kind.thread.number);
    try testing.expectEqual(1, m.data_pointers.items.len);
    try testing.expectEqual(2, m.data_pointers.items[0].target.function);
    try testing.expect(!m.functions.items[2].absent() and m.functions.items[3].absent());
}

test "reach: used data, C and named sections keep every place" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    _ = try testPiece(a, &m, false, "gone", 4);
    const used = try testPiece(a, &m, true, "used", 4);
    m.pieces.items[1].kept = true;
    const text = try testPiece(a, &m, false, "text", 4);
    try testFunction(a, &m, 0, &.{ .{ .constant = text }, .{ .call = 1 } });
    var refs = [_]ssa.Machine.Ref{.{ .at = 0, .kind = .{ .global = used } }};
    const code: ssa.Machine = .{ .code = &@as([4]u8, @splat(0)), .refs = &refs, .frame = 0 };
    _ = try m.addFunction(a, .{ .name = "assembly", .machine = &code });
    m.entries = &.{0};
    var plain = m;
    plain.functions = try m.functions.clone(a);
    plain.functions.items[1].machine = null;
    try run(a, &m, .all);
    try testing.expectEqual(text, testPlace(&m, 0, .str_ptr));
    try testing.expectEqual(used, refs[0].kind.global);
    try run(a, &plain, .all);
    try testing.expectEqual(0, testPlace(&plain, 0, .str_ptr));
    try testing.expectEqualStrings("used", plain.globals.items[plain.pieces.items[1].at..][0..4]);
}
