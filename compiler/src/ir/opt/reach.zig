//! Takes out of a program what `Module.entries` cannot reach: functions, constants, statics, thread-locals and
//! imports. The front end asks for an instance once anything names it, and the optimizer then inlines most of them
//! away, so this runs after inlining too. It knows no name and no library: something stays only if an entry, or
//! something that stays, holds its address.
//!
//! A function that goes keeps its number and loses its body, so that every table by function stays right.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const pool = @import("../../fast/work_pool.zig");
const A = std.mem.Allocator;
const Module = ssa.Module;
const Piece = Module.Piece;
const heap = std.heap;
const math = std.math;
const sort = std.sort;
const ArrayList = std.ArrayList;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const assert = std.debug.assert;
const mem = std.mem;

const parallel_frontier_min: usize = 256;
const parallel_chunk_fns: usize = 128;
const close_chunk_fns: usize = 256;

comptime {
    assert(parallel_frontier_min >= parallel_chunk_fns);
    assert(parallel_chunk_fns > 0);
    assert(close_chunk_fns > 0);
}

pub const What = enum {
    /// Bodies, and the addresses in data that nobody can read any more.
    functions,
    /// Also closes the gaps in the data, and leaves out imports that nothing names.
    all,
};

/// `m` owns the list of its functions. All else may belong to someone else, and is replaced instead of changed.
/// `a` is an arena.
pub fn run(a: A, m: *Module, what: What) !void {
    if (!@import("../passes.zig").runs(.reach)) return;
    const lease = if (m.functions.items.len >= parallel_frontier_min)
        pool.acquireSharedPool() catch null
    else
        null;
    defer if (lease) |owned| owned.release();
    try runWithTeam(a, m, what, if (lease) |owned| owned.pool else null);
}

fn runWithTeam(a: A, m: *Module, what: What, team: ?*pool.WorkPool) !void {
    if (!@import("../passes.zig").runs(.reach)) return;
    const entries = m.entries orelse return;
    assert(entries.len != 0);
    var temp = heap.ArenaAllocator.init(heap.smp_allocator);
    defer temp.deinit();
    var r: Reach = try .init(temp.allocator(), m);
    try r.walk(entries, team);
    for (m.functions.items, r.functions) |*f, there| {
        if (!there and !f.absent()) {
            f.* = .{ .name = f.name };
        }
    }
    if (what == .functions or r.fixed) return r.unlink(a);
    try r.close(a, team);
}

/// Constants or globals.
const Area = struct {
    global: bool,
    /// By place. None overlap.
    pieces: []const Piece,
    /// Dense parallel start/end columns for cache-friendly binary search.
    starts: []const u32,
    ends: []const u32,
    there: []bool,
    /// Where each piece comes to lie.
    to: []u32 = &.{},

    fn init(a: A, m: *const Module, global: bool) !Area {
        var list: ArrayList(Piece) = .empty;
        for (m.pieces.items) |p| if (p.global == global) try list.append(a, p);
        var is_sorted = true;
        if (list.items.len > 1) {
            for (1..list.items.len) |i| {
                const prev = list.items[i - 1];
                const cur = list.items[i];
                if (cur.at < prev.at or (cur.at == prev.at and cur.len < prev.len)) {
                    is_sorted = false;
                    break;
                }
            }
        }
        if (!is_sorted) {
            mem.sortUnstable(Piece, list.items, {}, struct {
                fn less(_: void, x: Piece, y: Piece) bool {
                    return if (x.at != y.at) x.at < y.at else x.len < y.len;
                }
            }.less);
        }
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
        const starts = try a.alloc(u32, n);
        const ends = try a.alloc(u32, n);
        for (list.items[0..n], starts, ends) |p, *st, *en| {
            st.* = p.at;
            en.* = p.at + p.len;
        }
        const there = try a.alloc(bool, n);
        @memset(there, false);
        return .{ .global = global, .pieces = list.items[0..n], .starts = starts, .ends = ends, .there = there };
    }

    fn holds(x: Area, at: u32) ?u32 {
        const i = x.find(at) orelse return null;
        return if (at < x.ends[i]) i else null;
    }

    /// The piece that holds `at`, or else the one that ends there.
    fn find(x: Area, at: u32) ?u32 {
        const i = sort.upperBound(u32, x.starts, at, struct {
            fn order(place: u32, start: u32) math.Order {
                return math.order(place, start);
            }
        }.order);
        if (i == 0) return null;
        return if (at <= x.ends[i - 1]) @intCast(i - 1) else null;
    }
};

const Reach = struct {
    const DataItem = union(enum) { constant: u32, global: u32 };

    a: A,
    m: *Module,
    functions: []bool,
    imports: []bool,
    threads: []bool,
    constants: Area,
    globals: Area,
    fn_work: ArrayList(u32) = .empty,
    data_work: ArrayList(DataItem) = .empty,
    /// Something here holds a place that cannot change: compiled C, assembly, or an address in no piece.
    fixed: bool,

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
        try r.fn_work.append(r.a, id);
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
        try r.data_work.append(r.a, if (global) .{ .global = i } else .{ .constant = i });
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
        for (r.m.definitions.items) |d| {
            if (d.sym == sym) switch (d.at) {
                .code => |c| try r.function(c.function),
                .global => |at| try r.around(true, at),
            };
        }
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
            fn order(at: usize, p: ssa.DataPointer) math.Order {
                return math.order(at, p.at);
            }
        }.order;
        const first = sort.lowerBound(ssa.DataPointer, list, start, order);
        return list[first..][0..sort.lowerBound(ssa.DataPointer, list[first..], end, order)];
    }

    /// Whether the thread-locals' first bytes are here.
    fn threaded(t: ssa.Threads, at: u32) bool {
        return t.offsets.len != 0 and at >= t.at;
    }

    fn drainData(r: *Reach, slots: []const ssa.VtableEntry) !void {
        // Ends, as each piece enters `data_work` at most once.
        while (r.data_work.pop()) |next| switch (next) {
            .global => |i| {
                const p = r.globals.pieces[i];
                for (r.pointersIn(p.at, p.at + p.len)) |x| try r.pointer(x);
            },
            .constant => |i| {
                const p = r.constants.pieces[i];
                const first = sort.lowerBound(ssa.VtableEntry, slots, p.at, struct {
                    fn order(at: u32, s: ssa.VtableEntry) math.Order {
                        return math.order(at, s.rodata_offset);
                    }
                }.order);
                for (slots[first..]) |s| {
                    if (s.rodata_offset >= p.at + p.len) break;
                    try r.function(s.callee);
                }
            },
        };
    }

    fn walk(r: *Reach, entries: []const ssa.FnId, team: ?*pool.WorkPool) !void {
        const m = r.m;
        for (entries) |id| try r.function(id);
        if (m.personality) |id| try r.function(id);
        for (r.constants.pieces, 0..) |p, i| if (p.kept) try r.data(false, r.constants.pieces[i].at);
        for (r.globals.pieces, 0..) |p, i| if (p.kept) try r.data(true, r.globals.pieces[i].at);
        for (m.data_pointers.items) |p| {
            if (r.globals.holds(p.at) == null and !threaded(m.threads, p.at)) {
                r.fixed = true;
                try r.pointer(p);
            }
        }
        // By place, as they are made.
        const slots = m.vtable_entries.items;
        assert(sort.isSorted(ssa.VtableEntry, slots, {}, struct {
            fn less(_: void, x: ssa.VtableEntry, y: ssa.VtableEntry) bool {
                return x.rodata_offset < y.rodata_offset;
            }
        }.less));
        for (slots) |s| {
            if (r.constants.holds(s.rodata_offset) == null) {
                r.fixed = true;
                try r.function(s.callee);
            }
        }

        const WalkError = error{
            OutOfMemory,
            InvalidFunctionReference,
            InvalidSymbol,
            InvalidThreadLocal,
        };
        const LaneBuf = struct {
            fns: ArrayListUnmanaged(u32) = .empty,
            consts: ArrayListUnmanaged(u32) = .empty,
            globals: ArrayListUnmanaged(u32) = .empty,
            imports: ArrayListUnmanaged(u32) = .empty,
            threads: ArrayListUnmanaged(u32) = .empty,
            machines: ArrayListUnmanaged(u32) = .empty,
            fixed: bool = false,
            err: ?WalkError = null,
            err_pos: usize = math.maxInt(usize),

            fn deinit(self: *@This()) void {
                self.fns.deinit(heap.smp_allocator);
                self.consts.deinit(heap.smp_allocator);
                self.globals.deinit(heap.smp_allocator);
                self.imports.deinit(heap.smp_allocator);
                self.threads.deinit(heap.smp_allocator);
                self.machines.deinit(heap.smp_allocator);
            }

            fn clear(self: *@This()) void {
                self.fns.clearRetainingCapacity();
                self.consts.clearRetainingCapacity();
                self.globals.clearRetainingCapacity();
                self.imports.clearRetainingCapacity();
                self.threads.clearRetainingCapacity();
                self.machines.clearRetainingCapacity();
                self.fixed = false;
                self.err = null;
                self.err_pos = math.maxInt(usize);
            }

            fn recordError(self: *@This(), pos: usize, err: WalkError) void {
                if (pos < self.err_pos) {
                    self.err_pos = pos;
                    self.err = err;
                }
            }
        };

        const lanes = if (team) |workers| workers.threadCount() else 0;
        var lane_bufs: [64]LaneBuf = @splat(.{});
        defer for (lane_bufs[0..lanes]) |*lb| lb.deinit();

        var cur_fns: ArrayList(u32) = .empty;
        // Ends, as each function and each piece is marked visited at most once.
        while (r.fn_work.items.len != 0 or r.data_work.items.len != 0) {
            try r.drainData(slots);
            if (r.fn_work.items.len == 0) break;
            mem.swap(ArrayList(u32), &cur_fns, &r.fn_work);
            r.fn_work.clearRetainingCapacity();

            if (team != null and cur_fns.items.len >= parallel_frontier_min) {
                const workers = team.?;
                const frontier = cur_fns.items;
                const n_chunks = frontier.len / parallel_chunk_fns +
                    @intFromBool(frontier.len % parallel_chunk_fns != 0);
                const Scan = struct {
                    reach: *const Reach,
                    frontier: []const u32,
                    bufs: *[64]LaneBuf,

                    fn run(ctx: *const @This(), chunk: usize, wc: *pool.WorkerCtx) void {
                        const lb = &ctx.bufs[wc.worker_id];
                        const lo = chunk * parallel_chunk_fns;
                        if (lo >= lb.err_pos) return;
                        const reach = ctx.reach;
                        const funcs = reach.m.functions.items;
                        const fn_len = reach.functions.len;
                        const imp_len = reach.imports.len;
                        const thr_len = reach.threads.len;
                        const hi = @min(lo + parallel_chunk_fns, ctx.frontier.len);
                        var seen_fn: [256]u32 = @splat(ssa.NONE);
                        var seen_const: [256]u32 = @splat(ssa.NONE);
                        var seen_glob: [64]u32 = @splat(ssa.NONE);
                        for (ctx.frontier[lo..hi], lo..) |id, pos| {
                            const f = &funcs[id];
                            if (f.machine != null) {
                                lb.machines.append(heap.smp_allocator, id) catch {
                                    lb.recordError(pos, error.OutOfMemory);
                                    return;
                                };
                                continue;
                            }
                            const lhs = f.insts.items(.lhs);
                            const aux = f.insts.items(.aux);
                            for (f.insts.items(.op), 0..) |op, i| switch (op) {
                                .call, .fn_ptr => {
                                    const target = aux[i];
                                    if (target >= fn_len) {
                                        lb.recordError(pos, error.InvalidFunctionReference);
                                        return;
                                    }
                                    if (!reach.functions[target]) {
                                        const slot = &seen_fn[target & 255];
                                        if (slot.* != target) {
                                            slot.* = target;
                                            lb.fns.append(heap.smp_allocator, target) catch {
                                                lb.recordError(pos, error.OutOfMemory);
                                                return;
                                            };
                                        }
                                    }
                                },
                                .str_ptr => {
                                    if (reach.constants.find(lhs[i])) |ci| {
                                        if (!reach.constants.there[ci]) {
                                            const slot = &seen_const[ci & 255];
                                            if (slot.* != ci) {
                                                slot.* = ci;
                                                lb.consts.append(heap.smp_allocator, ci) catch {
                                                    lb.recordError(pos, error.OutOfMemory);
                                                    return;
                                                };
                                            }
                                        }
                                    } else {
                                        lb.fixed = true;
                                    }
                                },
                                .global_addr => {
                                    if (reach.globals.find(lhs[i])) |gi| {
                                        if (!reach.globals.there[gi]) {
                                            const slot = &seen_glob[gi & 63];
                                            if (slot.* != gi) {
                                                slot.* = gi;
                                                lb.globals.append(heap.smp_allocator, gi) catch {
                                                    lb.recordError(pos, error.OutOfMemory);
                                                    return;
                                                };
                                            }
                                        }
                                    } else {
                                        lb.fixed = true;
                                    }
                                },
                                .extern_addr => {
                                    const sym = lhs[i];
                                    if (sym >= imp_len) {
                                        lb.recordError(pos, error.InvalidSymbol);
                                        return;
                                    }
                                    if (!reach.imports[sym]) {
                                        lb.imports.append(heap.smp_allocator, sym) catch {
                                            lb.recordError(pos, error.OutOfMemory);
                                            return;
                                        };
                                    }
                                },
                                .thread_addr => {
                                    const num = lhs[i];
                                    if (num >= thr_len) {
                                        lb.recordError(pos, error.InvalidThreadLocal);
                                        return;
                                    }
                                    if (!reach.threads[num]) {
                                        lb.threads.append(heap.smp_allocator, num) catch {
                                            lb.recordError(pos, error.OutOfMemory);
                                            return;
                                        };
                                    }
                                },
                                else => {},
                            };
                        }
                    }
                };
                const sctx: Scan = .{ .reach = r, .frontier = frontier, .bufs = &lane_bufs };
                workers.parallelForSteal(n_chunks, &sctx, Scan.run);
                var best_err: ?WalkError = null;
                var best_pos: usize = math.maxInt(usize);
                for (lane_bufs[0..lanes]) |*lb| {
                    if (lb.err) |err| {
                        if (lb.err_pos < best_pos) {
                            best_pos = lb.err_pos;
                            best_err = err;
                        }
                    }
                }
                if (best_err) |err| return err;
                for (lane_bufs[0..lanes]) |*lb| {
                    if (lb.fixed) r.fixed = true;
                    for (lb.machines.items) |mid| try r.body(&m.functions.items[mid]);
                    for (lb.fns.items) |fid| try r.function(fid);
                    for (lb.consts.items) |ci| {
                        if (!r.constants.there[ci]) {
                            r.constants.there[ci] = true;
                            try r.data_work.append(r.a, .{ .constant = ci });
                        }
                    }
                    for (lb.globals.items) |gi| {
                        if (!r.globals.there[gi]) {
                            r.globals.there[gi] = true;
                            try r.data_work.append(r.a, .{ .global = gi });
                        }
                    }
                    for (lb.imports.items) |sym| try r.import(sym);
                    for (lb.threads.items) |num| try r.thread(num);
                    lb.clear();
                }
            } else {
                for (cur_fns.items) |id| try r.body(&m.functions.items[id]);
            }
        }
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
        const lhs = f.insts.items(.lhs);
        const aux = f.insts.items(.aux);
        for (f.insts.items(.op), 0..) |op, i| switch (op) {
            .call, .fn_ptr => try r.function(aux[i]),
            .str_ptr, .global_addr => try r.data(op == .global_addr, lhs[i]),
            .extern_addr => try r.import(lhs[i]),
            .thread_addr => try r.thread(lhs[i]),
            else => {},
        };
    }

    fn slotStays(r: *const Reach, s: ssa.VtableEntry) bool {
        return if (r.constants.holds(s.rodata_offset)) |i| r.constants.there[i] else true;
    }

    /// `old` is where the thread-locals lay when `p` was made.
    fn pointerStays(r: *const Reach, old: ssa.Threads, p: ssa.DataPointer) bool {
        if (r.globals.holds(p.at)) |i| return r.globals.there[i];
        if (!threaded(old, p.at)) return true;
        return r.threads[local(old, p.at).?];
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
        var slots: ArrayListUnmanaged(ssa.VtableEntry) = try .initCapacity(a, m.vtable_entries.items.len);
        for (m.vtable_entries.items) |s| if (r.slotStays(s)) slots.appendAssumeCapacity(s);
        m.vtable_entries = slots;
        var pointers: ArrayListUnmanaged(ssa.DataPointer) = try .initCapacity(a, m.data_pointers.items.len);
        for (m.data_pointers.items) |p| if (r.pointerStays(m.threads, p)) pointers.appendAssumeCapacity(p);
        m.data_pointers = pointers;
    }

    /// What stays moves together. Neighbours that both stay keep their distance, because the end of one can be the
    /// start of the next and an address there does not say which of them it means.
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
            while (last < x.pieces.len and x.there[last]) : (last += 1) {
                alignment = @max(alignment, x.pieces[last].alignment);
            }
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
        assert(x.there[i]);
        return x.to[i] + (at - x.pieces[i].at);
    }

    fn copy(r: *Reach, a: A, x: *Area, from: []const u8) !ArrayListUnmanaged(u8) {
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

    fn rewriteFunction(
        out_a: A,
        constants: Area,
        globals: Area,
        syms: []const u32,
        locals: []const u32,
        constants_moved: bool,
        globals_moved: bool,
        syms_moved: bool,
        locals_moved: bool,
        f: *ssa.Function,
    ) A.Error!void {
        if (f.insts.len == 0) return;
        const ops = f.insts.items(.op);
        const old_lhs = f.insts.items(.lhs);
        var first_diff: ?usize = null;
        for (ops, old_lhs, 0..) |op, val, i| {
            const changed = switch (op) {
                .str_ptr => constants_moved and moved(constants, val) != val,
                .global_addr => globals_moved and moved(globals, val) != val,
                .extern_addr => syms_moved and syms[val] != val,
                .thread_addr => locals_moved and locals[val] != val,
                else => false,
            };
            if (changed) {
                first_diff = i;
                break;
            }
        }
        const start = first_diff orelse return;
        f.insts = try f.insts.clone(out_a);
        const new_ops = f.insts.items(.op);
        const new_lhs = f.insts.items(.lhs);
        for (new_ops[start..], new_lhs[start..]) |op, *lhs| switch (op) {
            .str_ptr => if (constants_moved) {
                lhs.* = moved(constants, lhs.*);
            },
            .global_addr => if (globals_moved) {
                lhs.* = moved(globals, lhs.*);
            },
            .extern_addr => if (syms_moved) {
                lhs.* = syms[lhs.*];
            },
            .thread_addr => if (locals_moved) {
                lhs.* = locals[lhs.*];
            },
            else => {},
        };
    }

    fn close(r: *Reach, a: A, team: ?*pool.WorkPool) !void {
        const m = r.m;
        const old = m.*;
        m.rodata = try r.copy(a, &r.constants, old.rodata.items);
        m.globals = try r.copy(a, &r.globals, old.globals.items);
        const syms = try numbers(r.a, r.imports);
        m.extern_syms = .empty;
        m.extern_sym_map = .empty;
        for (old.extern_syms.items, r.imports) |name, there| if (there) try m.extern_syms.append(a, name);
        const locals = try numbers(r.a, r.threads);
        var images: ArrayList(ssa.ThreadImage) = .empty;
        for (old.threads.offsets, old.threads.shapes, r.threads) |offset, shape, there| {
            if (there) {
                const bytes = try r.a.alloc(u8, shape.len);
                // What the globals do not hold starts as zeros.
                const from = old.globals.items[@min(old.globals.items.len, old.threads.at + offset)..];
                const n = @min(from.len, bytes.len);
                @memcpy(bytes[0..n], from[0..n]);
                @memset(bytes[n..], 0);
                try images.append(r.a, .{
                    .bytes = bytes,
                    .alignment = shape.alignment,
                    .linked = r.pointersIn(old.threads.at + offset, old.threads.at + offset + shape.len).len != 0,
                });
            }
        }
        m.threads = .{};
        try m.placeThreads(a, images.items);

        m.vtable_entries = .empty;
        for (old.vtable_entries.items) |s| {
            if (r.slotStays(s)) {
                try m.vtable_entries.append(a, .{
                    .rodata_offset = moved(r.constants, s.rodata_offset),
                    .callee = s.callee,
                });
            }
        }
        // Only the optimizer asks what is fixed, and it is done.
        m.fixed = .empty;
        m.devirt = .{};
        m.data_pointers = .empty;
        for (old.data_pointers.items) |p| {
            if (r.pointerStays(old.threads, p)) {
                var to = p;
                to.at = if (threaded(old.threads, p.at)) at: {
                    const number = local(old.threads, p.at).?;
                    break :at m.threads.at +
                        m.threads.offsets[locals[number]] +
                        (p.at - old.threads.at - old.threads.offsets[number]);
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
            }
        }
        m.definitions = .empty;
        for (old.definitions.items) |d| {
            if (r.imports[d.sym]) {
                var to = d;
                to.sym = syms[d.sym];
                if (d.at == .global) to.at.global = moved(r.globals, d.at.global);
                try m.definitions.append(a, to);
            }
        }
        m.pieces = .empty;
        for ([_]Area{ r.constants, r.globals }) |x| {
            for (x.pieces, x.there, x.to) |p, there, to| {
                if (there) {
                    var own = p;
                    own.at = to;
                    try m.pieces.append(a, own);
                }
            }
        }

        const constants_moved = for (r.constants.pieces, r.constants.there, r.constants.to) |p, there, to| {
            if (there and p.at != to) break true;
        } else false;
        const globals_moved = for (r.globals.pieces, r.globals.there, r.globals.to) |p, there, to| {
            if (there and p.at != to) break true;
        } else false;
        const syms_moved = for (syms, 0..) |to, idx| {
            if (to != ssa.NONE and to != idx) break true;
        } else false;
        const locals_moved = for (locals, 0..) |to, idx| {
            if (to != ssa.NONE and to != idx) break true;
        } else false;
        if (!constants_moved and !globals_moved and !syms_moved and !locals_moved) return;

        const funcs = m.functions.items;
        if (team != null and funcs.len >= close_chunk_fns) {
            const workers = team.?;
            const n_chunks = funcs.len / close_chunk_fns + @intFromBool(funcs.len % close_chunk_fns != 0);
            var output: ssa.jobs.Output = .{ .child = a };
            var lane_err: [64]?A.Error = @splat(null);
            const Rewrite = struct {
                funcs: []ssa.Function,
                constants: Area,
                globals: Area,
                syms: []const u32,
                locals: []const u32,
                constants_moved: bool,
                globals_moved: bool,
                syms_moved: bool,
                locals_moved: bool,
                output: *ssa.jobs.Output,
                lane_err: *[64]?A.Error,

                fn run(ctx: *const @This(), chunk: usize, wc: *pool.WorkerCtx) void {
                    if (ctx.lane_err[wc.worker_id] != null) return;
                    const out_a = ctx.output.lane(wc.worker_id);
                    const lo = chunk * close_chunk_fns;
                    const hi = @min(lo + close_chunk_fns, ctx.funcs.len);
                    for (lo..hi) |id| {
                        rewriteFunction(
                            out_a,
                            ctx.constants,
                            ctx.globals,
                            ctx.syms,
                            ctx.locals,
                            ctx.constants_moved,
                            ctx.globals_moved,
                            ctx.syms_moved,
                            ctx.locals_moved,
                            &ctx.funcs[id],
                        ) catch |err| {
                            ctx.lane_err[wc.worker_id] = err;
                            return;
                        };
                    }
                }
            };
            const rw: Rewrite = .{
                .funcs = funcs,
                .constants = r.constants,
                .globals = r.globals,
                .syms = syms,
                .locals = locals,
                .constants_moved = constants_moved,
                .globals_moved = globals_moved,
                .syms_moved = syms_moved,
                .locals_moved = locals_moved,
                .output = &output,
                .lane_err = &lane_err,
            };
            workers.parallelForSteal(n_chunks, &rw, Rewrite.run);
            for (lane_err[0..workers.threadCount()]) |maybe_err| if (maybe_err) |err| return err;
        } else {
            for (funcs) |*f| {
                try rewriteFunction(
                    a,
                    r.constants,
                    r.globals,
                    syms,
                    locals,
                    constants_moved,
                    globals_moved,
                    syms_moved,
                    locals_moved,
                    f,
                );
            }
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
    return f.insts.items(.lhs)[mem.findScalar(ssa.Op, f.insts.items(.op), op).?];
}

test "reach: functions stay that calls, addresses, tables, data, imports and threads name" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    try m.placeThreads(
        a,
        &.{
            .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true },
            .{ .bytes = &@as([8]u8, @splat(0)), .alignment = 8, .linked = true },
        },
    );
    try m.addDataPointer(a, .{ .at = lost, .target = .{ .rodata = idle }, .tables = .{ .offset = idle, .len = 12 } });
    try m.addDataPointer(a, .{
        .at = held,
        .target = .{ .rodata = linked },
        .tables = .{ .offset = linked, .len = 12 },
    });
    for ([_]u32{ 10, 8 }, m.threads.offsets) |id, offset| {
        try m.addDataPointer(a, .{ .at = m.threads.at + offset, .target = .{ .function = id } });
    }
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

test "reach: data that stays closes up, keeps its alignment and is named by its new place" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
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
    try m.placeThreads(
        a,
        &.{
            .{ .bytes = &@as([8]u8, @splat(4)), .alignment = 8 },
            .{ .bytes = &@as([4]u8, @splat(0)), .alignment = 4 },
            .{ .bytes = &@as([8]u8, @splat(5)), .alignment = 8 },
        },
    );
    // Behind the end of what it points at.
    try m.addDataPointer(a, .{ .at = slot, .target = .{ .global = first + 8 }, .object = first });
    try testFunction(
        a,
        &m,
        0,
        &.{
            .{ .constant = x }, .{ .constant = wide }, .{ .global = slot }, .{ .import = 1 },
            .{ .thread = 2 },   .{ .address = 2 },
        },
    );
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
    try testing.expect(mem.find(u8, m.rodata.items, "gone") == null);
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
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: Module = .{};
    const zeros: [8]u8 = @splat(0);
    try m.placeThreads(
        a,
        &.{
            .{ .bytes = &zeros, .alignment = 8, .linked = true },
            .{ .bytes = &zeros, .alignment = 8, .linked = true },
        },
    );
    for ([_]u32{ 3, 2 }, m.threads.offsets) |id, offset| {
        try m.addDataPointer(a, .{ .at = m.threads.at + offset, .target = .{ .function = id } });
    }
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

test "reach: a thread-local keeps its addresses when the globals in front of it go" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_]u32{ 8, 64 }) |len| {
        var m: Module = .{};
        _ = try testPiece(a, &m, true, try a.dupe(u8, @as([64]u8, @splat(1))[0..len]), 8);
        const zeros: [8]u8 = @splat(0);
        try m.placeThreads(
            a,
            &.{
                .{ .bytes = &zeros, .alignment = 8, .linked = true },
                .{ .bytes = &zeros, .alignment = 8, .linked = true },
            },
        );
        for ([_]u32{ 1, 2 }, m.threads.offsets) |id, offset| {
            try m.addDataPointer(a, .{ .at = m.threads.at + offset, .target = .{ .function = id } });
        }
        try testFunction(a, &m, 0, &.{.{ .thread = 0 }});
        for (1..3) |i| try testFunction(a, &m, @intCast(i), &.{});
        m.entries = &.{0};
        try run(a, &m, .all);
        try testing.expectEqual(1, m.threads.offsets.len);
        try testing.expectEqual(1, m.data_pointers.items.len);
        try testing.expectEqual(1, m.data_pointers.items[0].target.function);
        try testing.expectEqual(m.threads.at, m.data_pointers.items[0].at);
    }
}

test "reach: used data, C and named sections keep every place" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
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

test "reach: parallel frontier walk and close match serial bit-for-bit" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const buildMod = struct {
        fn build(al: A) !Module {
            var m: Module = .{};
            // Dead pieces at the front force every live piece to move during `close`.
            _ = try testPiece(al, &m, false, "dead_ro0", 8);
            _ = try testPiece(al, &m, true, "dead_gl0", 8);
            _ = try m.internExternSym(al, "dead_sym");
            const live_sym = try m.internExternSym(al, "live_sym");
            const zeros: [8]u8 = @splat(0);
            try m.placeThreads(
                al,
                &.{
                    .{ .bytes = &zeros, .alignment = 8, .linked = false },
                    .{ .bytes = &zeros, .alignment = 8, .linked = false },
                },
            );

            // Build 400 functions: 320 live reachable via wide fanout (triggers parallel frontier >= 256)
            // plus 80 dead unreachable functions, plus interleaved constants and globals.
            const live_n: usize = 320;
            const total_n: usize = 400;
            var ro_offs: [live_n]u32 = undefined;
            var gl_offs: [live_n]u32 = undefined;
            for (0..live_n) |i| {
                const tag: [8]u8 = .{
                    @truncate(i), @truncate(i >> 8), 'R', 'O', 'D', 'A', 'T', 'A',
                };
                ro_offs[i] = try testPiece(al, &m, false, try al.dupe(u8, &tag), 8);
                gl_offs[i] = try testPiece(al, &m, true, try al.dupe(u8, &tag), 8);
            }
            // Root function 0 calls functions 1..300 directly to produce a wide frontier.
            var root_steps = try al.alloc(Step, 300);
            for (0..300) |k| root_steps[k] = .{ .call = @intCast(k + 1) };
            try testFunction(al, &m, 0, root_steps);

            for (1..live_n) |i| {
                var steps: [5]Step = undefined;
                var n_steps: usize = 0;
                steps[n_steps] = .{ .constant = ro_offs[i] };
                n_steps += 1;
                if (i % 3 == 0) {
                    steps[n_steps] = .{ .global = gl_offs[i] };
                    n_steps += 1;
                }
                if (i % 5 == 0) {
                    steps[n_steps] = .{ .import = live_sym };
                    n_steps += 1;
                }
                if (i % 7 == 0) {
                    steps[n_steps] = .{ .thread = 1 };
                    n_steps += 1;
                }
                if (i >= 1 and i <= 19) {
                    steps[n_steps] = .{ .call = @intCast(300 + i) };
                    n_steps += 1;
                }
                try testFunction(al, &m, @intCast(i), steps[0..n_steps]);
            }
            for (live_n..total_n) |i| {
                try testFunction(al, &m, @intCast(i), &.{.{ .constant = 0 }});
            }
            m.entries = &.{0};
            return m;
        }
    }.build;

    var ser = try buildMod(a);
    var par = try buildMod(a);
    const workers = try pool.WorkPool.init(testing.allocator, testing.io, 4);
    defer workers.deinit();

    try runWithTeam(a, &ser, .all, null);
    try runWithTeam(a, &par, .all, workers);

    try testing.expectEqual(ssa.digest.data(&ser), ssa.digest.data(&par));
    try testing.expectEqual(ser.functions.items.len, par.functions.items.len);
    for (ser.functions.items, par.functions.items) |*sf, *pf| {
        try testing.expectEqual(ssa.digest.of(sf), ssa.digest.of(pf));
    }
    try testing.expect(!par.functions.items[319].absent());
    try testing.expect(par.functions.items[320].absent());
}
