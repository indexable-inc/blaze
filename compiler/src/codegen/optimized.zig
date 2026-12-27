//! Optimized functions from earlier builds, for the optimizer to ask for.
//! Module references (function IDs, rodata/global offsets, extern symbols and
//! thread-local indices) are canonicalized into dense per-function local IDs on
//! lookup and encode, then rebound on restore so unrelated edits and ID shifts
//! never invalidate unchanged functions.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const digest = ssa.digest;
const pack = @import("pack.zig");
const squeeze = @import("../fast/squeeze.zig");
const Kept = @import("../ir/opt.zig").Kept;
const A = std.mem.Allocator;
const F = ssa.Function;
const Hash = std.crypto.hash.Blake3;
const assert = std.debug.assert;
const mem = std.mem;
const sort = std.sort;
const heap = std.heap;
const meta = std.meta;

pub const Session = struct {
    home: []const u8,
    io: std.Io,
    options: pack.Options,
    target: []const u8,
    cpu: @import("../cpu_features.zig").CpuFeatures,
    hits: usize = 0,
    round: ?Round = null,

    pub fn kept(s: *Session) Kept {
        return .{ .context = s, .calls = &.{ .open = open, .take = take, .close = close } };
    }

    /// A round that failed is still open.
    pub fn deinit(s: *Session) void {
        if (s.round) |*r| r.deinit();
        s.round = null;
    }

    fn of(context: *anyopaque) *Session {
        return @ptrCast(@alignCast(context));
    }

    fn open(
        context: *anyopaque,
        stage: Kept.Stage,
        m: *const ssa.Module,
        callees: ssa.CalleeFacts,
        callee_counts: []const u64,
        layout: bool,
        settled: ?[]const bool,
    ) !void {
        const s = of(context);
        assert(s.round == null);
        s.round = .{
            .arena = .init(heap.smp_allocator),
            .store = undefined,
            .callees = callees,
            .callee_counts = callee_counts,
            .layout = layout,
            .settled = settled,
            .module = m,
            .refs = &.{},
            .global_pieces = &.{},
        };
        errdefer s.deinit();
        const r = &s.round.?;
        const ra = r.arena.allocator();
        const pack_stage: pack.Stage = switch (stage) {
            .round => |idx| .{ .round = idx },
            .final => .final,
        };
        r.store = try .openPack(ra, s.io, s.home, s.options, s.target, s.cpu, m, pack_stage);
        r.refs = try ra.alloc(SavedRefs, m.functions.items.len);
        @memset(r.refs, .{});
        r.global_pieces = try collectGlobalPieces(ra, m);
    }

    fn take(context: *anyopaque, a: A, i: usize, f: *F) !bool {
        return of(context).round.?.take(a, i, f);
    }

    fn close(context: *anyopaque, m: *const ssa.Module) !void {
        const s = of(context);
        const r = &s.round.?;
        try r.store.publish(m.functions.items, r, encode);
        s.hits += r.store.hits;
        s.deinit();
    }
};

const IdTable = struct {
    const inline_cap = 32;
    inline_buf: [inline_cap]u32 = undefined,
    len: u32 = 0,
    overflow: std.ArrayListUnmanaged(u32) = .empty,
    index: std.AutoHashMapUnmanaged(u32, u32) = .empty,

    fn slice(t: *const IdTable) []const u32 {
        return if (t.overflow.items.len != 0) t.overflow.items else t.inline_buf[0..t.len];
    }

    fn find(t: *const IdTable, raw: u32) ?u32 {
        if (t.index.count() != 0) return t.index.get(raw);
        for (t.slice(), 0..) |v, idx| if (v == raw) return @intCast(idx);
        return null;
    }

    fn intern(t: *IdTable, a: A, raw: u32) A.Error!u32 {
        if (t.find(raw)) |local| return local;
        const local: u32 = @intCast(t.slice().len);
        if (t.overflow.items.len == 0 and t.len < inline_cap) {
            t.inline_buf[t.len] = raw;
            t.len += 1;
            return local;
        }
        if (t.overflow.items.len == 0) {
            try t.overflow.ensureTotalCapacity(a, inline_cap * 2);
            t.overflow.appendSliceAssumeCapacity(t.inline_buf[0..t.len]);
            try t.index.ensureTotalCapacity(a, inline_cap * 2);
            for (t.overflow.items, 0..) |v, idx| t.index.putAssumeCapacity(v, @intCast(idx));
        }
        try t.overflow.append(a, raw);
        try t.index.put(a, raw, local);
        return local;
    }

    fn deinit(t: *IdTable, a: A) void {
        t.overflow.deinit(a);
        t.index.deinit(a);
    }

    fn save(t: *const IdTable, a: A) A.Error![]u32 {
        const items = t.slice();
        return if (items.len == 0) &.{} else try a.dupe(u32, items);
    }
};

const Refs = struct {
    fns: IdTable = .{},
    rodata: IdTable = .{},
    globals: IdTable = .{},
    externs: IdTable = .{},
    threads: IdTable = .{},

    fn deinit(r: *Refs, a: A) void {
        r.fns.deinit(a);
        r.rodata.deinit(a);
        r.globals.deinit(a);
        r.externs.deinit(a);
        r.threads.deinit(a);
    }

    fn save(r: *const Refs, a: A) A.Error!SavedRefs {
        var out: SavedRefs = .{};
        errdefer out.deinit(a);
        out.fns = try r.fns.save(a);
        out.rodata = try r.rodata.save(a);
        out.globals = try r.globals.save(a);
        out.externs = try r.externs.save(a);
        out.threads = try r.threads.save(a);
        return out;
    }
};

const SavedRefs = struct {
    fns: []u32 = &.{},
    rodata: []u32 = &.{},
    globals: []u32 = &.{},
    externs: []u32 = &.{},
    threads: []u32 = &.{},

    fn deinit(r: *SavedRefs, a: A) void {
        if (r.fns.len != 0) a.free(r.fns);
        if (r.rodata.len != 0) a.free(r.rodata);
        if (r.globals.len != 0) a.free(r.globals);
        if (r.externs.len != 0) a.free(r.externs);
        if (r.threads.len != 0) a.free(r.threads);
        r.* = .{};
    }

    fn empty(r: *const SavedRefs) bool {
        return r.fns.len == 0 and r.rodata.len == 0 and r.globals.len == 0 and
            r.externs.len == 0 and r.threads.len == 0;
    }
};

const GlobalPiece = struct { at: u32, len: u32 };

fn collectGlobalPieces(a: A, m: *const ssa.Module) A.Error![]GlobalPiece {
    var list: std.ArrayListUnmanaged(GlobalPiece) = .empty;
    for (m.pieces.items) |p| {
        if (p.global) try list.append(a, .{ .at = p.at, .len = p.len });
    }
    sort.pdq(GlobalPiece, list.items, {}, struct {
        fn less(_: void, x: GlobalPiece, y: GlobalPiece) bool {
            return if (x.at != y.at) x.at < y.at else x.len < y.len;
        }
    }.less);
    var n: usize = 0;
    for (list.items) |p| {
        if (n != 0) {
            const last = &list.items[n - 1];
            if (p.at < last.at + last.len or p.at == last.at) {
                last.len = @max(last.len, p.at + p.len - last.at);
                continue;
            }
        }
        list.items[n] = p;
        n += 1;
    }
    return list.items[0..n];
}

fn findGlobalPiece(pieces: []const GlobalPiece, at: u32) ?usize {
    const i = sort.upperBound(GlobalPiece, pieces, at, struct {
        fn order(place: u32, p: GlobalPiece) std.math.Order {
            return std.math.order(place, p.at);
        }
    }.order);
    if (i == 0) return null;
    const p = pieces[i - 1];
    return if (at - p.at < p.len) i - 1 else null;
}

const Fixed = meta.Elem(@FieldType(@FieldType(ssa.Module, "fixed"), "items"));

fn findFixed(m: *const ssa.Module, offset: u32) ?Fixed {
    const n = sort.partitionPoint(Fixed, m.fixed.items, offset, struct {
        fn before(at: u32, p: Fixed) bool {
            return p.at + p.len <= at;
        }
    }.before);
    if (n == m.fixed.items.len) return null;
    const part = m.fixed.items[n];
    return if (part.at <= offset) part else null;
}

fn fixedPointers(m: *const ssa.Module, offset: u32, len: u32) []const ssa.DataPointer {
    const list = m.data_pointers.items;
    const before = struct {
        fn before(at: u32, p: ssa.DataPointer) bool {
            return p.at + 8 <= at;
        }
    }.before;
    const first = sort.partitionPoint(ssa.DataPointer, list, offset, before);
    const last = sort.partitionPoint(ssa.DataPointer, list, offset +| len +| 7, before);
    return list[first..last];
}

fn hashRodata(h: *Hash, m: *const ssa.Module, offset: u32, len: u32) void {
    const all = m.rodata.items;
    if (offset > all.len) {
        digest.add(h, false);
        return;
    }
    digest.add(h, true);
    const avail: u32 = @intCast(@min(@as(usize, len), all.len - offset));
    const entries = m.vtable_entries.items;
    const first = sort.partitionPoint(ssa.VtableEntry, entries, offset, struct {
        fn before(at: u32, e: ssa.VtableEntry) bool {
            return e.rodata_offset + 4 <= at;
        }
    }.before);
    var count: u32 = 0;
    for (entries[first..]) |e| {
        if (e.rodata_offset >= offset + avail) break;
        digest.add(h, e.rodata_offset -| offset);
        digest.add(h, e.rodata_offset < offset);
        count += 1;
    }
    digest.add(h, count);
    digest.add(h, all[offset..][0..avail]);
}

const Round = struct {
    arena: heap.ArenaAllocator,
    store: pack.Store,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64,
    layout: bool,
    settled: ?[]const bool,
    module: *const ssa.Module,
    /// Per-function saved reference tables for cache misses, allocated from `smp_allocator`.
    refs: []SavedRefs,
    global_pieces: []const GlobalPiece,

    fn deinit(c: *Round) void {
        const smp = heap.smp_allocator;
        for (c.refs) |*r| r.deinit(smp);
        c.arena.deinit();
    }

    fn take(c: *Round, a: A, i: usize, f: *F) !bool {
        if (f.machine != null or f.insts.len == 0) return false;
        const smp = heap.smp_allocator;
        var refs: Refs = .{};
        defer refs.deinit(smp);

        var h = Hash.init(.{});
        try hashCanonicalBody(&h, smp, f, &refs);
        digest.add(&h, c.layout);
        digest.add(&h, if (c.settled) |s| s[i] else false);
        if (!try c.hashModuleFacts(&h, smp, f, &refs)) return false;

        var key: pack.Key = undefined;
        h.final(&key);
        if (c.store.lookup(i, key)) |reader_val| {
            var reader = reader_val;
            try restore(&reader, a, f, &refs);
            return true;
        }
        c.refs[i] = try refs.save(smp);
        return false;
    }

    fn hashModuleFacts(c: *const Round, h: *Hash, smp: A, f: *const F, refs: *Refs) A.Error!bool {
        const m = c.module;
        for (refs.externs.slice()) |sym_id| {
            if (sym_id >= m.extern_syms.items.len) return false;
            digest.add(h, m.extern_syms.items[sym_id]);
        }
        const ops = f.insts.items(.op);
        const lhss = f.insts.items(.lhs);
        const rhss = f.insts.items(.rhs);
        const auxs = f.insts.items(.aux);
        for (ops, lhss, rhss) |op, lhs, rhs| {
            if (op == .str_ptr) hashRodata(h, m, lhs, rhs);
        }
        try hashRodataOverlaps(h, smp, f, refs);

        const initial_globals = refs.globals.slice().len;
        for (0..initial_globals) |g_idx| {
            const off = refs.globals.slice()[g_idx];
            if (!try hashFixedGlobal(h, smp, m, off, refs)) return false;
        }
        try hashGlobalOverlaps(h, smp, m, c.global_pieces, refs.globals.slice()[0..initial_globals]);

        if (c.store.options.goal == .speed) {
            for (ops, auxs) |op, id| {
                if (op != .call) continue;
                if (id >= c.callees.len) return false;
                digest.add(h, c.callees[id]);
                const count: u64 = if (id < c.callee_counts.len) c.callee_counts[id] else 0;
                digest.add(h, count);
            }
        }
        return true;
    }
};

fn hashCanonicalBody(h: *Hash, smp: A, f: *const F, refs: *Refs) A.Error!void {
    const ops = f.insts.items(.op);
    const lhss = f.insts.items(.lhs);
    const auxs = f.insts.items(.aux);
    // Intern in instruction order so local IDs are deterministic and independent of raw module numbering.
    for (ops, lhss, auxs) |op, lhs, aux| {
        switch (op) {
            .call, .fn_ptr => _ = try refs.fns.intern(smp, aux),
            .str_ptr => _ = try refs.rodata.intern(smp, lhs),
            .global_addr => _ = try refs.globals.intern(smp, lhs),
            .extern_addr => _ = try refs.externs.intern(smp, lhs),
            .thread_addr => _ = try refs.threads.intern(smp, lhs),
            else => {},
        }
    }
    inline for (comptime meta.fieldNames(F)) |name| {
        if (comptime mem.eql(u8, name, "name")) continue;
        if (comptime mem.eql(u8, name, "insts")) {
            hashCanonicalInsts(h, f, refs);
        } else digest.add(h, @field(f, name));
    }
}

fn hashCanonicalInsts(h: *Hash, f: *const F, refs: *const Refs) void {
    const columns = f.insts.slice();
    const ops = columns.items(.op);
    digest.add(h, f.insts.len);
    inline for (fields) |field| {
        if (comptime field == .lhs) {
            const lhs = columns.items(.lhs);
            var start: usize = 0;
            for (ops, lhs, 0..) |op, val, idx| {
                const table: ?*const IdTable = switch (op) {
                    .str_ptr => &refs.rodata,
                    .global_addr => &refs.globals,
                    .extern_addr => &refs.externs,
                    .thread_addr => &refs.threads,
                    else => null,
                };
                if (table) |t| {
                    h.update(mem.sliceAsBytes(lhs[start..idx]));
                    const local = t.find(val).?;
                    digest.add(h, local);
                    start = idx + 1;
                }
            }
            h.update(mem.sliceAsBytes(lhs[start..]));
        } else if (comptime field == .aux) {
            const aux = columns.items(.aux);
            var start: usize = 0;
            for (ops, aux, 0..) |op, val, idx| {
                if (op != .call and op != .fn_ptr) continue;
                h.update(mem.sliceAsBytes(aux[start..idx]));
                const local = refs.fns.find(val).?;
                digest.add(h, local);
                start = idx + 1;
            }
            h.update(mem.sliceAsBytes(aux[start..]));
        } else {
            const T = @FieldType(ssa.Inst, @tagName(field));
            digest.add(h, @as([]const T, columns.items(field)));
        }
    }
}

fn hashFixedGlobal(h: *Hash, smp: A, m: *const ssa.Module, off: u32, refs: *Refs) A.Error!bool {
    const part = findFixed(m, off) orelse {
        digest.add(h, false);
        return true;
    };
    digest.add(h, true);
    const len = part.at + part.len - off;
    digest.add(h, m.globals.items[off..][0..len]);
    const pointers = fixedPointers(m, off, len);
    digest.add(h, pointers.len);
    for (pointers) |p| {
        const materializes = p.tables.len == 0;
        digest.add(h, p.at -% off);
        digest.add(h, p.len);
        digest.add(h, materializes);
        digest.add(h, meta.activeTag(p.target));
        if (!materializes) continue;
        switch (p.target) {
            .rodata => |at| {
                const can_place = p.len != 0 or p.object == at;
                digest.add(h, can_place);
                if (!can_place) continue;
                digest.add(h, try refs.rodata.intern(smp, at));
                hashRodata(h, m, at, p.len);
            },
            .global => |at| {
                const can_place = p.len != 0 or p.object == at;
                digest.add(h, can_place);
                if (!can_place) continue;
                digest.add(h, try refs.globals.intern(smp, at));
                if (findFixed(m, at)) |nested| {
                    const nlen = nested.at + nested.len - at;
                    if (fixedPointers(m, at, nlen).len != 0) return false;
                    digest.add(h, true);
                    digest.add(h, m.globals.items[at..][0..nlen]);
                } else {
                    digest.add(h, false);
                }
            },
            .function => |fn_id| digest.add(h, try refs.fns.intern(smp, fn_id)),
            .external => {},
        }
    }
    return true;
}

fn hashRodataOverlaps(h: *Hash, smp: A, f: *const F, refs: *const Refs) A.Error!void {
    const count = refs.rodata.slice().len;
    if (count < 2) return;
    const Span = struct { off: u32, end: u64, local: u32 };
    var stack_buf: [IdTable.inline_cap]Span = undefined;
    const spans = if (count <= stack_buf.len) stack_buf[0..count] else try smp.alloc(Span, count);
    defer if (count > stack_buf.len) smp.free(spans);
    for (refs.rodata.slice(), 0..) |off, local| {
        spans[local] = .{ .off = off, .end = off, .local = @intCast(local) };
    }
    for (f.insts.items(.op), f.insts.items(.lhs), f.insts.items(.rhs)) |op, lhs, rhs| {
        if (op != .str_ptr) continue;
        const local = refs.rodata.find(lhs).?;
        spans[local].end = @max(spans[local].end, @as(u64, lhs) + rhs);
    }
    sort.pdq(Span, spans, {}, struct {
        fn less(_: void, a: Span, b: Span) bool {
            return a.off < b.off;
        }
    }.less);
    var overlaps: u32 = 0;
    for (spans, 0..) |a, idx| {
        for (spans[idx + 1 ..]) |b| {
            if (b.off >= a.end) break;
            digest.add(h, .{ a.local, b.local, b.off - a.off });
            overlaps += 1;
        }
    }
    digest.add(h, overlaps);
}

fn hashGlobalOverlaps(
    h: *Hash,
    smp: A,
    m: *const ssa.Module,
    pieces: []const GlobalPiece,
    globals: []const u32,
) A.Error!void {
    const count = globals.len;
    if (count < 2) return;
    const Entry = struct { off: u32, local: u32 };
    var stack_buf: [IdTable.inline_cap]Entry = undefined;
    const entries = if (count <= stack_buf.len) stack_buf[0..count] else try smp.alloc(Entry, count);
    defer if (count > stack_buf.len) smp.free(entries);
    for (globals, 0..) |off, local| entries[local] = .{ .off = off, .local = @intCast(local) };
    sort.pdq(Entry, entries, {}, struct {
        fn less(_: void, a: Entry, b: Entry) bool {
            return a.off < b.off;
        }
    }.less);
    var overlaps: u32 = 0;
    for (entries, 0..) |a, idx| {
        const piece_a = if (pieces.len != 0) findGlobalPiece(pieces, a.off) else null;
        const fixed_a = findFixed(m, a.off);
        for (entries[idx + 1 ..]) |b| {
            const delta = b.off - a.off;
            const same = if (pieces.len != 0)
                (piece_a != null and piece_a == findGlobalPiece(pieces, b.off))
            else if (fixed_a) |fa|
                (b.off < fa.at + fa.len)
            else
                (delta <= 4096);
            if (!same) break;
            digest.add(h, .{ a.local, b.local, delta });
            overlaps += 1;
        }
    }
    digest.add(h, overlaps);
}

const Lookup = struct {
    items: []const u32,
    map: std.AutoHashMapUnmanaged(u32, u32) = .empty,

    fn init(a: A, items: []const u32) A.Error!Lookup {
        var out: Lookup = .{ .items = items };
        if (items.len > IdTable.inline_cap) {
            try out.map.ensureTotalCapacity(a, @intCast(items.len));
            for (items, 0..) |raw, idx| out.map.putAssumeCapacity(raw, @intCast(idx));
        }
        return out;
    }

    fn find(l: *const Lookup, raw: u32) ?u32 {
        if (l.map.count() != 0) return l.map.get(raw);
        for (l.items, 0..) |v, idx| if (v == raw) return @intCast(idx);
        return null;
    }
};

const lists = .{ "blocks", "block_preds", "phi_incomings", "call_args" };
const fields = std.enums.values(meta.FieldEnum(ssa.Inst));

fn encode(w: *squeeze.Writer, r: *const Round, idx: usize, f: *const F) A.Error!bool {
    const saved = &r.refs[idx];
    const n: u32 = @intCast(f.insts.len);
    try w.one(u32, &n);
    if (saved.empty()) {
        // Ensure no pass synthesized a module reference for a function that had none.
        for (f.insts.items(.op)) |op| {
            switch (op) {
                .call, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr => return false,
                else => {},
            }
        }
        inline for (fields) |field| try w.all(f.insts.items(field));
    } else {
        const ops = f.insts.items(.op);
        const fns = try Lookup.init(w.a, saved.fns);
        const rodata = try Lookup.init(w.a, saved.rodata);
        const globals = try Lookup.init(w.a, saved.globals);
        const externs = try Lookup.init(w.a, saved.externs);
        const threads = try Lookup.init(w.a, saved.threads);
        inline for (fields) |field| {
            if (comptime field == .lhs) {
                const raw = f.insts.items(.lhs);
                const canon = try w.a.dupe(u32, raw);
                for (ops, canon) |op, *val| {
                    val.* = switch (op) {
                        .str_ptr => rodata.find(val.*) orelse return false,
                        .global_addr => globals.find(val.*) orelse return false,
                        .extern_addr => externs.find(val.*) orelse return false,
                        .thread_addr => threads.find(val.*) orelse return false,
                        else => continue,
                    };
                }
                try w.all(canon);
            } else if (comptime field == .aux) {
                const raw = f.insts.items(.aux);
                const canon = try w.a.dupe(u32, raw);
                for (ops, canon) |op, *val| {
                    if (op != .call and op != .fn_ptr) continue;
                    val.* = fns.find(val.*) orelse return false;
                }
                try w.all(canon);
            } else {
                try w.all(f.insts.items(field));
            }
        }
    }
    inline for (lists) |name| {
        const items = @field(f, name).items;
        const len: u32 = @intCast(items.len);
        try w.one(u32, &len);
        try w.all(items);
    }
    return true;
}

// Only native build arenas request reuse. Size builds can still be
// borrowing the input here, so never resize or free the old columns.
fn restore(r: *squeeze.Reader, a: A, f: *F, refs: *const Refs) !void {
    var body: F = .{ .name = f.name };
    try body.insts.resize(a, try r.one(a, u32));
    inline for (fields) |field| try r.all(@FieldType(ssa.Inst, @tagName(field)), body.insts.items(field));
    inline for (lists) |name| {
        const list = &@field(body, name);
        try list.resize(a, try r.one(a, u32));
        try r.all(meta.Elem(@TypeOf(list.items)), list.items);
    }
    if (r.bytes.len != 0) return error.OutOfStep;
    const fns = refs.fns.slice();
    const rodata = refs.rodata.slice();
    const globals = refs.globals.slice();
    const externs = refs.externs.slice();
    const threads = refs.threads.slice();
    const ops = body.insts.items(.op);
    const lhss = body.insts.items(.lhs);
    const auxs = body.insts.items(.aux);
    for (ops, lhss, auxs) |op, *lhs, *aux| {
        switch (op) {
            .call, .fn_ptr => {
                if (aux.* >= fns.len) return error.OutOfStep;
                aux.* = fns[aux.*];
            },
            .str_ptr => {
                if (lhs.* >= rodata.len) return error.OutOfStep;
                lhs.* = rodata[lhs.*];
            },
            .global_addr => {
                if (lhs.* >= globals.len) return error.OutOfStep;
                lhs.* = globals[lhs.*];
            },
            .extern_addr => {
                if (lhs.* >= externs.len) return error.OutOfStep;
                lhs.* = externs[lhs.*];
            },
            .thread_addr => {
                if (lhs.* >= threads.len) return error.OutOfStep;
                lhs.* = threads[lhs.*];
            },
            else => {},
        }
    }
    f.insts = body.insts;
    inline for (lists) |name| @field(f, name) = @field(body, name);
}
