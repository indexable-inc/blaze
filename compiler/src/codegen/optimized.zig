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
    use_cross_round: bool = true,
    hits: usize = 0,
    cross_round_hits: usize = 0,
    arena: ?heap.ArenaAllocator = null,
    store: ?pack.Store = null,
    pack_loaded: bool = false,
    global_pieces: []const GlobalPiece = &.{},
    global_pieces_source_len: usize = 0,
    /// Distinct keys checked across all rounds in this session, in first-seen order.
    touched: std.AutoArrayHashMapUnmanaged(pack.Key, void) = .empty,
    /// Newly encoded rows produced by misses across all rounds in this session.
    pending: std.AutoHashMapUnmanaged(pack.Key, []const u8) = .empty,
    checked: usize = 0,
    outside: usize = 0,
    made: usize = 0,
    pending_payload_bytes: usize = 0,
    seen_world_digest: ?u64 = null,
    seen_site_digests: []const u64 = &.{},
    seen_principals: []const u64 = &.{},
    round: ?Round = null,

    pub fn kept(s: *Session) Kept {
        return .{
            .context = s,
            .calls = &.{ .open = open, .take = take, .close = close },
            .cross_round = if (s.options.goal == .speed and s.use_cross_round) .{
                .context = s,
                .calls = &.{ .load = crossRoundLoad, .save = crossRoundSave, .report = crossRoundReport },
            } else null,
        };
    }

    fn ensureStoreMeta(s: *Session, m: *const ssa.Module) A.Error!*pack.Store {
        if (s.arena == null) s.arena = .init(heap.smp_allocator);
        const sa = s.arena.?.allocator();
        if (s.store == null) {
            s.store = try pack.Store.initMeta(
                sa,
                s.io,
                s.home,
                s.options,
                s.target,
                s.cpu,
                m,
                .opt,
            );
            s.pack_loaded = false;
        }
        return &s.store.?;
    }

    fn crossRoundLoad(context: *anyopaque, a: A, m: *const ssa.Module, team: ?*ssa.jobs.Team) !?[]const u8 {
        const s = of(context);
        const store = try s.ensureStoreMeta(m);
        return store.readSidecar(a, "xround", team);
    }

    fn crossRoundSave(context: *anyopaque, m: *const ssa.Module, bytes: []const u8, team: ?*ssa.jobs.Team) !void {
        const s = of(context);
        const store = try s.ensureStoreMeta(m);
        const sa = s.arena.?.allocator();
        _ = try store.writeSidecar(sa, "xround", bytes, team);
    }

    fn crossRoundReport(context: *anyopaque, restored: usize, recomputed: usize) void {
        const s = of(context);
        s.cross_round_hits += restored;
        s.hits += restored;
        s.made += recomputed;
    }

    pub fn deinit(s: *Session) void {
        if (s.round) |*r| r.deinit();
        s.round = null;
        if (s.arena) |*a| a.deinit();
        s.arena = null;
        s.store = null;
        s.pack_loaded = false;
    }

    /// Publish all newly optimized rows collected across the session's rounds in one pack write.
    pub fn finish(s: *Session) A.Error!void {
        const store = &(s.store orelse return);
        if (!s.pack_loaded or s.pending.count() == 0) return;
        const sa = s.arena.?.allocator();
        const lease = @import("../fast/work_pool.zig").acquireSharedPool() catch null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;
        try store.publishPending(
            sa,
            s.touched.keys(),
            &s.pending,
            s.checked,
            s.outside,
            s.made,
            s.pending_payload_bytes,
            team,
        );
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
        team: ?*ssa.jobs.Team,
    ) !void {
        const s = of(context);
        assert(s.round == null);
        const store = try s.ensureStoreMeta(m);
        if (!s.pack_loaded) {
            try store.loadPack(team);
            s.pack_loaded = true;
        }
        const sa = s.arena.?.allocator();
        if (s.global_pieces.len == 0 or s.global_pieces_source_len != m.pieces.items.len) {
            s.global_pieces = try collectGlobalPieces(sa, m);
            s.global_pieces_source_len = m.pieces.items.len;
        }
        if (m.devirt.world_digest != 0 and m.devirt.sites.len != 0) {
            if (s.seen_world_digest) |prev| {
                if (prev == m.devirt.world_digest) {
                    if (m.devirt.sites.len != s.seen_site_digests.len) return error.ConflictingDevirtWorld;
                    for (m.devirt.sites, s.seen_site_digests, s.seen_principals) |site, d, p| {
                        if (site.digest != d or site.principal_digest != p) return error.ConflictingDevirtWorld;
                    }
                }
            } else {
                const digests = try sa.alloc(u64, m.devirt.sites.len);
                const principals = try sa.alloc(u64, m.devirt.sites.len);
                for (m.devirt.sites, digests, principals) |site, *d, *p| {
                    d.* = site.digest;
                    p.* = site.principal_digest;
                }
                s.seen_world_digest = m.devirt.world_digest;
                s.seen_site_digests = digests;
                s.seen_principals = principals;
            }
        }
        const smp = heap.smp_allocator;
        const n = m.functions.items.len;
        const slots = try smp.alloc(Slot, n);
        errdefer smp.free(slots);
        @memset(slots, .{});
        const refs = try smp.alloc(SavedRefs, n);
        errdefer smp.free(refs);
        @memset(refs, .{});
        s.round = .{
            .session = s,
            .is_final = stage == .final,
            .callees = callees,
            .callee_counts = callee_counts,
            .layout = layout,
            .settled = settled,
            .module = m,
            .slots = slots,
            .refs = refs,
        };
    }

    fn take(context: *anyopaque, a: A, scratch: A, i: usize, f: *F, borrowed: bool) !Kept.Hit {
        return of(context).round.?.take(a, scratch, i, f, borrowed);
    }

    fn close(context: *anyopaque, m: *const ssa.Module, unchanged: []const bool) !void {
        const s = of(context);
        const r = &s.round.?;
        defer {
            r.deinit();
            s.round = null;
        }
        assert(unchanged.len == m.functions.items.len);
        const store = &s.store.?;
        const sa = s.arena.?.allocator();
        var scratch_arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer scratch_arena.deinit();
        var w: squeeze.Writer = .{ .by = {}, .a = scratch_arena.allocator() };
        for (r.slots, m.functions.items, 0..) |slot, *f, i| {
            const key = slot.key orelse continue;
            s.checked += 1;
            try s.touched.put(sa, key, {});
            if (slot.hit) {
                s.hits += 1;
                if (store.rows.get(key)) |old| {
                    if (!old.base) s.outside += 1;
                } else {
                    s.outside += 1;
                }
                continue;
            }
            s.made += 1;
            s.outside += 1;
            if (store.rows.contains(key) or s.pending.contains(key)) continue;
            // A 0-byte payload is the sentinel for an unchanged function (encoded bodies are >= 20 bytes).
            if (unchanged[i]) {
                try s.pending.put(sa, key, "");
                continue;
            }
            _ = scratch_arena.reset(.{ .retain_with_limit = @import("../fast/arena.zig").scratch_kept });
            w = .{ .by = {}, .a = scratch_arena.allocator() };
            if (!try encode(&w, r, i, f)) continue;
            assert(w.bytes.items.len != 0);
            const copy = try sa.dupe(u8, w.bytes.items);
            try s.pending.put(sa, key, copy);
            s.pending_payload_bytes += copy.len;
        }
    }
};

const Slot = struct {
    key: ?pack.Key = null,
    hit: bool = false,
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
    devirt_sites: IdTable = .{},

    fn deinit(r: *Refs, a: A) void {
        r.fns.deinit(a);
        r.rodata.deinit(a);
        r.globals.deinit(a);
        r.externs.deinit(a);
        r.threads.deinit(a);
        r.devirt_sites.deinit(a);
    }

    fn save(r: *const Refs, a: A) A.Error!SavedRefs {
        var out: SavedRefs = .{};
        errdefer out.deinit(a);
        out.fns = try r.fns.save(a);
        out.rodata = try r.rodata.save(a);
        out.globals = try r.globals.save(a);
        out.externs = try r.externs.save(a);
        out.threads = try r.threads.save(a);
        out.devirt_sites = try r.devirt_sites.save(a);
        return out;
    }
};

const SavedRefs = struct {
    fns: []u32 = &.{},
    rodata: []u32 = &.{},
    globals: []u32 = &.{},
    externs: []u32 = &.{},
    threads: []u32 = &.{},
    devirt_sites: []u32 = &.{},

    fn deinit(r: *SavedRefs, a: A) void {
        if (r.fns.len != 0) a.free(r.fns);
        if (r.rodata.len != 0) a.free(r.rodata);
        if (r.globals.len != 0) a.free(r.globals);
        if (r.externs.len != 0) a.free(r.externs);
        if (r.threads.len != 0) a.free(r.threads);
        if (r.devirt_sites.len != 0) a.free(r.devirt_sites);
        r.* = .{};
    }

    fn empty(r: *const SavedRefs) bool {
        return r.fns.len == 0 and r.rodata.len == 0 and r.globals.len == 0 and
            r.externs.len == 0 and r.threads.len == 0 and r.devirt_sites.len == 0;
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
    session: *const Session,
    is_final: bool,
    callees: ssa.CalleeFacts,
    callee_counts: []const u64,
    layout: bool,
    settled: ?[]const bool,
    module: *const ssa.Module,
    slots: []Slot,
    /// Per-function saved reference tables for cache misses, allocated from `smp_allocator`.
    refs: []SavedRefs,

    fn deinit(c: *Round) void {
        const smp = heap.smp_allocator;
        for (c.refs) |*r| r.deinit(smp);
        smp.free(c.refs);
        smp.free(c.slots);
    }

    fn take(c: *Round, a: A, scratch: A, i: usize, f: *F, borrowed: bool) !Kept.Hit {
        if (f.machine != null or f.insts.len == 0) return .miss;
        var refs: Refs = .{};

        var h = Hash.init(.{});
        try hashCanonicalBody(&h, scratch, f, &refs);
        digest.add(&h, c.is_final);
        digest.add(&h, c.layout);
        digest.add(&h, if (c.settled) |s| s[i] else false);
        if (!try c.hashModuleFacts(&h, scratch, i, f, &refs)) return .miss;

        var key: pack.Key = undefined;
        h.final(&key);
        const bytes: ?[]const u8 = if (c.session.store.?.rows.get(key)) |row|
            row.bytes
        else
            c.session.pending.get(key);
        if (bytes) |payload| {
            if (payload.len == 0) {
                if (borrowed) f.* = try f.clone(a);
                c.slots[i] = .{ .key = key, .hit = true };
                return .unchanged;
            }
            var reader: squeeze.Reader = .{ .by = {}, .bytes = payload };
            try restore(&reader, a, f, &refs);
            c.slots[i] = .{ .key = key, .hit = true };
            return .changed;
        }
        c.slots[i] = .{ .key = key, .hit = false };
        c.refs[i] = try refs.save(heap.smp_allocator);
        return .miss;
    }

    fn hashModuleFacts(c: *const Round, h: *Hash, scratch: A, fn_idx: usize, f: *const F, refs: *Refs) A.Error!bool {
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
        try hashRodataOverlaps(h, scratch, f, refs);

        const initial_globals = refs.globals.slice().len;
        for (0..initial_globals) |g_idx| {
            const off = refs.globals.slice()[g_idx];
            if (!try hashFixedGlobal(h, scratch, m, off, refs)) return false;
        }
        try hashGlobalOverlaps(h, scratch, m, c.session.global_pieces, refs.globals.slice()[0..initial_globals]);

        if (c.session.options.goal == .speed) {
            for (ops, auxs) |op, id| {
                if (op != .call) continue;
                if (id >= c.callees.len) return false;
                digest.add(h, c.callees[id]);
                const count: u64 = if (id < c.callee_counts.len) c.callee_counts[id] else 0;
                digest.add(h, count);
            }
            const takes_world = m.devirt.visibility.fn_takes_world.len == 0 or
                (fn_idx < m.devirt.visibility.fn_takes_world.len and m.devirt.visibility.fn_takes_world[fn_idx]);
            const site_ids = refs.devirt_sites.slice();
            if (takes_world and site_ids.len != 0) {
                const caller_crate: u32 = if (fn_idx < m.devirt.visibility.fn_crate.len)
                    m.devirt.visibility.fn_crate[fn_idx]
                else
                    ssa.NONE;
                const site_digests = try scratch.alloc(u64, site_ids.len);
                defer scratch.free(site_digests);
                for (site_ids, site_digests) |site_id, *out_d| {
                    if (site_id >= m.devirt.sites.len) return false;
                    const site = m.devirt.sites[site_id];
                    const targets = m.devirt.targets[site.targets_start..][0..site.targets_len];
                    var all_seen = true;
                    if (m.devirt.visibility.crate_count != 0 and caller_crate != ssa.NONE) {
                        for (targets) |target| {
                            if (!m.devirt.targetVisible(caller_crate, target)) {
                                all_seen = false;
                                break;
                            }
                        }
                    }
                    if (all_seen) {
                        out_d.* = site.digest;
                    } else {
                        var sh = Hash.init(.{});
                        digest.add(&sh, site.digest);
                        for (targets) |target| {
                            digest.add(&sh, .{
                                target.type_digest,
                                m.devirt.targetVisible(caller_crate, target),
                            });
                        }
                        var sbytes: [Hash.digest_length]u8 = undefined;
                        sh.final(&sbytes);
                        out_d.* = mem.readInt(u64, sbytes[0..8], .little);
                    }
                }
                sort.pdq(u64, site_digests, {}, sort.asc(u64));
                for (site_digests) |d| digest.add(h, d);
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
            .load32 => if (aux != ssa.NONE) {
                _ = try refs.devirt_sites.intern(smp, aux);
            },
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
                const local: ?u32 = switch (op) {
                    .call, .fn_ptr => refs.fns.find(val).?,
                    .load32 => if (val != ssa.NONE) refs.devirt_sites.find(val).? else null,
                    else => null,
                };
                if (local) |id| {
                    h.update(mem.sliceAsBytes(aux[start..idx]));
                    digest.add(h, id);
                    start = idx + 1;
                }
            }
            h.update(mem.sliceAsBytes(aux[start..]));
        } else {
            const T = @FieldType(ssa.Inst, @tagName(field));
            digest.add(h, @as([]const T, columns.items(field)));
        }
    }
}

const max_fixed_nodes: usize = 64;
const max_fixed_depth: u8 = 8;

comptime {
    assert(max_fixed_nodes > 0);
    assert(max_fixed_depth > 0);
}

fn hashFixedGlobal(h: *Hash, smp: A, m: *const ssa.Module, root_off: u32, refs: *Refs) A.Error!bool {
    const WorkItem = struct { off: u32, depth: u8 };
    var queue: [max_fixed_nodes]WorkItem = undefined;
    var visited: [max_fixed_nodes]u32 = undefined;
    var q_head: usize = 0;
    var q_tail: usize = 1;
    var visited_len: usize = 1;
    queue[0] = .{ .off = root_off, .depth = 0 };
    visited[0] = root_off;

    while (q_head < q_tail) : (q_head += 1) {
        const item = queue[q_head];
        const off = item.off;
        const part = findFixed(m, off) orelse {
            digest.add(h, false);
            continue;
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
                    var seen = false;
                    for (visited[0..visited_len]) |v| {
                        if (v == at) {
                            seen = true;
                            break;
                        }
                    }
                    digest.add(h, seen);
                    if (seen) continue;
                    if (item.depth + 1 >= max_fixed_depth or q_tail >= max_fixed_nodes) return false;
                    visited[visited_len] = at;
                    visited_len += 1;
                    queue[q_tail] = .{ .off = at, .depth = item.depth + 1 };
                    q_tail += 1;
                },
                .function => |fn_id| digest.add(h, try refs.fns.intern(smp, fn_id)),
                .external => {},
            }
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
        for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
            switch (op) {
                .call, .fn_ptr, .str_ptr, .global_addr, .extern_addr, .thread_addr => return false,
                .load32 => if (aux != ssa.NONE) return false,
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
        const devirt_sites = try Lookup.init(w.a, saved.devirt_sites);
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
                    if (op == .call or op == .fn_ptr) {
                        val.* = fns.find(val.*) orelse return false;
                    } else if (op == .load32 and val.* != ssa.NONE) {
                        val.* = devirt_sites.find(val.*) orelse return false;
                    }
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
    const devirt_sites = refs.devirt_sites.slice();
    const ops = body.insts.items(.op);
    const lhss = body.insts.items(.lhs);
    const auxs = body.insts.items(.aux);
    for (ops, lhss, auxs) |op, *lhs, *aux| {
        switch (op) {
            .call, .fn_ptr => {
                if (aux.* >= fns.len) return error.OutOfStep;
                aux.* = fns[aux.*];
            },
            .load32 => if (aux.* != ssa.NONE) {
                if (aux.* >= devirt_sites.len) return error.OutOfStep;
                aux.* = devirt_sites[aux.*];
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
