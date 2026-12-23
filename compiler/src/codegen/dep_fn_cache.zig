//! Spliceable packs index records. Native callers use the current module
//! for relocation. Constants index local rodata, globals retain producer ABI.
//! Use scratch arenas. Registry borrows must not outlive the mapping.
const std = @import("std");
const general = @import("../fast/general.zig").general;
const pool = @import("../fast/work_pool.zig");
const jit = @import("jit_image.zig");
const summary = @import("fn_summary.zig");
const types = @import("aarch64/types.zig");
const enc = @import("aarch64/enc.zig");
const Io = std.Io;
const Allocator = std.mem.Allocator;
const Hash = summary.FnValId;
const Bytes = []const u8;
const Frame = @import("unwind_tables.zig").Frame;
const magic = "BZFN02";
const limit = 512 << 20;
pub const Config = struct {
    dep_valid: Hash,
    target: Bytes = jit.target_tag,
    opt_tier: u8 = 1,
    pub fn key(c: Config, path: Bytes, mono: Hash) Hash {
        return summary.depKey(c.dep_valid, path, mono, c.target, c.opt_tier);
    }
};

pub const Record = struct {
    path: Bytes,
    mono: Hash,
    entry: jit.FnEntry,
    rodata: Bytes = &.{},
    alignment: u32 = 16,
    /// Native callers retain module FnIds bound by fn_valid, never pack indices.
    native_frame: ?*const Frame = null,
    fn validate(rec: *const Record, c: Config, count: usize) !void {
        const e = &rec.entry;
        if (rec.path.len == 0 or rec.alignment == 0 or rec.alignment > 4096 or !std.math.isPowerOfTwo(rec.alignment)) return error.Corrupt;
        if (e.words.len == 0 or e.opt_tier != c.opt_tier or !std.mem.eql(u8, e.target_tag, c.target) or !std.mem.eql(u8, &e.compiled_key, &c.key(rec.path, rec.mono))) return error.Corrupt;
        if (rec.native_frame) |frame| {
            if (frame.base != 29 or frame.size > e.frame_size or frame.len < 2 or frame.len > frame.saved.len or e.calls.len == 0) return error.Corrupt;
            for (frame.saved[0..frame.len]) |saved| {
                if (saved.reg >= 32 or saved.below > frame.size or saved.below % 8 != 0) return error.Corrupt;
            }
            for (e.calls, 0..) |p, i| {
                if (p.word_idx >= e.words.len or e.words[p.word_idx] != enc.NOP or (i != 0 and p.word_idx <= e.calls[i - 1].word_idx)) return error.Corrupt;
            }
        } else for (e.calls) |p| if (p.callee >= count) return error.Corrupt;
        for (e.pointers) |p| if (p.target_fn >= count) return error.Corrupt;
        for (e.constants) |p| if (p.rodata_offset >= rec.rodata.len) return error.Corrupt;
    }
};

const Row = struct { record: Record, index: u32 };

/// Only a successfully verified pack issues handles. The index identifies
/// the entry point in the spliced image, independent of lowering FnIds.
pub const Verified = opaque {
    fn row(v: *const Verified) *const Row {
        return @ptrCast(@alignCast(v));
    }
    pub fn entry(v: *const Verified) jit.FnEntry {
        return v.row().record.entry;
    }
    pub fn index(v: *const Verified) u32 {
        return v.row().index;
    }
};

pub fn filename(valid: Hash) [73]u8 {
    return std.fmt.bytesToHex(valid, .lower) ++ ".bzfnpack".*;
}
pub fn openDir(io: Io, home: Bytes) !Io.Dir {
    const parent = try Io.Dir.openDirAbsolute(io, home, .{});
    defer parent.close(io);
    return parent.createDirPathOpen(io, ".blaze/store/registry/fn", .{});
}
fn padding(offset: usize, target: Bytes) usize {
    return (0 -% (offset + jit.wordOffset(target))) & 3;
}
const put = jit.put;
const get = jit.get;

pub const Store = struct {
    io: Io,
    dir: Io.Dir,
    pub fn save(s: Store, a: Allocator, c: Config, records: []const Record) !void {
        if (records.len == 0 or c.opt_tier > 2 or c.target.len == 0) return error.InvalidPack;
        var buf = Io.Writer.Allocating.init(a);
        defer buf.deinit();
        const w = &buf.writer;
        try w.writeAll(magic);
        try w.writeByte(c.opt_tier);
        try put(w, c.target.len);
        try w.writeAll(c.target);
        try put(w, records.len);
        var keys: std.AutoHashMapUnmanaged(Hash, void) = .empty;
        defer keys.deinit(a);
        for (records) |*rec| {
            try rec.validate(c, records.len);
            if ((try keys.getOrPut(a, rec.entry.compiled_key)).found_existing) return error.DuplicateFunction;
            try put(w, rec.path.len);
            try w.writeAll(rec.path);
            try w.writeAll(&rec.mono);
            try put(w, rec.alignment);
            try put(w, rec.rodata.len);
            try w.writeAll(rec.rodata);
            if (rec.native_frame) |frame| {
                try w.writeByte(frame.len);
                try w.writeByte(frame.base);
                try put(w, frame.size);
                for (frame.saved[0..frame.len]) |saved| {
                    try w.writeByte(saved.reg);
                    try put(w, saved.below);
                }
            } else try w.writeByte(0);
            try w.splatByteAll(0, padding(w.end, c.target));
            try jit.writeFn(w, rec.entry);
            if (w.end > limit - 64) return error.ImageTooLarge;
        }
        const disk: jit.Store = .{ .io = s.io, .dir = s.dir };
        try disk.save(&filename(c.dep_valid), c.dep_valid, buf.written());
    }
    pub fn load(s: Store, a: Allocator, c: Config) !?Pack {
        const f = s.dir.openFile(s.io, &filename(c.dep_valid), .{}) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        errdefer f.close(s.io);
        const size = try f.length(s.io);
        if (size < 64 or size > limit) return error.Corrupt;
        var map = try f.createMemoryMap(s.io, .{ .len = size, .protection = .{ .read = true, .write = false } });
        errdefer map.destroy(s.io);
        const bytes = jit.Store.verify(map.memory, c.dep_valid) catch |err| switch (err) {
            error.KeyMismatch, error.Corrupt => return error.Corrupt,
        };
        var reader = Io.Reader.fixed(bytes);
        const r = &reader;
        const version = try r.take(magic.len);
        if (std.mem.eql(u8, version, "BZFN01")) {
            map.destroy(s.io);
            f.close(s.io);
            return null;
        }
        if (!std.mem.eql(u8, version, magic)) return error.Corrupt;
        const tier = try r.takeByte();
        const tag = try r.take(try get(r));
        if (tier != c.opt_tier or !std.mem.eql(u8, tag, c.target)) {
            map.destroy(s.io);
            f.close(s.io);
            return null;
        }
        const count = try get(r);
        if (count == 0 or count > r.bufferedLen() / (32 + jit.wordOffset(tag))) return error.Corrupt;
        var pack: Pack = .{ .map = map, .io = s.io, .config = .{ .target = tag, .dep_valid = c.dep_valid, .opt_tier = tier }, .rows = try a.alloc(Row, count) };
        try pack.keys.ensureTotalCapacity(a, count);
        for (pack.rows, 0..) |*v, i| {
            const path = try r.take(try get(r));
            const mono = (try r.takeArray(32)).*;
            const alignment = try get(r);
            const data = try r.take(try get(r));
            const len = try r.takeByte();
            const frame: ?*const Frame = if (len == 0) null else blk: {
                const value = try a.create(Frame);
                value.* = .{ .base = try r.takeByte(), .size = try get(r), .len = len };
                if (len > value.saved.len) return error.Corrupt;
                for (value.saved[0..len]) |*slot_save| slot_save.* = .{ .reg = try r.takeByte(), .below = try get(r) };
                break :blk value;
            };
            _ = try r.take(padding(r.seek, tag));
            const e = try jit.readMappedFn(a, r);
            v.* = .{ .index = @intCast(i), .record = .{ .path = path, .mono = mono, .alignment = alignment, .rodata = data, .native_frame = frame, .entry = e } };
            try v.record.validate(c, count);
            const slot = pack.keys.getOrPutAssumeCapacity(e.compiled_key);
            if (slot.found_existing) return error.Corrupt;
            slot.value_ptr.* = v.index;
        }
        if (r.bufferedLen() != 0) return error.Corrupt;
        return pack;
    }
};

pub const Pack = struct {
    io: Io,
    map: Io.File.MemoryMap,
    config: Config,
    rows: []Row,
    keys: std.AutoHashMapUnmanaged(Hash, u32) = .empty,
    pub fn deinit(p: *Pack) void {
        const f = p.map.file;
        p.map.destroy(p.io);
        f.close(p.io);
        p.* = undefined;
    }
    pub fn lookup(p: *const Pack, path: Bytes, mono: Hash) ?*const Verified {
        return @ptrCast(&p.rows[p.keys.get(p.config.key(path, mono)) orelse return null]);
    }
    /// Copy once into a page-relative image. Process globals and external
    /// addresses remain relocations for the normal loader.
    pub fn splice(p: *const Pack, a: Allocator) !types.CompiledModule {
        var out: types.CompiledModule = .{};
        errdefer out.deinit(a);
        try out.fn_byte_offsets.ensureTotalCapacity(a, p.rows.len);
        try out.fn_frame_sizes.ensureTotalCapacity(a, p.rows.len);
        var code: usize = 0;
        var alignment: usize = 4;
        for (p.rows) |*v| {
            if (v.record.native_frame != null) return error.NeedsModule;
            const e = &v.record.entry;
            out.fn_byte_offsets.appendAssumeCapacity(@intCast(code));
            out.fn_frame_sizes.appendAssumeCapacity(e.frame_size);
            code += e.words.len * 4;
            if (v.record.rodata.len != 0) alignment = @max(alignment, v.record.alignment);
        }
        var cursor = std.mem.alignForward(usize, code, alignment);
        out.code_words = @intCast(cursor / 4);
        var end = cursor;
        for (p.rows) |*v| if (v.record.rodata.len != 0) {
            end = std.mem.alignForward(usize, end, v.record.alignment) + v.record.rodata.len;
            if (end > std.math.maxInt(u32)) return error.ImageTooLarge;
        };
        try out.words.resize(a, (end + 3) / 4);
        const words = out.words.items;
        @memset(words[code / 4 .. out.code_words], 0xd503201f);
        @memset(words[out.code_words..], 0);
        const offsets = out.fn_byte_offsets.items;
        for (p.rows, offsets) |*v, offset| {
            const e = &v.record.entry;
            const base = offset / 4;
            @memcpy(words[base..][0..e.words.len], e.words);
            for (e.calls) |call| {
                const at = base + call.word_idx;
                const delta = @as(i64, offsets[call.callee] / 4) - at;
                words[at] = enc.bl(std.math.cast(i26, delta) orelse return error.BranchOutOfRange);
            }
            for (e.pointers) |ptr| try address(words, base + ptr.word_idx, ptr.rd, offsets[ptr.target_fn]);
            const data = v.record.rodata;
            if (data.len != 0) {
                cursor = std.mem.alignForward(usize, cursor, v.record.alignment);
                @memcpy(std.mem.sliceAsBytes(words)[cursor..][0..data.len], data);
                for (e.constants) |rp| try address(words, base + rp.word_idx, rp.rd, cursor + rp.rodata_offset);
                cursor += data.len;
            }
            const first: u32 = @intCast(out.extern_syms.items.len);
            try out.extern_syms.ensureUnusedCapacity(a, e.extern_syms.len);
            for (e.extern_syms) |name| out.extern_syms.appendAssumeCapacity(try a.dupe(u8, name));
            for (e.extern_patches) |ep| try out.extern_patches.append(a, .{ .word_idx = base + ep.word_idx, .rd = ep.rd, .sym_id = first + ep.sym_id });
            for (e.global_patches) |gp| try out.global_patches.append(a, .{ .word_idx = base + gp.word_idx, .rd = gp.rd, .target = gp.target });
        }
        return out;
    }
    fn address(words: []u32, at: u32, rd: u5, target: usize) !void {
        const pages = @as(i64, @intCast(target >> 12)) - (at >> 10);
        words[at] = enc.adrp(rd, std.math.cast(i21, pages) orelse return error.AdrOutOfRange);
        words[at + 1] = enc.addImm(rd, rd, @truncate(target), false);
    }
};

const ssa = @import("../ir/ssa/mod.zig");

/// A build borrows mapped code through the final merge. All metadata lives
/// in the build arena. A shard is shared by every instance of one dependency.
pub const Build = struct {
    const Shard = struct {
        config: Config,
        pack: ?Pack = null,
        scratch: std.heap.ArenaAllocator = .init(general),
        indices: std.ArrayList(usize) = .empty,
        failure: ?anyerror = null,
        records: std.ArrayList(Record) = .empty,
        seen: std.AutoHashMapUnmanaged(Hash, void) = .empty,
    };
    const Candidate = struct {
        shard: *Shard,
        facts: summary.FnSummary,
        mono: Hash,
    };
    store: Store,
    arena: Allocator,
    compiler: Hash,
    /// Not in the shard key: only system calls depend on it, and no function with one is stored.
    mode: types.CodegenMode,
    /// Read by both the shard key and compileWithDeps, so they cannot differ.
    cpu: types.CpuFeatures,
    tier: u8,
    shards: std.AutoHashMapUnmanaged(Hash, *Shard) = .empty,
    candidates: []?Candidate = &.{},
    hits: []?*const Verified = &.{},
    pending: []bool = &.{},
    count: usize = 0,
    lookup: enum { immediate, batched } = .immediate,

    pub fn deinit(b: *Build) void {
        var it = b.shards.valueIterator();
        while (it.next()) |s| {
            if (s.*.pack) |*p| p.deinit();
            s.*.scratch.deinit();
        }
        b.store.dir.close(b.store.io);
    }

    pub fn prepare(b: *Build, n: usize) !void {
        b.candidates = try b.arena.alloc(?Candidate, n);
        @memset(b.candidates, null);
        b.hits = try b.arena.alloc(?*const Verified, n);
        @memset(b.hits, null);
        b.pending = try b.arena.alloc(bool, n);
        @memset(b.pending, true);
    }

    pub fn consider(b: *Build, dep: Hash, m: *const ssa.Module, i: usize) !void {
        const slot = try b.shards.getOrPut(b.arena, dep);
        if (!slot.found_existing) {
            errdefer _ = b.shards.remove(dep);
            const input = summary.depKey(dep, if (@import("regalloc_check.zig").on) "verified-native-v2" else "native-v2", b.compiler, jit.target_tag, b.tier);
            const cfg = Config{ .dep_valid = summary.compiledKey(input, &.{}, b.cpu, b.tier, jit.target_tag), .opt_tier = b.tier };
            const s = try b.arena.create(Shard);
            s.* = .{ .config = cfg };
            if (b.lookup == .immediate) s.pack = try b.store.load(b.arena, cfg);
            slot.value_ptr.* = s;
        }
        const s = slot.value_ptr.*;
        if (b.lookup == .batched) return s.indices.append(b.arena, i);
        try b.match(s, m, i);
    }

    /// Group functions by dependency before dispatch. Each worker owns a mapping,
    /// its decoding arena and disjoint function indices through the join.
    pub fn matchBatch(b: *Build, module: *const ssa.Module, jobs: u32) !void {
        std.debug.assert(b.lookup == .batched);
        const shards = try b.arena.alloc(*Shard, b.shards.count());
        var it = b.shards.valueIterator();
        for (shards) |*s| s.* = it.next().?.*;
        if (shards.len == 0) return;

        const Batch = struct {
            cache: *Build,
            module: *const ssa.Module,
            tasks: []*Shard,

            fn heavier(_: void, a: *Shard, c: *Shard) bool {
                return a.indices.items.len > c.indices.items.len;
            }

            fn run(batch: @This(), index: usize, _: *pool.WorkerCtx) void {
                const shard = batch.tasks[index];
                shard.pack = batch.cache.store.load(shard.scratch.allocator(), shard.config) catch |err| {
                    shard.failure = err;
                    return;
                };
                for (shard.indices.items) |i| batch.cache.match(shard, batch.module, i) catch |err| {
                    shard.failure = err;
                    return;
                };
            }
        };
        const lease = try pool.acquirePool(b.store.io, jobs);
        defer lease.release();
        std.mem.sortUnstable(*Shard, shards, {}, Batch.heavier);
        lease.pool.parallelForLpt(shards.len, Batch{ .cache = b, .module = module, .tasks = shards }, Batch.run);
        for (shards) |s| if (s.failure) |err| return err;
    }

    fn match(b: *Build, s: *Shard, m: *const ssa.Module, i: usize) !void {
        const f = &m.functions.items[i];
        if (f.name.len == 0 or f.insts.len == 0 or f.machine != null or b.mode.isSfi()) return;
        // These relocations or exception edges depend on the enclosing program.
        for (f.insts.items(.op)) |op| switch (op) {
            .unwind, .caught, .call_indirect, .syscall, .str_ptr, .global_addr, .extern_addr, .thread_addr, .fn_ptr => return,
            else => {},
        };
        const facts = summary.summarize(m, f, &.{});
        b.candidates[i] = .{ .shard = s, .facts = facts, .mono = facts.fn_valid };
        if (!facts.flags.is_leaf) return; // Caller masks are published after leaf emission.
        const rec = try b.lookupCandidate(i, f.name) orelse return;
        if (rec.native_frame != null or rec.entry.calls.len != 0 or
            rec.entry.summary.clobber_mask != summary.computeArm64ClobberMask(rec.entry.words)) return error.Corrupt;
        b.pending[i] = false;
    }

    fn lookupCandidate(b: *Build, i: usize, name: Bytes) !?*const Record {
        const c = &b.candidates[i].?;
        const pack = if (c.shard.pack) |*p| p else return null;
        const v = pack.lookup(name, c.mono) orelse return null;
        const rec = &v.row().record;
        const e = &rec.entry;
        if (!std.mem.eql(u8, &e.summary.fn_valid, &c.facts.fn_valid) or e.summary.flags.is_leaf != c.facts.flags.is_leaf or
            e.pointers.len + e.constants.len + e.global_patches.len + e.extern_patches.len + e.extern_syms.len != 0) return error.Corrupt;
        b.hits[i] = v;
        return rec;
    }

    /// Use exactly the masks available to allocation, including conservative
    /// masks for recursive or concurrently emitted targets. Workers own disjoint indices.
    pub fn caller(b: *Build, a: Allocator, m: *const ssa.Module, i: usize, masks: []const u32) !?*const Record {
        const c = if (b.candidates[i]) |*candidate| candidate else return null;
        if (c.facts.flags.is_leaf) return null;
        const f = &m.functions.items[i];
        const ops = f.insts.items(.op);
        const hashes = try a.alloc(Hash, std.mem.countScalar(ssa.Op, ops, .call));
        var n: usize = 0;
        for (ops, f.insts.items(.aux)) |op, id| {
            if (op != .call) continue;
            if (id >= masks.len) return error.UnsupportedOp;
            hashes[n] = summary.callContract(&m.functions.items[id], masks[id]);
            n += 1;
        }
        c.mono = summary.compiledKey(c.facts.fn_valid, hashes, b.cpu, b.tier, jit.target_tag);
        const rec = try b.lookupCandidate(i, f.name) orelse return null;
        if (rec.native_frame == null or !sameCalls(f, rec.entry.calls)) return error.Corrupt;
        return rec;
    }

    fn sameCalls(f: *const ssa.Function, calls: []const types.CallPatch) bool {
        var n: usize = 0;
        for (f.insts.items(.op), f.insts.items(.aux)) |op, id| {
            if (op != .call) continue;
            if (n == calls.len or calls[n].callee != id) return false;
            n += 1;
        }
        return n == calls.len;
    }

    /// Called before the worker arenas are released.
    pub fn capture(b: *Build, i: usize, f: *const ssa.Function, words: []const u32, frame: u32, mask: u32, calls: []const types.CallPatch, unwind: ?*const Frame) !void {
        const c = b.candidates[i] orelse return;
        if (c.facts.flags.is_leaf != (unwind == null)) return;
        if (unwind != null and !sameCalls(f, calls)) return;
        const s = c.shard;
        const key = s.config.key(f.name, c.mono);
        if (words.len == 0 or (try s.seen.getOrPut(b.arena, key)).found_existing) return;
        var facts = c.facts;
        facts.clobber_mask = mask;
        try s.records.append(b.arena, .{ .path = f.name, .mono = c.mono, .native_frame = unwind, .entry = .{ .compiled_key = key, .summary = facts, .words = words, .calls = calls, .frame_size = frame, .opt_tier = b.tier } });
    }

    pub fn publish(b: *Build) !void {
        var it = b.shards.valueIterator();
        while (it.next()) |ptr| {
            const s = ptr.*;
            if (s.records.items.len == 0) continue;
            if (s.pack) |p| for (p.rows) |row| try s.records.append(b.arena, row.record);
            try b.store.save(b.arena, s.config, s.records.items);
        }
    }
};

test "store.store_tests. BZFN batch keeps identical names in separate dependency shards" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var m: ssa.Module = .{};
    for (0..2) |i| {
        var leaf = try ssa.SsaBuilder.init(a, "same", &.{}, .u64);
        defer leaf.deinit();
        leaf.switchToBlock(try leaf.createBlock());
        try leaf.ret(try leaf.constU64(i));
        _ = try m.addFunction(a, try leaf.finish());
    }
    for (0..2) |pass| {
        var cache: Build = .{
            .mode = .native,
            .cpu = .{},
            .arena = a,
            .compiler = @splat(1),
            .tier = 0,
            .lookup = .batched,
            .store = .{ .io = t.io, .dir = try dir.dir.openDir(t.io, ".", .{}) },
        };
        defer cache.deinit();
        try cache.prepare(2);
        for (0..2) |i| try cache.consider(@splat(@intCast(i)), &m, i);
        try cache.matchBatch(&m, 2);
        for (0..2) |i| {
            try t.expectEqual(pass == 0, cache.pending[i]);
            if (pass == 0) {
                try cache.capture(i, &m.functions.items[i], &.{0xd65f03c0}, 0, 0, &.{}, null);
            } else {
                const hit = cache.hits[i] orelse return error.MissingHit;
                try t.expectEqual(summary.summarize(&m, &m.functions.items[i], &.{}).fn_valid, hit.entry().summary.fn_valid);
            }
        }
        try cache.publish();
    }
}
