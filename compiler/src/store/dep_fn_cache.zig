//! Record order is the internal symbol table. Calls and pointers index
//! records, constants index local rodata. Global offsets retain producer ABI.
//! Use scratch arenas. Registry borrows must not outlive the mapping.
const std = @import("std");
const jit = @import("jit_image.zig");
const summary = @import("fn_summary.zig");
const types = @import("../codegen/aarch64/types.zig");
const enc = @import("../codegen/aarch64/enc.zig");
const Io = std.Io;
const Allocator = std.mem.Allocator;
const Hash = summary.FnValId;
const Bytes = []const u8;
const magic = "BZFN01";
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
    fn validate(rec: *const Record, c: Config, count: usize) !void {
        const e = &rec.entry;
        if (rec.path.len == 0 or rec.alignment == 0 or rec.alignment > 4096 or !std.math.isPowerOfTwo(rec.alignment)) return error.Corrupt;
        if (e.words.len == 0 or e.opt_tier != c.opt_tier or !std.mem.eql(u8, e.target_tag, c.target) or !std.mem.eql(u8, &e.compiled_key, &c.key(rec.path, rec.mono))) return error.Corrupt;
        for (e.calls) |p| if (p.callee >= count) return error.Corrupt;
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
        if (records.len == 0 or c.opt_tier > 1 or c.target.len == 0) return error.InvalidPack;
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
        const bytes = try jit.Store.verify(map.memory, c.dep_valid) orelse return error.Corrupt;
        var reader = Io.Reader.fixed(bytes);
        const r = &reader;
        if (!std.mem.eql(u8, try r.take(magic.len), magic)) return error.Corrupt;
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
            _ = try r.take(padding(r.seek, tag));
            const e = try jit.readMappedFn(a, r);
            v.* = .{ .index = @intCast(i), .record = .{ .path = path, .mono = mono, .alignment = alignment, .rodata = data, .entry = e } };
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
            for (e.global_patches) |gp| try out.global_patches.append(a, .{ .word_idx = base + gp.word_idx, .rd = gp.rd, .offset = gp.offset });
        }
        return out;
    }
    fn address(words: []u32, at: u32, rd: u5, target: usize) !void {
        const pages = @as(i64, @intCast(target >> 12)) - (at >> 10);
        words[at] = enc.adrp(rd, std.math.cast(i21, pages) orelse return error.AdrOutOfRange);
        words[at + 1] = enc.addImm(rd, rd, @truncate(target), false);
    }
};
