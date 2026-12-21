//! Certificate objects are immutable. Each index independently selects the last
//! published object for its key. Interrupted publication can leave an orphan or
//! an older selector, never an index pointing to a partially written object.
const std = @import("std");
const hash = @import("extents.zig").hash;
const Id = [32]u8;

/// Borrowed handle for the store's certs directory.
pub const Dir = struct { io: std.Io, dir: std.Io.Dir };

pub const CertRecord = struct {
    spec_valid: Id,
    model_valid: Id,
    bundle_valid: Id,
    proof_valid: Id,
    isa: u8,
    code_bytes: u32,
    fn_count: u16,

    // Versioned, padding-free little-endian object. Never hash native layout.
    const Wire = [140]u8;
    fn encode(r: CertRecord) Wire {
        var bytes: Wire = undefined;
        bytes[0..5].* = "BZCR1".*;
        bytes[5..37].* = r.spec_valid;
        bytes[37..69].* = r.model_valid;
        bytes[69..101].* = r.bundle_valid;
        bytes[101..133].* = r.proof_valid;
        bytes[133] = r.isa;
        std.mem.writeInt(u32, bytes[134..138], r.code_bytes, .little);
        std.mem.writeInt(u16, bytes[138..140], r.fn_count, .little);
        return bytes;
    }

    fn decode(bytes: *const Wire) !CertRecord {
        if (!std.mem.eql(u8, bytes[0..5], "BZCR1")) return error.Corrupt;
        return .{
            .spec_valid = bytes[5..37].*,
            .model_valid = bytes[37..69].*,
            .bundle_valid = bytes[69..101].*,
            .proof_valid = bytes[101..133].*,
            .isa = bytes[133],
            .code_bytes = std.mem.readInt(u32, bytes[134..138], .little),
            .fn_count = std.mem.readInt(u16, bytes[138..140], .little),
        };
    }
};

pub fn canSwapZeroRecheck(old: CertRecord, new: CertRecord) bool {
    return std.mem.eql(u8, &old.spec_valid, &new.spec_valid) and !std.mem.allEqual(u8, &new.proof_valid, 0);
}

fn readExact(dir: Dir, path: []const u8, comptime n: usize) ![n]u8 {
    var buf: [n + 1]u8 = undefined;
    const data = try dir.dir.readFile(dir.io, path, &buf);
    if (data.len != n) return error.Corrupt;
    return buf[0..n].*;
}

fn publish(dir: Dir, path: []const u8, bytes: []const u8, comptime replace: bool) !void {
    var tmp = try dir.dir.createFileAtomic(dir.io, path, .{ .replace = replace });
    defer tmp.deinit(dir.io);
    try tmp.file.writeStreamingAll(dir.io, bytes);
    try tmp.file.sync(dir.io);
    if (replace) return tmp.replace(dir.io);
    tmp.link(dir.io) catch |err| switch (err) {
        error.PathAlreadyExists => {
            const existing = try readExact(dir, path, @sizeOf(CertRecord.Wire));
            if (!std.mem.eql(u8, &existing, bytes)) return error.ValIdCollision;
        },
        else => return err,
    };
}

const Index = enum {
    model,
    spec,

    fn path(comptime index: Index, key: Id) [@tagName(index).len + 65]u8 {
        return (@tagName(index) ++ "-").* ++ std.fmt.bytesToHex(key, .lower);
    }

    fn get(comptime index: Index, dir: Dir, key: Id) !?CertRecord {
        const id = readExact(dir, &index.path(key), 32) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        const bytes = try readExact(dir, &std.fmt.bytesToHex(id, .lower), @sizeOf(CertRecord.Wire));
        if (!std.mem.eql(u8, &hash(&bytes), &id)) return error.Corrupt;
        const rec = try CertRecord.decode(&bytes);
        if (!std.mem.eql(u8, &@field(rec, @tagName(index) ++ "_valid"), &key)) return error.Corrupt;
        return rec;
    }
};

pub fn put(dir: Dir, rec: CertRecord) !void {
    const bytes = rec.encode();
    const id = hash(&bytes);
    try publish(dir, &std.fmt.bytesToHex(id, .lower), &bytes, false);
    try publish(dir, &Index.model.path(rec.model_valid), &id, true);
    try publish(dir, &Index.spec.path(rec.spec_valid), &id, true);
}

pub fn getByModel(dir: Dir, model_valid: Id) !?CertRecord {
    return Index.model.get(dir, model_valid);
}

pub fn getBySpec(dir: Dir, spec_valid: Id) !?CertRecord {
    return Index.spec.get(dir, spec_valid);
}

const t = std.testing;
const example: CertRecord = .{
    .spec_valid = @splat(1),
    .model_valid = @splat(2),
    .bundle_valid = @splat(3),
    .proof_valid = @splat(4),
    .isa = 1,
    .code_bytes = 0x12345678,
    .fn_count = 0xabcd,
};

test "certificate indices persist and publish independent implementations" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir: Dir = .{ .dir = tmp.dir, .io = t.io };
    try t.expectEqual(null, try getByModel(dir, example.model_valid));
    try put(dir, example);
    try put(dir, example);
    try t.expectEqualDeep(example, (try getBySpec(dir, example.spec_valid)).?);
    var next = example;
    next.model_valid[31] += 1;
    next.isa = 2;
    next.bundle_valid[0] += 1;
    try put(dir, next);
    try t.expectEqualDeep(example, (try getByModel(dir, example.model_valid)).?);
    try t.expectEqualDeep(next, (try getByModel(dir, next.model_valid)).?);
    try t.expectEqualDeep(next, (try getBySpec(dir, example.spec_valid)).?);
}

test "certificate rejects redirected indices, truncation, tampering and object collisions" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir: Dir = .{ .dir = tmp.dir, .io = t.io };
    try put(dir, example);
    var bytes = example.encode();
    const id = hash(&bytes);
    const wrong: Id = @splat(0);
    try publish(dir, &Index.spec.path(wrong), &id, true);
    try t.expectError(error.Corrupt, getBySpec(dir, wrong));
    const name = std.fmt.bytesToHex(id, .lower);
    bytes[101] ^= 1;
    try publish(dir, &name, &bytes, true);
    try t.expectError(error.Corrupt, getByModel(dir, example.model_valid));
    try t.expectError(error.ValIdCollision, put(dir, example));
    try publish(dir, &name, bytes[0..139], true);
    try t.expectError(error.Corrupt, getBySpec(dir, example.spec_valid));
}

test "certificate swap requires identical spec and a proof on the replacement" {
    var old = example;
    old.proof_valid = @splat(0);
    var next = old;
    next.model_valid[0] ^= 1;
    try t.expect(!canSwapZeroRecheck(old, next));
    next.proof_valid[31] = 1;
    try t.expect(canSwapZeroRecheck(old, next));
    next.spec_valid[31] ^= 1;
    try t.expect(!canSwapZeroRecheck(old, next));
}
