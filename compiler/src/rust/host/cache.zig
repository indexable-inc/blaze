//! Cache lifetime matches the immutable input snapshots and private outputs.
//! A rerun directive cannot narrow the read grant. Hash the entire grant so
//! an omitted rerun line cannot hide an input from the cache.
const std = @import("std");
const host = @import("mod.zig");
const Env = @import("../package/model.zig").Env;
const Unit = @import("../package/units.zig").Unit;
const Runtime = @import("environment.zig").Runtime;
const S = []const u8;
const A = std.mem.Allocator;
const Hash = std.crypto.hash.Blake3;
const Digest = [32]u8;
const Dir = std.Io.Dir;

pub fn add(h: *Hash, bytes: S) void {
    var n: [8]u8 = undefined;
    std.mem.writeInt(u64, &n, bytes.len, .little);
    h.update(&n);
    h.update(bytes);
}
pub fn finish(h: *Hash) Digest {
    var digest: Digest = undefined;
    h.final(&digest);
    return digest;
}
fn fileHash(io: std.Io, dir: Dir, path: S) !Digest {
    const file = try dir.openFile(io, path, .{ .follow_symlinks = false });
    defer file.close(io);
    var h = Hash.init(.{});
    var buf: [32768]u8 = undefined;
    var offset: u64 = 0;
    while (true) {
        const n = try file.readPositional(io, &.{&buf}, offset);
        if (n == 0) break;
        h.update(buf[0..n]);
        offset = try std.math.add(u64, offset, n);
    }
    return finish(&h);
}

const Entry = struct {
    path: S,
    digest: ?Digest,
    fn less(_: void, l: Entry, r: Entry) bool {
        return std.mem.lessThan(u8, l.path, r.path);
    }
};
pub fn snapshot(a: A, io: std.Io, path: S) !Digest {
    var dir = try Dir.cwd().openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    var entries: std.ArrayList(Entry) = .empty;
    while (try walk.next(io)) |item| {
        if (entries.items.len >= 1 << 20) return error.HostTreeTooLarge;
        try entries.append(a, .{ .path = try a.dupe(u8, item.path), .digest = switch (item.kind) {
            .file => try fileHash(io, dir, item.path),
            .directory => null,
            else => return error.UnsupportedHostFile,
        } });
    }
    std.mem.sort(Entry, entries.items, {}, Entry.less);
    var h = Hash.init(.{});
    for (entries.items) |item| {
        add(&h, item.path);
        if (item.digest) |d| add(&h, &d) else add(&h, "");
    }
    return finish(&h);
}

pub const Image = struct {
    module_id: Digest,
    library: S,
    reads: []const S,
    source: S,
    runtime: Runtime,
};

const Transcript = @import("records.zig").Transcript;
const Record = struct { result: host.Output, generated: Digest };
pub const Cache = struct {
    arena: A,
    runner: host.Runner,
    store: ?Dir = null,
    records: std.AutoHashMapUnmanaged(Digest, Record) = .empty,
    executions: usize = 0,

    batches: std.AutoHashMapUnmanaged(Digest, host.batch.Response) = .empty,

    fn inputs(self: *Cache, a: A, library: S, source: S, out: S, env: []const Env, pin: ?Digest) !Digest {
        const io = self.runner.io;
        var h = Hash.init(.{});
        for ([_]S{ self.runner.worker, library }) |path| {
            add(&h, path);
            add(&h, &try fileHash(io, Dir.cwd(), path));
        }
        add(&h, source);
        add(&h, &try snapshot(a, io, source));
        var count: [8]u8 = undefined;
        std.mem.writeInt(u64, &count, self.runner.reads.len, .little);
        add(&h, &count);
        for (self.runner.reads) |path| {
            add(&h, path);
            add(&h, &try snapshot(a, io, path));
        }
        add(&h, out);
        add(&h, if (pin) |id| &id else "");
        for (env) |v| {
            add(&h, v.name);
            add(&h, v.value);
        }
        return finish(&h);
    }

    pub fn expand(self: *Cache, image: S, source: S, out: S, env: []const Env, requests: []const host.batch.Request) !host.batch.Response {
        var tmp = std.heap.ArenaAllocator.init(self.arena);
        defer tmp.deinit();
        const a = tmp.allocator();
        const packet = try host.batch.encode(a, requests, source, out, self.runner.reads, env);
        var h = Hash.init(.{});
        add(&h, &try self.inputs(a, image, source, out, env, null));
        add(&h, "macro-batch-v1");
        add(&h, packet);
        const key = finish(&h);
        if (self.batches.get(key)) |frames| return frames;
        const io = self.runner.io;
        const saved = if (self.store) |dir| try Transcript.load(self.arena, dir, io, key) else null;
        const result = if (saved) |record| blk: {
            const generated = try snapshot(a, io, out);
            if (!std.mem.eql(u8, &generated, &record.generated)) return error.ChangedHostOutput;
            break :blk try host.Runner.response(self.arena, record.stdout, requests);
        } else blk: {
            self.executions += 1;
            const raw = try self.runner.expand(self.arena, image, source, out, env, packet);
            const parsed = try host.Runner.response(self.arena, raw.stdout, requests);
            if (self.store) |dir| {
                const transcript = Transcript{ .generated = try snapshot(a, io, out), .stdout = raw.stdout, .stderr = raw.stderr };
                try transcript.publish(dir, io, key);
            }
            break :blk parsed;
        };
        try self.batches.put(self.arena, key, result);
        return result;
    }

    fn script(self: *Cache, image: Image, env: []const Env) !host.Output {
        var tmp = std.heap.ArenaAllocator.init(self.arena);
        defer tmp.deinit();
        const a = tmp.allocator();
        const io = self.runner.io;
        const out = image.runtime.out_dir;
        // Grants are per script. The next package must not inherit this one's roots.
        const previous = self.runner.reads;
        defer self.runner.reads = previous;
        self.runner.reads = image.reads;
        var identity = Hash.init(.{});
        add(&identity, "script-v1");
        add(&identity, &image.module_id);
        add(&identity, &try self.inputs(a, image.library, image.source, out, env, if (image.runtime.native) |native| native.pin else null));
        const key = finish(&identity);
        if (self.records.get(key)) |record| {
            const generated = try snapshot(a, io, out);
            if (!std.mem.eql(u8, &generated, &record.generated)) return error.ChangedHostOutput;
            return record.result;
        }
        const saved = if (self.store) |dir| try Transcript.load(self.arena, dir, io, key) else null;
        var result = if (saved) |entry| try self.runner.parse(self.arena, out, entry.stdout, entry.stderr) else blk: {
            var root = try Dir.cwd().openDir(io, out, .{ .iterate = true, .follow_symlinks = false });
            defer root.close(io);
            var it = root.iterate();
            if (try it.next(io) != null) return error.ExpectedFreshOutput;
            self.executions += 1;
            break :blk try self.runner.run(self.arena, image.library, image.source, out, env);
        };
        result.out_dir = try self.arena.dupe(u8, out);
        const generated = try snapshot(a, io, out);
        if (saved) |entry| {
            if (!std.mem.eql(u8, &generated, &entry.generated)) return error.ChangedHostOutput;
        } else if (self.store) |dir| {
            const transcript = Transcript{ .generated = generated, .stdout = result.stdout, .stderr = result.stderr };
            try transcript.publish(dir, io, key);
        }
        var h = Hash.init(.{});
        add(&h, &result.digest);
        add(&h, &key);
        add(&h, &generated);
        result.digest = finish(&h);
        try self.records.put(self.arena, key, .{ .result = result, .generated = generated });
        return result;
    }

    /// Script dependencies do not enter the target crate namespace.
    /// Only visit units required to produce the selected targets' build outputs.
    pub fn required(a: A, units: []const Unit, targets: []const bool) ![]bool {
        if (units.len != targets.len) return error.InvalidHostTargetCount;
        const need = try a.alloc(bool, units.len);
        @memset(need, false);
        var index = units.len;
        while (index != 0) {
            index -= 1;
            const unit = units[index];
            if (!need[index] and !targets[index]) continue;
            if (unit.build_script) |id| {
                if (id >= index or units[id].target.kind != .build) return error.InvalidBuildOrder;
                need[id] = true;
            }
            if (!need[index]) continue;
            for (unit.dependencies) |dep| {
                if (dep.unit >= index) return error.InvalidBuildOrder;
                need[dep.unit] = true;
            }
            for (unit.metadata_sources) |src| {
                if (src.script >= index or units[src.script].target.kind != .build) return error.InvalidBuildOrder;
                need[src.script] = true;
            }
        }
        return need;
    }

    /// Images are supplied by unit number. Metadata comes only from earlier
    /// scripts, never from a sibling or an ambient environment variable.
    pub fn execute(self: *Cache, a: A, compiler: Digest, units: []const Unit, targets: []const bool, images: []const ?Image) ![]const ?host.Output {
        if (images.len != units.len) return error.InvalidHostImageCount;
        const need = try required(a, units, targets);
        const outputs = try a.alloc(?host.Output, units.len);
        const metadata = try a.alloc(?[]const Env, units.len);
        @memset(outputs, null);
        @memset(metadata, null);
        var planner = host.modules.Planner{ .a = a, .io = self.runner.io, .compiler = compiler };
        const ids = try a.alloc(Digest, units.len);
        for (units, images, 0..) |unit, maybe, index| {
            if (!need[index]) continue;
            const completed = if (unit.build_script) |id| blk: {
                if (id >= index) return error.InvalidBuildOrder;
                break :blk (outputs[id] orelse return error.MissingBuildScriptOutput).digest;
            } else null;
            ids[index] = try planner.next(unit, ids[0..index], completed);
            if (unit.target.kind != .build) {
                if (maybe != null) return error.UnexpectedHostImage;
                continue;
            }
            const image = maybe orelse return error.MissingBuildScriptImage;
            if (!std.mem.eql(u8, &ids[index], &image.module_id)) return error.StaleHostModule;
            if (!std.mem.eql(u8, unit.package.dir, image.source)) return error.ManifestGrantMismatch;
            const env = try unit.scriptEnvironment(a, image.runtime, metadata[0..index]);
            const result = try self.script(image, env);
            outputs[index] = result;
            metadata[index] = try result.metadata(a);
        }
        return outputs;
    }
};
