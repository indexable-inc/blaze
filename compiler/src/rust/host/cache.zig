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
pub fn fileHash(io: std.Io, dir: Dir, path: S) !Digest {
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
    program: ?host.Program = null,
};

const Transcript = @import("records.zig").Transcript;
const Record = struct { result: host.Output, generated: Digest };
pub const Cache = struct {
    arena: A,
    runner: host.Runner,
    store: ?Dir = null,
    records: std.AutoHashMapUnmanaged(Digest, Record) = .empty,
    executions: usize = 0,

    /// Only read stored transcripts. Never start a guest.
    replay: bool = false,
    /// Granted files and trees cannot change while this cache lives, so each
    /// is hashed once. Output directories are checked on every use.
    immutable: bool = false,
    hashes: std.StringHashMapUnmanaged(Digest) = .empty,

    /// What expands the macro crates of a script, as part of their identity.
    tools: S = "",
    batches: std.AutoHashMapUnmanaged(Digest, host.batch.Response) = .empty,

    pub fn hashed(self: *Cache, a: A, path: S, kind: enum { file, tree }) !Digest {
        if (self.immutable) if (self.hashes.get(path)) |digest| return digest;
        const digest = switch (kind) {
            .file => try fileHash(self.runner.io, Dir.cwd(), path),
            .tree => try snapshot(a, self.runner.io, path),
        };
        if (self.immutable) try self.hashes.put(self.arena, try self.arena.dupe(u8, path), digest);
        return digest;
    }

    fn inputs(self: *Cache, a: A, library: S, source: S, out: S, env: []const Env, pin: ?Digest) !Digest {
        var h = Hash.init(.{});
        for ([_]S{ self.runner.worker, library }) |path| {
            add(&h, path);
            add(&h, &try self.hashed(a, path, .file));
        }
        if (self.runner.program) |program| {
            add(&h, "program");
            for ([_]?S{ program.rustc, program.library }) |grant| if (grant) |path| {
                add(&h, path);
                add(&h, &try self.hashed(a, path, .file));
            };
        }
        add(&h, source);
        add(&h, &try self.hashed(a, source, .tree));
        var count: [8]u8 = undefined;
        std.mem.writeInt(u64, &count, self.runner.reads.len, .little);
        add(&h, &count);
        for (self.runner.reads) |path| {
            add(&h, path);
            add(&h, &try self.hashed(a, path, .tree));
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
        const program = self.runner.program;
        defer {
            self.runner.reads = previous;
            self.runner.program = program;
        }
        self.runner.reads = image.reads;
        self.runner.program = image.program;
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
            if (self.replay) return error.MissingHostTranscript;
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
        const Given = struct {
            images: []const ?Image,
            pub fn image(given: @This(), _: []const Unit, index: usize, _: []const Digest, _: []const ?host.Output) !?Image {
                return given.images[index] orelse error.MissingBuildScriptImage;
            }
            pub fn refused(_: @This(), _: usize, err: anyerror) !void {
                return err;
            }
        };
        for (units, images) |unit, image| {
            if (image != null and unit.target.kind != .build) return error.UnexpectedHostImage;
        }
        return self.collect(a, compiler, units, targets, Given{ .images = images });
    }

    /// Like execute, for a supply that can only name a script's image once its
    /// key is known. It gets the keys up to and including the script's. `supply.refused` decides whether a failed script ends the
    /// run. When it returns, that script and everything that needs its output
    /// stay null.
    pub fn collect(self: *Cache, a: A, compiler: Digest, units: []const Unit, targets: []const bool, supply: anytype) ![]const ?host.Output {
        const need = try required(a, units, targets);
        const outputs = try a.alloc(?host.Output, units.len);
        const metadata = try a.alloc(?[]const Env, units.len);
        @memset(outputs, null);
        @memset(metadata, null);
        var planner = host.modules.Planner{ .a = a, .io = self.runner.io, .compiler = compiler, .cache = self };
        const ids = try a.alloc(Digest, units.len);
        const ready = try a.alloc(bool, units.len);
        @memset(ready, false);
        for (units, 0..) |unit, index| {
            if (!need[index]) continue;
            const completed = if (unit.build_script) |id| blk: {
                if (id >= index) return error.InvalidBuildOrder;
                break :blk (outputs[id] orelse continue).digest;
            } else null;
            for (unit.dependencies) |dep| {
                if (!ready[dep.unit]) break;
            } else {
                ids[index] = try planner.next(unit, ids[0..index], completed);
                ready[index] = true;
            }
            if (!ready[index] or unit.target.kind != .build) continue;
            for (unit.metadata_sources) |src| {
                if (outputs[src.script] == null) break;
            } else {
                const result = self.supplied(a, units, index, ids[0 .. index + 1], outputs, metadata, supply) catch |err| {
                    if (err == error.OutOfMemory) return error.OutOfMemory;
                    try supply.refused(index, err);
                    continue;
                } orelse continue;
                outputs[index] = result;
                metadata[index] = try result.metadata(a);
            }
        }
        return outputs;
    }

    fn supplied(self: *Cache, a: A, units: []const Unit, index: usize, keys: []const Digest, outputs: []const ?host.Output, metadata: []const ?[]const Env, supply: anytype) !?host.Output {
        const unit = units[index];
        const image = try supply.image(units, index, keys, outputs) orelse return null;
        if (!std.mem.eql(u8, &keys[index], &image.module_id)) return error.StaleHostModule;
        if (!std.mem.eql(u8, unit.package.dir, image.source)) return error.ManifestGrantMismatch;
        return try self.script(image, try @import("environment.zig").ofScript(a, unit, image.runtime, metadata[0..index]));
    }
};
