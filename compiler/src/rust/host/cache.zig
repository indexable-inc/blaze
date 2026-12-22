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
/// Names what a script or a macro can read below `path`. What it made itself holds no link.
pub fn snapshot(a: A, io: std.Io, path: S, of: enum { package, made }) !Digest {
    var dir = try Dir.cwd().openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    var entries: std.ArrayList(Entry) = .empty;
    // Cargo's outputs and ours change with every build. Cargo marks the directory so that tools leave it out.
    const built = of == .package and if (dir.access(io, "target/CACHEDIR.TAG", .{})) |_| true else |err| switch (err) {
        error.FileNotFound => false,
        else => return err,
    };
    while (try walk.next(io)) |item| {
        if (built and item.kind == .directory and std.mem.eql(u8, item.path, "target")) {
            walk.leave(io);
            continue;
        }
        if (entries.items.len >= 1 << 20) return error.HostTreeTooLarge;
        try entries.append(a, .{
            .path = try a.dupe(u8, item.path),
            .digest = switch (item.kind) {
                .file => try fileHash(io, dir, item.path),
                .directory => null,
                // A script can follow it only to what is hashed here or as another grant.
                .sym_link => blk: {
                    if (of == .made) return error.UnsupportedHostFile;
                    var buffer: [std.fs.max_path_bytes]u8 = undefined;
                    var h = Hash.init(.{});
                    add(&h, "link");
                    add(&h, buffer[0..try dir.readLink(io, item.path, &buffer)]);
                    break :blk finish(&h);
                },
                else => return error.UnsupportedHostFile,
            },
        });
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
    /// Where the script runs and is recorded when it is not the cache's own place.
    place: ?struct { worker: S, records: Dir, probes: Dir } = null,
};

/// Identifies an output by what the script said and wrote, never by the tools
/// that ran it. Crates above it would otherwise get new ids, and be compiled
/// again, with each build of the worker or the probe. The directory's name
/// follows the tools too, so it counts only as a place.
fn said(stdout: S, out: S, generated: *const Digest) Digest {
    var h = Hash.init(.{});
    var parts = std.mem.splitSequence(u8, stdout, out);
    while (parts.next()) |part| add(&h, part);
    add(&h, generated);
    return finish(&h);
}

test "rust.host an output is the same whichever tools ran the script" {
    const t = std.testing;
    const tree: Digest = @splat(1);
    const first = said("cargo:root=/h/out-1/x\n", "/h/out-1", &tree);
    try t.expectEqual(first, said("cargo:root=/h/out-2/x\n", "/h/out-2", &tree));
    try t.expect(!std.mem.eql(u8, &first, &said("cargo:root=/h/out-1/y\n", "/h/out-1", &tree)));
    try t.expect(!std.mem.eql(u8, &first, &said("cargo:root=/h/out-1/x\n", "/h/out-1", &@splat(2))));
}

test "rust.host a build does not change what a package is, and its files and links do" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{ .iterate = true });
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "target");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target/kept", .data = "1" });
    const first = try snapshot(a, t.io, base, .package);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target/kept", .data = "2" });
    const other = try snapshot(a, t.io, base, .package);
    try t.expect(!std.mem.eql(u8, &first, &other)); // nothing says that it was built
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target/CACHEDIR.TAG", .data = "" });
    const marked = try snapshot(a, t.io, base, .package);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "target/kept", .data = "3" });
    try t.expectEqual(marked, try snapshot(a, t.io, base, .package));
    try tmp.dir.symLink(t.io, "a", "link", .{});
    const linked = try snapshot(a, t.io, base, .package);
    try t.expect(!std.mem.eql(u8, &marked, &linked));
    try tmp.dir.deleteFile(t.io, "link");
    try tmp.dir.symLink(t.io, "b", "link", .{});
    try t.expect(!std.mem.eql(u8, &linked, &try snapshot(a, t.io, base, .package)));
    try t.expectError(error.UnsupportedHostFile, snapshot(a, t.io, base, .made));
}

const Transcript = @import("records.zig").Transcript;
/// Raise it when `Cache.inputs`, `said` or `Store.image` puts other parts into a key.
pub const version = "script-v3";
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

    /// Names what expands the macros that a script calls.
    macros: S = "",

    pub fn hashed(self: *Cache, a: A, path: S, kind: enum { file, tree }) !Digest {
        if (self.immutable) if (self.hashes.get(path)) |digest| return digest;
        const digest = switch (kind) {
            .file => try fileHash(self.runner.io, Dir.cwd(), path),
            .tree => try snapshot(a, self.runner.io, path, .package),
        };
        if (self.immutable) try self.hashes.put(self.arena, try self.arena.dupe(u8, path), digest);
        return digest;
    }

    fn inputs(self: *Cache, a: A, library: S, source: S, out: S, env: []const Env) !Digest {
        var h = Hash.init(.{});
        for ([_]S{ self.runner.worker, library }) |path| {
            add(&h, path);
            add(&h, &try self.hashed(a, path, .file));
        }
        if (self.runner.program) |program| {
            add(&h, "program");
            if (program.library) |path| {
                add(&h, path);
                add(&h, &try self.hashed(a, path, .file));
            }
            if (program.tools) |tools| for ([_]S{ tools.zig, tools.shims, &tools.digest }) |part| add(&h, part);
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
        for (env) |v| {
            add(&h, v.name);
            add(&h, v.value);
        }
        return finish(&h);
    }

    fn script(self: *Cache, image: Image, env: []const Env) !host.Output {
        var tmp = std.heap.ArenaAllocator.init(self.arena);
        defer tmp.deinit();
        const a = tmp.allocator();
        const io = self.runner.io;
        const out = image.runtime.out_dir;
        // Grants are per script. The next package must not inherit this one's roots.
        const previous = self.runner.reads;
        const runner = self.runner;
        const store = self.store;
        defer {
            self.runner.reads = previous;
            self.runner.program = runner.program;
            self.runner.worker = runner.worker;
            self.runner.probes = runner.probes;
            self.store = store;
        }
        if (image.place) |place| {
            self.runner.worker = place.worker;
            self.store = place.records;
            if (self.runner.probes) |*probes| probes.dir = place.probes;
        }
        self.runner.reads = image.reads;
        self.runner.program = image.program;
        var identity = Hash.init(.{});
        add(&identity, version);
        add(&identity, &image.module_id);
        add(&identity, &try self.inputs(a, image.library, image.source, out, env));
        const key = finish(&identity);
        if (self.records.get(key)) |record| {
            const generated = try snapshot(a, io, out, .made);
            if (!std.mem.eql(u8, &generated, &record.generated)) return error.ChangedHostOutput;
            return record.result;
        }
        const saved = if (self.store) |dir| try self.still(a, dir, key, out) else null;
        var result = if (saved) |entry| try self.runner.parse(self.arena, out, entry.stdout, entry.stderr) else blk: {
            if (self.replay) return error.MissingHostTranscript;
            var root = try Dir.cwd().openDir(io, out, .{ .iterate = true, .follow_symlinks = false });
            defer root.close(io);
            var it = root.iterate();
            // A run that was stopped left these, and no record tells what they are.
            while (try it.next(io)) |left| try root.deleteTree(io, left.name);
            self.executions += 1;
            break :blk try self.runner.run(self.arena, image.library, image.source, out, env);
        };
        result.out_dir = try self.arena.dupe(u8, out);
        const generated = try snapshot(a, io, out, .made);
        if (saved) |entry| {
            if (!std.mem.eql(u8, &generated, &entry.generated)) return error.ChangedHostOutput;
        } else if (self.store) |dir| {
            // Before the transcript, which counts only with them.
            const asked = try questions(a, key);
            if (self.runner.asked.len == 0) dir.deleteFile(io, asked) catch |err| {
                if (err != error.FileNotFound) return err;
            } else try dir.writeFile(io, .{ .sub_path = asked, .data = std.mem.sliceAsBytes(self.runner.asked) });
            const transcript = Transcript{ .generated = generated, .stdout = result.stdout, .stderr = result.stderr };
            try transcript.publish(dir, io, key);
        }
        result.digest = said(result.stdout, out, &generated);
        try self.records.put(self.arena, key, .{ .result = result, .generated = generated });
        return result;
    }

    fn questions(a: A, key: Digest) !S {
        return std.mem.concat(a, u8, &.{ &std.fmt.bytesToHex(key, .lower), ".asked" });
    }

    /// The stored run, if `rustc` would answer all that it asked as it did then. Else `out` is emptied for another.
    fn still(self: *Cache, a: A, dir: Dir, key: Digest, out: S) !?Transcript {
        const io = self.runner.io;
        const found = try Transcript.load(self.arena, dir, io, key) orelse return null;
        // A reader takes what the last run left.
        if (self.replay) return found;
        const text = dir.readFileAlloc(io, try questions(a, key), a, .limited(1 << 20)) catch |err| switch (err) {
            error.FileNotFound => return found,
            else => return err,
        };
        if (text.len % @sizeOf(host.probes.Asked) != 0) return error.CorruptProbeRecord;
        if (self.runner.probes) |probes| if (try probes.same(a, @ptrCast(text))) return found;
        try Dir.cwd().deleteTree(io, out);
        try Dir.cwd().createDirPath(io, out);
        return null;
    }

    /// By unit. A macro crate has an identity once the scripts it needs ran.
    pub const Collected = struct { outputs: []const ?host.Output, macros: []const ?Digest };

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
            // The crates that call a macro crate need its identity. A run over all plans asks for scripts one by one.
            if (targets[index] and (unit.target.kind == .proc_macro or unit.target.kind == .build)) need[index] = true;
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
    pub fn execute(self: *Cache, a: A, units: []const Unit, targets: []const bool, images: []const ?Image) ![]const ?host.Output {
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
        return (try self.collect(a, units, targets, Given{ .images = images })).outputs;
    }

    /// Like execute, for a supply that can only name a script's image once its
    /// key is known. It gets the keys up to and including the script's. `supply.refused` decides whether a failed script ends the
    /// run. When it returns, that script and everything that needs its output
    /// stay null.
    pub fn collect(self: *Cache, a: A, units: []const Unit, targets: []const bool, supply: anytype) !Collected {
        const need = try required(a, units, targets);
        const outputs = try a.alloc(?host.Output, units.len);
        const metadata = try a.alloc(?[]const Env, units.len);
        @memset(outputs, null);
        @memset(metadata, null);
        const macros = try a.alloc(?Digest, units.len);
        @memset(macros, null);
        var planner = host.modules.Planner{ .a = a, .io = self.runner.io, .cache = self };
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
                if (unit.target.kind == .proc_macro) macros[index] = ids[index];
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
        return .{ .outputs = outputs, .macros = macros };
    }

    fn supplied(self: *Cache, a: A, units: []const Unit, index: usize, keys: []const Digest, outputs: []const ?host.Output, metadata: []const ?[]const Env, supply: anytype) !?host.Output {
        const unit = units[index];
        const image = try supply.image(units, index, keys, outputs) orelse return null;
        if (!std.mem.eql(u8, &keys[index], &image.module_id)) return error.StaleHostModule;
        if (!std.mem.eql(u8, unit.package.dir, image.source)) return error.ManifestGrantMismatch;
        var granted = image;
        // It gets these scripts' variables, and they name files that those wrote.
        var reads: std.ArrayList(S) = .empty;
        try reads.appendSlice(a, image.reads);
        for (unit.metadata_sources) |src| {
            const dir = outputs[src.script].?.out_dir;
            for (reads.items) |read| {
                if (std.mem.eql(u8, read, dir)) break;
            } else try reads.append(a, dir);
        }
        granted.reads = reads.items;
        return try self.script(granted, try @import("environment.zig").ofScript(a, unit, image.runtime, metadata[0..index]));
    }
};
