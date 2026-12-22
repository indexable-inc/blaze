//! Compiled build scripts on disk, one directory per module id:
//!   HOME/ready-<scheme>           what a reader uses: compiler and tool digests, how many
//!                                 scripts have outputs, library path and outputs digest
//!   HOME/tools-<tools>/{worker,rustc,macros}
//!   HOME/tools-<tools>/bin/       what a script finds by name: `cc`, `ar` and their other names
//!   HOME/tools-<tools>/toolchain  the pinned Zig that answers for them, and its digest
//!   HOME/library-<outputs>/<unit> stdout of each library script
//!   HOME/<module id>/<Compiler.file>
//!   HOME/<module id>/out-<compiler, tools and script environment>/
//!   HOME/records/<transcript key>
//! A reader never compiles or runs anything. Only the holder of HOME/lock writes.
//! Checkouts share HOME. `ready` changes only once the outputs it names exist, and
//! a checkout that makes other keys has another scheme, so neither takes the
//! outputs away from the other.
const std = @import("std");
const host = @import("mod.zig");
const cache = @import("cache.zig");
const macros = @import("macros.zig");
const Unit = @import("../package/units.zig").Unit;
const S = []const u8;
const A = std.mem.Allocator;
const Digest = [32]u8;
const Dir = std.Io.Dir;
const Library = @import("environment.zig").Library;
const join = std.fs.path.join;

fn hex(a: A, digest: Digest) !S {
    return a.dupe(u8, &std.fmt.bytesToHex(digest, .lower));
}

fn exists(io: std.Io, path: S) !bool {
    Dir.cwd().access(io, path, .{}) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
}

/// What made a program. It names the program's file and output directory, and
/// both are in the key of the output, so two compilers never share an answer.
pub const Compiler = union(enum) {
    /// The installed older compiler, which `Store.compiler` names.
    older,
    /// Our own back end, by the digest of everything that changes its code.
    native: Digest,

    fn file(self: Compiler, a: A) !S {
        return switch (self) {
            .older => "program",
            .native => |digest| std.mem.concat(a, u8, &.{ "native-", (try hex(a, digest))[0..16] }),
        };
    }
};

pub const Store = struct {
    io: std.Io,
    home: S,
    compiler: Digest,
    tools: S,
    /// Set for scripts outside the library. A library script runs before the
    /// library can be checked, so its compile probes have no answer.
    library: ?Library = null,
    /// The library that scripts outside it may probe.
    published: ?Library = null,
    /// How many scripts have outputs.
    count: usize = 0,
    /// How many roots, in download order, that run looked at.
    roots: usize = 0,
    /// Set when readers may use scripts that our own back end compiled.
    native: ?Digest = null,

    /// Null when no run of this scheme finished yet.
    pub fn open(a: A, io: std.Io, home: S) !?Store {
        const raw = Dir.cwd().readFileAlloc(io, try join(a, &.{ home, try ready(a) }), a, .limited(8192)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var lines = std.mem.splitScalar(u8, raw, '\n');
        var part: [5]S = undefined;
        for (&part) |*line| line.* = lines.next() orelse return error.CorruptHostStore;
        var compiler: Digest = undefined;
        if (part[0].len != 64 or part[1].len != 64) return error.CorruptHostStore;
        _ = std.fmt.hexToBytes(&compiler, part[0]) catch return error.CorruptHostStore;
        var store = Store{ .io = io, .home = try Dir.cwd().realPathFileAlloc(io, home, a), .compiler = compiler, .tools = part[1] };
        store.count = std.fmt.parseUnsigned(usize, part[2], 10) catch return error.CorruptHostStore;
        if (part[3].len != 0) {
            if (part[4].len != 64 or !std.fs.path.isAbsolute(part[3])) return error.CorruptHostStore;
            store.published = .{ .root = part[3], .outputs = try store.recorded(a, part[4]) };
        }
        // Older checkouts write no such line.
        const native = lines.next() orelse "";
        if (native.len != 0) {
            var digest: Digest = undefined;
            if (native.len != 64) return error.CorruptHostStore;
            _ = std.fmt.hexToBytes(&digest, native) catch return error.CorruptHostStore;
            store.native = digest;
        }
        const roots = lines.next() orelse "";
        if (roots.len != 0) store.roots = std.fmt.parseUnsigned(usize, roots, 10) catch return error.CorruptHostStore;
        return store;
    }

    /// The outputs of the library's scripts, by the digest of what they printed.
    fn recorded(self: Store, a: A, digest: S) !S {
        return join(a, &.{ self.home, try std.mem.concat(a, u8, &.{ "library-", digest }) });
    }

    /// Lets readers use this store from now on. The caller holds HOME/lock.
    pub fn commit(self: Store, a: A) !void {
        const library = self.published orelse Library{ .root = "", .outputs = "" };
        const text = try std.fmt.allocPrint(a, "{s}\n{s}\n{d}\n{s}\n{s}\n{s}\n{d}\n", .{ try hex(a, self.compiler), self.tools, self.count, library.root, if (self.published == null) "" else library.outputs[library.outputs.len - 64 ..], if (self.native) |digest| try hex(a, digest) else "", self.roots });
        try replace(self.io, try join(a, &.{ self.home, try ready(a) }), text);
    }

    pub fn tool(self: Store, a: A, name: S) !S {
        return join(a, &.{ self.home, try std.mem.concat(a, u8, &.{ "tools-", self.tools }), name });
    }

    /// Null for tools that were installed before scripts had a C compiler.
    fn toolchain(self: Store, a: A) !?host.tool_broker.Tools {
        const text = Dir.cwd().readFileAlloc(self.io, try self.tool(a, "toolchain"), a, .limited(8192)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var lines = std.mem.splitScalar(u8, text, '\n');
        var tools = host.tool_broker.Tools{ .zig = lines.first(), .shims = try self.tool(a, "bin"), .digest = undefined };
        const digest = lines.next() orelse return error.CorruptHostStore;
        if (digest.len != 64) return error.CorruptHostStore;
        _ = std.fmt.hexToBytes(&tools.digest, digest) catch return error.CorruptHostStore;
        return tools;
    }

    pub fn program(self: Store, a: A, id: Digest, by: Compiler) !S {
        return join(a, &.{ self.home, try hex(a, id), try by.file(a) });
    }

    /// The compiler whose program for `id` is used: the older one while it has one.
    pub fn compiled(self: Store, a: A, id: Digest) !?Compiler {
        if (try exists(self.io, try self.program(a, id, .older))) return .older;
        const native = Compiler{ .native = self.native orelse return null };
        return if (try exists(self.io, try self.program(a, id, native))) native else null;
    }

    /// The program that runs the macros of the crate with this identity: ours, else one that the older compiler left.
    pub fn macrosOf(self: Store, a: A, crate: Digest) !?S {
        const id = macroProgram(crate);
        if (self.native) |digest| {
            const ours = try self.program(a, id, .{ .native = digest });
            if (try exists(self.io, ours)) return ours;
        }
        const older = try self.program(a, id, .older);
        return if (try exists(self.io, older)) older else null;
    }

    /// Names the two files that run a macro. The compiler probe is not one of them.
    pub fn expanding(self: Store, a: A) !S {
        var h = std.crypto.hash.Blake3.init(.{});
        for ([_]S{ "worker", "macros" }) |name| cache.add(&h, &try cache.fileHash(self.io, Dir.cwd(), try self.tool(a, name)));
        return hex(a, cache.finish(&h));
    }

    /// Opens a cache over the records. Closing `store` is the caller's.
    pub fn cached(self: Store, a: A, replay: bool) !cache.Cache {
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, try self.expanding(a));
        cache.add(&h, macros.version);
        cache.add(&h, macros.program);
        return .{
            .arena = a,
            .macros = try hex(a, cache.finish(&h)),
            .runner = .{ .io = self.io, .worker = try self.tool(a, "worker") },
            .store = try Dir.cwd().openDir(self.io, try join(a, &.{ self.home, "records" }), .{}),
            .replay = replay,
            .immutable = replay,
        };
    }

    /// Null when nothing compiled the script yet.
    pub fn image(self: Store, a: A, units: []const Unit, index: usize, id: Digest) !?cache.Image {
        return try self.imageBy(a, units, index, id, try self.compiled(a, id) orelse return null);
    }

    /// The image of one compiler's program, for example to compare two of them.
    pub fn imageBy(self: Store, a: A, units: []const Unit, index: usize, id: Digest, by: Compiler) !cache.Image {
        const unit = units[index];
        var h = std.crypto.hash.Blake3.init(.{});
        cache.add(&h, self.tools);
        switch (by) {
            .older => {},
            .native => |digest| cache.add(&h, &digest),
        }
        for (unit.run_env) |v| {
            cache.add(&h, v.name);
            cache.add(&h, v.value);
        }
        if (self.library) |library| {
            cache.add(&h, library.root);
            cache.add(&h, library.outputs);
        }
        const out = try std.mem.concat(a, u8, &.{ "out-", (try hex(a, cache.finish(&h)))[0..16] });
        const rustc = try self.tool(a, "rustc");
        const tools = try self.toolchain(a);
        var reads: std.ArrayList(S) = .empty;
        try reads.appendSlice(a, try host.modules.siblings(a, self.io, unit));
        if (self.library) |library| try reads.appendSlice(a, &.{ library.root, library.outputs });
        for (try closure(a, units, index), 0..) |used, i| {
            if (!used or i == index or std.mem.eql(u8, units[i].package.dir, unit.package.dir)) continue;
            for (reads.items) |dir| {
                if (std.mem.eql(u8, dir, units[i].package.dir)) break;
            } else try reads.append(a, units[i].package.dir);
        }
        return .{
            .module_id = id,
            .library = try self.program(a, id, by),
            .reads = reads.items,
            .source = unit.package.dir,
            .program = .{ .rustc = rustc, .tools = tools },
            // The sandbox lets the script start `rustc` and the shims in PATH, nothing else.
            .runtime = .{ .path = if (tools) |t| t.shims else null, .library = self.library, .out_dir = try join(a, &.{ self.home, try hex(a, id), out }), .cargo = try self.tool(a, "cargo"), .rustc_probe = rustc, .rustdoc = try self.tool(a, "rustdoc"), .jobs = 1, .debug_info = true, .opt_level = .@"0", .profile = .debug, .rustflags = &.{} },
        };
    }
};

/// The script and every library it links, by unit number. Its macro crates ran
/// before it compiles, so it does not link them.
fn closure(a: A, units: []const Unit, index: usize) ![]const bool {
    const used = try a.alloc(bool, index + 1);
    @memset(used, false);
    used[index] = true;
    var i = index + 1;
    while (i != 0) {
        i -= 1;
        if (used[i]) for (units[i].dependencies) |dep| {
            if (dep.unit >= i) return error.InvalidBuildOrder;
            if (units[i].target.kind == .build and units[dep.unit].target.kind == .proc_macro) continue;
            used[dep.unit] = true;
        };
    }
    return used;
}

/// Two checkouts that make the same keys for the same input have the same file.
/// It is named by the key and the environment of a made-up script, so a change
/// to the target's cfg, to an identity or to a variable shows without a version
/// that someone has to raise.
fn ready(a: A) !S {
    const m = @import("../package/model.zig");
    const targets = [_]m.Target{ .{ .kind = .build, .name = "build", .path = "build.rs" }, .{ .kind = .lib, .name = "lib", .path = "lib.rs" } };
    const nodes = [_]m.Node{.{ .pkg = .{ .name = "a", .version = "1.0.0", .dir = "a", .links = "a", .targets = &targets }, .root = true, .host = false, .features = &.{"b"}, .edges = &.{} }};
    var h = std.crypto.hash.Blake3.init(.{});
    for ([_]S{ cache.version, @import("records.zig").version, &macroProgram(@splat(0)) }) |part| cache.add(&h, part);
    const absolute = if (@import("builtin").os.tag == .windows) "C:\\a" else "/a";
    for (try @import("../package/units.zig").emit(a, &nodes, .{})) |unit| {
        if (unit.target.kind != .build) continue;
        cache.add(&h, &try host.modules.module(unit, .{ .sources = @splat(0), .compiler = @splat(0) }, &.{}));
        const env = try @import("environment.zig").ofScript(a, unit, .{ .out_dir = absolute, .cargo = absolute, .rustc_probe = absolute, .rustdoc = absolute, .jobs = 1, .debug_info = true, .opt_level = .@"0", .profile = .debug, .rustflags = &.{} }, &.{});
        for (env) |v| {
            cache.add(&h, v.name);
            cache.add(&h, v.value);
        }
    }
    return std.mem.concat(a, u8, &.{ "ready-", (try hex(a, cache.finish(&h)))[0..16] });
}

/// The id of the program that runs the macros of one crate.
pub fn macroProgram(id: Digest) Digest {
    var h = std.crypto.hash.Blake3.init(.{});
    cache.add(&h, macros.version);
    cache.add(&h, macros.program);
    cache.add(&h, &id);
    return cache.finish(&h);
}

/// Fills the store. Only the holder of HOME/lock has one.
pub const Builder = struct {
    store: Store,
    diagnostic: S = "",

    /// Puts the tools beside earlier ones. `Store.commit` makes readers use them. The caller holds HOME/lock.
    /// `zig` is the directory of the pinned toolchain.
    pub fn install(a: A, io: std.Io, home: S, blaze: S, worker: S, rustc: S, library: S, shim: S, zig: S) !Builder {
        const cwd = Dir.cwd();
        const compiler = try cwd.realPathFileAlloc(io, blaze, a);
        var h = std.crypto.hash.Blake3.init(.{});
        for ([_]S{ worker, rustc, library, shim }) |path| cache.add(&h, &try cache.fileHash(io, cwd, path));
        const toolchain = try cwd.realPathFileAlloc(io, zig, a);
        const pinned = try host.tool_broker.Tools.measure(a, io, toolchain);
        cache.add(&h, toolchain);
        cache.add(&h, &pinned);
        const tools = try hex(a, cache.finish(&h));
        const store = Store{ .io = io, .home = try cwd.realPathFileAlloc(io, home, a), .compiler = try cache.fileHash(io, cwd, compiler), .tools = tools };
        try cwd.createDirPath(io, try join(a, &.{ store.home, "records" }));
        for ([_]S{ worker, rustc, library }, [_]S{ "worker", "rustc", "macros" }) |from, name| {
            _ = try cwd.updateFile(io, from, cwd, try store.tool(a, name), .{});
        }
        for (@import("native_tool.zig").names) |name| {
            _ = try cwd.updateFile(io, shim, cwd, try join(a, &.{ try store.tool(a, "bin"), name }), .{});
        }
        try replace(io, try store.tool(a, "toolchain"), try std.mem.concat(a, u8, &.{ toolchain, "\n", try hex(a, pinned), "\n" }));
        return .{ .store = store };
    }

    /// Publishes the library that later scripts may probe. A script that wrote
    /// files is refused: the probe reads only what the script printed.
    pub fn publish(self: *Builder, a: A, root: S, units: []const Unit, needed: []const bool, outputs: []const ?host.Output) !void {
        const io = self.store.io;
        const cwd = Dir.cwd();
        self.store.library = null;
        self.store.published = null;
        const wanted = try cache.Cache.required(a, units, needed);
        var h = std.crypto.hash.Blake3.init(.{});
        for (units, wanted, outputs, 0..) |unit, want, output, i| {
            if (!want or unit.target.kind != .build) continue;
            self.diagnostic = unit.package.name;
            const o = output orelse return error.MissingBuildScriptOutput;
            var dir = try cwd.openDir(io, o.out_dir, .{ .iterate = true });
            defer dir.close(io);
            var it = dir.iterate();
            if (try it.next(io) != null) return error.LibraryScriptWroteFiles;
            cache.add(&h, try std.fmt.allocPrint(a, "{d}", .{i}));
            cache.add(&h, o.stdout);
        }
        const digest = try hex(a, cache.finish(&h));
        const dir = try self.store.recorded(a, digest);
        try cwd.createDirPath(io, dir);
        for (units, wanted, outputs, 0..) |unit, want, output, i| {
            if (!want or unit.target.kind != .build) continue;
            try replace(io, try std.fmt.allocPrint(a, "{s}/{d}", .{ dir, i }), output.?.stdout);
        }
        self.store.published = .{ .root = try cwd.realPathFileAlloc(io, root, a), .outputs = dir };
        self.store.library = self.store.published;
    }

    /// The stored image with its output directory. Null when nothing compiled it yet.
    pub fn image(self: *Builder, a: A, units: []const Unit, index: usize, id: Digest) !?cache.Image {
        self.diagnostic = "";
        const result = try self.store.image(a, units, index, id) orelse return null;
        try Dir.cwd().createDirPath(self.store.io, result.runtime.out_dir);
        return result;
    }

    /// The macros of a macro crate, as the flags of its own script leave them.
    pub fn defines(a: A, io: std.Io, units: []const Unit, index: usize, outputs: []const ?host.Output) ![]const macros.Macro {
        const unit = units[index];
        const script = unit.build_script orelse return macros.defined(a, io, unit);
        return macros.defined(a, io, try (outputs[script] orelse return error.MissingBuildScriptOutput).apply(a, unit));
    }

    /// Takes a program that our own back end made at `path`, on the same volume.
    /// Readers use it once `store.native` is its digest and `Store.commit` ran.
    pub fn adopt(self: *const Builder, a: A, id: Digest, native: Digest, path: S) !void {
        const to = try self.store.program(a, id, .{ .native = native });
        try Dir.cwd().createDirPath(self.store.io, std.fs.path.dirname(to).?);
        try Dir.cwd().rename(path, Dir.cwd(), to, self.store.io);
    }

    /// The next attempt needs a fresh directory.
    pub fn discard(self: *Builder, out_dir: S) !void {
        try Dir.cwd().deleteTree(self.store.io, out_dir);
    }
};

fn replace(io: std.Io, path: S, text: S) !void {
    var file = try Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
    defer file.deinit(io);
    try file.file.writeStreamingAll(io, text);
    try file.replace(io);
}

test "rust.host an image may read its libraries, and a reader sees only finished runs" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "tool", "app", "shared" }) |name| try tmp.dir.createDirPath(t.io, name);
    const tool = Unit{ .package = .{ .dir = try join(a, &.{ base, "tool" }), .name = "a-tool", .version = "1.0.0" }, .target = .{ .kind = .lib, .name = "a_tool", .path = "entry.rs" }, .root = try join(a, &.{ base, "tool", "entry.rs" }), .crate_name = "a_tool", .edition = .rust2015, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
    var script = tool;
    script.package = .{ .dir = try join(a, &.{ base, "app" }), .name = "app", .version = "2.0.0" };
    script.root = try join(a, &.{ base, "app", "entry.rs" });
    script.target.kind = .build;
    script.dependencies = &.{.{ .extern_name = "helper", .unit = 0 }};
    var units = [_]Unit{ tool, script };
    const store = Store{ .io = t.io, .home = base, .compiler = @splat(1), .tools = "0" };
    // Sources outside the package belong to the script and to its identity.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "#[path = \"../shared/configure.rs\"]\nmod configure;\nfn main() {}\n" });
    var planner = host.modules.Planner{ .a = a, .io = t.io, .compiler = @splat(0) };
    var ids: [2]Digest = undefined;
    for (&ids, [_]S{ "pub fn a() {}", "pub fn b() {}" }) |*id, data| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "shared/configure.rs", .data = data });
        id.* = try planner.next(units[1], &.{@splat(3)}, null);
    }
    try t.expect(!std.mem.eql(u8, &ids[0], &ids[1]));
    try t.expectEqualStrings("shared", std.fs.path.basename((try store.imageBy(a, &units, 1, @splat(2), .older)).reads[0]));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "" });
    const made = try store.imageBy(a, &units, 1, @splat(2), .older);
    try t.expectEqual(1, made.reads.len);
    try t.expectEqualStrings(tool.package.dir, made.reads[0]);
    // The macros of a script ran before it compiled.
    units[0].target.kind = .proc_macro;
    try t.expectEqual(0, (try store.imageBy(a, &units, 1, @splat(2), .older)).reads.len);
    // A run that has not finished takes nothing from a reader.
    try t.expect(try Store.open(a, t.io, base) == null);
    var done = store;
    done.tools = &@as([64]u8, @splat('2'));
    done.count, done.roots = .{ 3, 300 };
    for ([_]?Library{ null, .{ .root = base, .outputs = try done.recorded(a, &@as([64]u8, @splat('3'))) } }) |library| {
        done.published = library;
        try done.commit(a);
        const read = (try Store.open(a, t.io, base)).?;
        try t.expectEqualDeep(done, read);
    }
}

test "rust.host two compilers never share a program or an output directory" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const id: Digest = @splat(1);
    const native: Digest = @splat(2);
    var store = Store{ .io = t.io, .home = home, .compiler = @splat(3), .tools = try hex(a, @splat(4)), .count = 5 };
    try t.expectEqual(null, try store.compiled(a, id));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "made", .data = "native" });
    try (Builder{ .store = store }).adopt(a, id, native, try join(a, &.{ home, "made" }));
    // Readers have to be told of the second compiler.
    try t.expectEqual(null, try store.compiled(a, id));
    store.native = native;
    try store.commit(a);
    store = (try Store.open(a, t.io, home)).?;
    try t.expectEqual(5, store.count);
    try t.expectEqualDeep(Compiler{ .native = native }, try store.compiled(a, id));
    try tmp.dir.writeFile(t.io, .{ .sub_path = try join(a, &.{ try hex(a, id), "program" }), .data = "older" });
    try t.expectEqualDeep(@as(Compiler, .older), try store.compiled(a, id));
    // A macro crate prefers ours.
    const runs = macroProgram(id);
    try t.expectEqual(null, try store.macrosOf(a, id));
    try tmp.dir.createDirPath(t.io, try hex(a, runs));
    for ([_]Compiler{ .older, .{ .native = native } }) |by| {
        const file = try store.program(a, runs, by);
        try Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = "" });
        try t.expectEqualStrings(file, (try store.macrosOf(a, id)).?);
    }
    try tmp.dir.createDirPath(t.io, "script");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "script/build.rs", .data = "fn main() {}" });
    const dir = try join(a, &.{ home, "script" });
    const units = [_]Unit{.{ .package = .{ .dir = dir, .name = "s", .version = "1.0.0" }, .target = .{ .kind = .build, .name = "build", .path = "build.rs" }, .root = try join(a, &.{ dir, "build.rs" }), .crate_name = "build", .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false }};
    const one = try store.imageBy(a, &units, 0, id, .older);
    const two = try store.imageBy(a, &units, 0, id, .{ .native = native });
    try t.expect(!std.mem.eql(u8, one.library, two.library));
    try t.expect(!std.mem.eql(u8, one.runtime.out_dir, two.runtime.out_dir));
}
