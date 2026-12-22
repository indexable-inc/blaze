//! Compiled build scripts on disk, one directory per module id:
//!   HOME/ready-<scheme>           what a reader uses: the tools, how many scripts have outputs,
//!                                 our compiler, for how many roots, and the macro library
//!   HOME/macros-<digest>          the library that runs macros. No script sees it
//!   HOME/tools-<tools>/worker     named by the content of all that a script can see
//!   HOME/tools-<tools>/bin/       what a script can start: `rustc`, `pkg-config`, `cc`, `ar` and their other names,
//!                                 and the library that each script loads, parents.c
//!   HOME/tools-<tools>/toolchain  the pinned Zig that answers for them, and its digest
//!   HOME/probes/                  see probes.zig
//!   HOME/settled-<scheme>         the scripts with outputs of the last finished run, and whose programs gave them
//!   HOME/<module id>/<Compiler.file>
//!   HOME/<module id>/<Compiler.file>.same
//!                                 instead of a program: the compiler of ours that made these bytes first
//!   HOME/<module id>/out-<modules.run>/
//!   HOME/records/<transcript key>
//! A reader never compiles or runs anything. Only the holder of HOME/lock writes.
//! Checkouts share HOME. `ready` changes only once the outputs it names exist, and
//! a checkout that makes other keys has another scheme, so neither takes the
//! outputs away from the other.
const std = @import("std");
const host = @import("mod.zig");
const cache = @import("cache.zig");
const Known = @import("known.zig").Known;
const macros = @import("macros.zig");
const Unit = @import("../package/units.zig").Unit;
const Env = @import("../package/model.zig").Env;
const environment = @import("environment.zig");
const Runtime = environment.Runtime;
const S = []const u8;
const A = std.mem.Allocator;
const Digest = [32]u8;
const Dir = std.Io.Dir;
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
    /// The Rust compiler that ours replaces.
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
    tools: S,
    /// The library that runs macros, by its name in HOME. Null when it is in the directory of the tools, where
    /// earlier stores have it.
    library: ?S = null,
    /// How many scripts have outputs.
    count: usize = 0,
    /// How many roots, in download order, that run looked at.
    roots: usize = 0,
    /// Set when readers may use scripts that our own back end compiled.
    native: ?Digest = null,
    /// The `native` of the last finished run, for a run that makes programs.
    earlier: ?Digest = null,
    /// What an earlier run of the command read.
    known: ?*Known = null,

    /// Null when no run of this scheme finished yet.
    pub fn open(a: A, io: std.Io, home: S) !?Store {
        const raw = Dir.cwd().readFileAlloc(io, try join(a, &.{ home, try ready(a) }), a, .limited(8192)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var lines = std.mem.splitScalar(u8, raw, '\n');
        var part: [2]S = undefined;
        for (&part) |*line| line.* = lines.next() orelse return error.CorruptHostStore;
        if (part[0].len != 64) return error.CorruptHostStore;
        var store = Store{ .io = io, .home = try Dir.cwd().realPathFileAlloc(io, home, a), .tools = part[0] };
        store.count = std.fmt.parseUnsigned(usize, part[1], 10) catch return error.CorruptHostStore;
        const native = lines.next() orelse "";
        if (native.len != 0) {
            var digest: Digest = undefined;
            if (native.len != 64) return error.CorruptHostStore;
            _ = std.fmt.hexToBytes(&digest, native) catch return error.CorruptHostStore;
            store.native = digest;
        }
        const roots = lines.next() orelse "";
        if (roots.len != 0) store.roots = std.fmt.parseUnsigned(usize, roots, 10) catch return error.CorruptHostStore;
        const library = lines.next() orelse "";
        if (library.len != 0) store.library = library;
        return store;
    }

    /// Lets readers use this store from now on. The caller holds HOME/lock.
    pub fn commit(self: Store, a: A) !void {
        try replace(self.io, try join(a, &.{ self.home, try ready(a) }), try self.readyText(a));
    }

    /// Says which scripts, by the hexadecimal id, have an output, and whose program gave it. `unread` compares that with
    /// what a reader takes. The caller commits after it.
    pub fn settle(self: Store, a: A, ids: []const S) !void {
        var out: std.ArrayList(u8) = .empty;
        for (ids) |text| {
            var id: Digest = undefined;
            if (text.len != 64) return error.InvalidScriptId;
            _ = try std.fmt.hexToBytes(&id, text);
            const by = try self.compiled(a, id) orelse return error.MissingScriptProgram;
            try out.print(a, "{s} {s}\n", .{ text, try by.file(a) });
        }
        try replace(self.io, try self.settledFile(a), out.items);
    }

    /// How many outputs of the last finished run no reader takes any more. Null when that run did not name them.
    pub fn unread(self: Store, a: A) !?usize {
        const raw = Dir.cwd().readFileAlloc(self.io, try self.settledFile(a), a, .limited(64 << 20)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var count: usize = 0;
        var lines = std.mem.tokenizeScalar(u8, raw, '\n');
        while (lines.next()) |line| {
            var id: Digest = undefined;
            if (line.len < 66 or line[64] != ' ') return error.CorruptHostStore;
            _ = std.fmt.hexToBytes(&id, line[0..64]) catch return error.CorruptHostStore;
            const by = try self.compiled(a, id);
            count += @intFromBool(by == null or !std.mem.eql(u8, line[65..], try by.?.file(a)));
        }
        return count;
    }

    fn settledFile(self: Store, a: A) !S {
        return join(a, &.{ self.home, try std.mem.concat(a, u8, &.{ "settled-", (try ready(a))["ready-".len..] }) });
    }

    /// What `open` reads.
    pub fn readyText(self: Store, a: A) !S {
        return std.fmt.allocPrint(a, "{s}\n{d}\n{s}\n{d}\n{s}\n", .{ self.tools, self.count, if (self.native) |digest| try hex(a, digest) else "", self.roots, self.library orelse "" });
    }

    /// What decides, with an id, which program and output are read. The two counts of `readyText` only say how far a run got.
    pub fn makers(self: Store, a: A) !S {
        return std.mem.concat(a, u8, &.{ self.tools, "\n", if (self.native) |digest| try hex(a, digest) else "" });
    }

    pub fn tool(self: Store, a: A, name: S) !S {
        return join(a, &.{ self.home, try std.mem.concat(a, u8, &.{ "tools-", self.tools }), name });
    }

    pub fn macroLibrary(self: Store, a: A) !S {
        return if (self.library) |name| join(a, &.{ self.home, name }) else self.tool(a, "macros");
    }

    /// Null for tools that were installed before scripts had a C compiler.
    pub fn toolchain(self: Store, a: A) !?host.tool_broker.Tools {
        const raw = Dir.cwd().readFileAlloc(self.io, try self.tool(a, "toolchain"), a, .limited(8192)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var lines = std.mem.splitScalar(u8, raw, '\n');
        var tools = host.tool_broker.Tools{ .zig = lines.first(), .shims = try self.tool(a, "bin"), .digest = undefined };
        const digest = lines.next() orelse return error.CorruptHostStore;
        if (digest.len != 64) return error.CorruptHostStore;
        _ = std.fmt.hexToBytes(&tools.digest, digest) catch return error.CorruptHostStore;
        return tools;
    }

    pub fn program(self: Store, a: A, id: Digest, by: Compiler) !S {
        return join(a, &.{ self.home, try hex(a, id), try by.file(a) });
    }

    /// Which of our compilers made the program for `id` that is used. What the older one left there is only compared.
    pub fn compiled(self: Store, a: A, id: Digest) !?Compiler {
        return self.ours(a, id, self.native orelse return null);
    }

    /// What `native` made for `id`, under the name of the compiler of ours that made the same bytes first. A script
    /// that did not change keeps its output directory, whose path is in its output.
    pub fn ours(self: Store, a: A, id: Digest, native: Digest) !?Compiler {
        const by = Compiler{ .native = native };
        const file = try self.program(a, id, by);
        const text = Dir.cwd().readFileAlloc(self.io, try same(a, file), a, .limited(65)) catch |err| switch (err) {
            error.FileNotFound => return if (try exists(self.io, file)) by else null,
            else => return err,
        };
        var first: Digest = undefined;
        if (text.len != 64) return error.CorruptHostStore;
        _ = std.fmt.hexToBytes(&first, text) catch return error.CorruptHostStore;
        return .{ .native = first };
    }

    fn same(a: A, file: S) !S {
        return std.mem.concat(a, u8, &.{ file, ".same" });
    }

    /// What the macros gave to the script that asked as `asks`. Null when nothing compiled it yet.
    pub fn answers(self: Store, a: A, asks: Digest) !?Digest {
        const text = Dir.cwd().readFileAlloc(self.io, try join(a, &.{ self.home, try hex(a, asks), "answers" }), a, .limited(65)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var out: Digest = undefined;
        if (text.len != 64) return error.CorruptHostStore;
        _ = std.fmt.hexToBytes(&out, text) catch return error.CorruptHostStore;
        return out;
    }

    pub fn answered(self: Store, a: A, asks: Digest, given: Digest) !void {
        const dir = try join(a, &.{ self.home, try hex(a, asks) });
        try Dir.cwd().createDirPath(self.io, dir);
        try replace(self.io, try join(a, &.{ dir, "answers" }), try hex(a, given));
    }

    /// The program that runs the macros of the crate with this identity.
    pub fn macrosOf(self: Store, a: A, crate: Digest) !?S {
        const id = macroProgram(crate);
        return try self.program(a, id, try self.ours(a, id, self.native orelse return null) orelse return null);
    }

    /// Names the two files that run a macro. The shim is not one of them.
    pub fn expanding(self: Store, a: A) !S {
        var h = std.crypto.hash.Blake3.init(.{});
        for ([_]S{ try self.tool(a, "worker"), try self.macroLibrary(a) }) |path| cache.add(&h, &try Known.file(self.known, self.io, Dir.cwd(), path));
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
            .known = self.known,
        };
    }

    /// Null when nothing compiled the script yet.
    pub fn image(self: Store, a: A, units: []const Unit, index: usize, id: Digest, outputs: []const ?host.Output) !?cache.Image {
        return try self.imageBy(a, units, index, id, outputs, try self.compiled(a, id) orelse return null);
    }

    /// The image of one compiler's program, for example to compare two of them.
    pub fn imageBy(self: Store, a: A, units: []const Unit, index: usize, id: Digest, outputs: []const ?host.Output, by: Compiler) !cache.Image {
        const unit = units[index];
        const tools = try self.toolchain(a) orelse return error.CorruptHostStore;
        var reads: std.ArrayList(S) = .empty;
        try reads.appendSlice(a, try host.modules.siblings(a, self.io, unit));
        for (try closure(a, units, index), 0..) |used, i| {
            if (!used or i == index or std.mem.eql(u8, units[i].package.dir, unit.package.dir)) continue;
            for (reads.items) |dir| {
                if (std.mem.eql(u8, dir, units[i].package.dir)) break;
            } else try reads.append(a, units[i].package.dir);
        }
        var runtime: Runtime = .{ .path = tools.shims, .out_dir = self.home, .cargo = try self.tool(a, "cargo"), .rustc_probe = try join(a, &.{ tools.shims, "rustc" }), .rustdoc = try self.tool(a, "rustdoc"), .jobs = 1, .debug_info = true, .opt_level = .@"0", .profile = .debug, .rustflags = &.{} };
        const metadata = try a.alloc(?[]const Env, index);
        @memset(metadata, null);
        const before = try a.alloc(host.modules.Before, unit.metadata_sources.len);
        // Metadata often names files of the package, such as headers. It comes from direct dependencies alone.
        var published: std.ArrayList(cache.Published) = .empty;
        for (before, unit.metadata_sources) |*one, src| {
            const output = outputs[src.script] orelse return error.MissingScriptOutput;
            metadata[src.script] = try output.metadata(a);
            // Two of the same content can lie apart, and this script may read both.
            var h = std.crypto.hash.Blake3.init(.{});
            cache.add(&h, &output.digest);
            cache.add(&h, output.out_dir);
            const package = units[src.script].package;
            one.* = .{ .given = cache.finish(&h), .package = host.modules.published(package) };
            const checksum = package.checksum orelse continue;
            for (reads.items) |dir| {
                if (std.mem.eql(u8, dir, package.dir)) break;
            } else for (published.items) |old| {
                if (std.mem.eql(u8, old.dir, package.dir)) break;
            } else try published.append(a, .{ .dir = package.dir, .checksum = checksum });
        }
        var h = std.crypto.hash.Blake3.init(.{});
        for ([_]S{ &id, self.tools, switch (by) {
            .older => "",
            .native => |*digest| digest,
        } }) |part| cache.add(&h, part);
        // Its own directory is the one thing that it is told and that follows from the rest.
        const run = host.modules.run(cache.finish(&h), try environment.ofScript(a, unit, runtime, metadata), before);
        runtime.out_dir = try join(a, &.{ self.home, try hex(a, id), try std.mem.concat(a, u8, &.{ "out-", (try hex(a, run))[0..16] }) });
        return .{
            .module_id = id,
            .run = run,
            .library = try self.program(a, id, by),
            .reads = reads.items,
            .published = published.items,
            .source = unit.package.dir,
            .program = .{ .tools = tools },
            // The sandbox lets the script start the shims in PATH, nothing else.
            .runtime = runtime,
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

/// The macro library reads what the compiler sends and writes what it reads, and these say how. A library made from
/// other text could answer with a tag that this compiler does not know, so its store counts as missing. Programs
/// meet only the library, so theirs do not depend on it.
const bridge = [_]S{ @embedFile("bridge.zig"), @embedFile("batch.zig"), @embedFile("server.zig") };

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
    for (bridge) |text| cache.add(&h, text);
    const absolute = if (@import("builtin").os.tag == .windows) "C:\\a" else "/a";
    for (try @import("../package/units.zig").emit(a, &nodes, .{})) |unit| {
        if (unit.target.kind != .build) continue;
        cache.add(&h, &try host.modules.module(unit, .{ .sources = @splat(0) }, &.{}));
        const env = try environment.ofScript(a, unit, .{ .out_dir = absolute, .cargo = absolute, .rustc_probe = absolute, .rustdoc = absolute, .jobs = 1, .debug_info = true, .opt_level = .@"0", .profile = .debug, .rustflags = &.{} }, &.{});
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

/// What confines a script and answers it. `zig` is the directory of the pinned toolchain.
pub const Parts = struct {
    worker: S,
    library: S,
    shim: S,
    parents: S,
    zig: S,

    /// Those that were installed with this program, whether they are there or not. `home` is the person's.
    pub fn beside(a: A, io: std.Io, home: S) !Parts {
        const bin = try std.process.executableDirPathAlloc(io, a);
        return .{ .worker = try join(a, &.{ bin, "blaze-host-worker" }), .library = try join(a, &.{ bin, "libblaze-macro-host.dylib" }), .shim = try join(a, &.{ bin, "blaze-host-tool" }), .parents = try join(a, &.{ bin, parents_name }), .zig = try join(a, &.{ home, ".local", "zig" }) };
    }

    /// Those of `store`. Null for tools that were installed before scripts had a C compiler.
    pub fn installed(a: A, store: Store) !?Parts {
        const chain = try store.toolchain(a) orelse return null;
        return .{ .worker = try store.tool(a, "worker"), .library = try store.macroLibrary(a), .shim = try join(a, &.{ chain.shims, "rustc" }), .parents = try join(a, &.{ chain.shims, parents_name }), .zig = chain.zig };
    }

    /// Whether `store` has these, and all of them.
    pub fn same(self: Parts, a: A, store: Store) !bool {
        const other = try installed(a, store) orelse return false;
        for ([_][2]S{ .{ self.worker, other.worker }, .{ self.library, other.library }, .{ self.shim, other.shim }, .{ self.parents, other.parents } }) |pair| {
            const there = cache.fileHash(store.io, Dir.cwd(), pair[1]) catch |err| if (err == error.FileNotFound) return false else return err;
            if (!std.mem.eql(u8, &try cache.fileHash(store.io, Dir.cwd(), pair[0]), &there)) return false;
        }
        for (host.tool_broker.Tools.names) |name| if (!try exists(store.io, try join(a, &.{ try store.tool(a, "bin"), name }))) return false;
        return true;
    }
};
const parents_name = "libblaze-host-parents.dylib";

/// Fills the store. Only the holder of HOME/lock has one.
pub const Builder = struct {
    store: Store,

    /// Puts the tools beside earlier ones. `Store.commit` makes readers use them. The caller holds HOME/lock.
    pub fn install(a: A, io: std.Io, home: S, from: Parts) !Builder {
        const worker, const library, const shim, const zig = .{ from.worker, from.library, from.shim, from.zig };
        const cwd = Dir.cwd();
        const toolchain = try cwd.realPathFileAlloc(io, zig, a);
        const pinned = try host.tool_broker.Tools.measure(a, io, toolchain);
        var store = Store{ .io = io, .home = try cwd.realPathFileAlloc(io, home, a), .tools = try sees(a, io, &.{ worker, shim, from.parents }, pinned) };
        for ([_]S{ "records", "probes" }) |name| try cwd.createDirPath(io, try join(a, &.{ store.home, name }));
        store.library = try std.mem.concat(a, u8, &.{ "macros-", (try hex(a, try cache.fileHash(io, cwd, library)))[0..16] });
        _ = try cwd.updateFile(io, library, cwd, try store.macroLibrary(a), .{});
        if (try Store.open(a, io, store.home)) |last| store.earlier = last.native;
        try cwd.createDirPath(io, try store.tool(a, "bin"));
        _ = try cwd.updateFile(io, worker, cwd, try store.tool(a, "worker"), .{});
        for (host.tool_broker.Tools.names) |name| {
            _ = try cwd.updateFile(io, shim, cwd, try join(a, &.{ try store.tool(a, "bin"), name }), .{});
        }
        _ = try cwd.updateFile(io, from.parents, cwd, try join(a, &.{ try store.tool(a, "bin"), parents_name }), .{});
        try replace(io, try store.tool(a, "toolchain"), try std.mem.concat(a, u8, &.{ toolchain, "\n", try hex(a, pinned), "\n" }));
        return .{ .store = store };
    }

    /// All of the tools that a script can see: no path of this Mac, and not the library that runs macros.
    fn sees(a: A, io: std.Io, programs: []const S, pinned: Digest) !S {
        var h = std.crypto.hash.Blake3.init(.{});
        for (programs) |path| cache.add(&h, &try cache.fileHash(io, Dir.cwd(), path));
        cache.add(&h, &pinned);
        for (host.tool_broker.Tools.names) |name| cache.add(&h, name);
        return hex(a, cache.finish(&h));
    }

    /// The stored image with its output directory. Null when nothing compiled it yet.
    pub fn image(self: *const Builder, a: A, units: []const Unit, index: usize, id: Digest, outputs: []const ?host.Output) !?cache.Image {
        const result = try self.store.image(a, units, index, id, outputs) orelse return null;
        try Dir.cwd().createDirPath(self.store.io, result.runtime.out_dir);
        return result;
    }

    /// Takes a program that our own back end made at `path`, on the same volume.
    /// Readers use it once `store.native` is its digest and `Store.commit` ran.
    pub fn adopt(self: *const Builder, a: A, id: Digest, native: Digest, path: S) !void {
        const to = try self.store.program(a, id, .{ .native = native });
        const io = self.store.io;
        try Dir.cwd().createDirPath(io, std.fs.path.dirname(to).?);
        if (self.store.earlier) |last| if (!std.mem.eql(u8, &last, &native)) if (try self.store.ours(a, id, last)) |first| {
            const file = try self.store.program(a, id, first);
            if (std.mem.eql(u8, &try cache.fileHash(io, Dir.cwd(), file), &try cache.fileHash(io, Dir.cwd(), path))) {
                try replace(io, try Store.same(a, to), try hex(a, first.native));
                return Dir.cwd().deleteFile(io, path);
            }
        };
        try Dir.cwd().rename(path, Dir.cwd(), to, io);
    }
};

fn replace(io: std.Io, path: S, text: S) !void {
    var file = try Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
    defer file.deinit(io);
    try file.file.writeStreamingAll(io, text);
    try file.replace(io);
}

fn withTools(a: A, store: Store) !void {
    try Dir.cwd().createDirPath(store.io, try store.tool(a, "bin"));
    try replace(store.io, try store.tool(a, "toolchain"), "/zig\n" ++ @as([64]u8, @splat('0')) ++ "\n");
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
    const store = Store{ .io = t.io, .home = base, .tools = "0" };
    try withTools(a, store);
    // Sources outside the package belong to the script and to its identity.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "#[path = \"../shared/configure.rs\"]\nmod configure;\nfn main() {}\n" });
    var planner = host.modules.Planner{ .a = a, .io = t.io };
    var ids: [2]Digest = undefined;
    for (&ids, [_]S{ "pub fn a() {}", "pub fn b() {}" }) |*id, data| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "shared/configure.rs", .data = data });
        id.* = try planner.next(units[1], &.{@splat(3)}, null);
    }
    try t.expect(!std.mem.eql(u8, &ids[0], &ids[1]));
    try t.expectEqualStrings("shared", std.fs.path.basename((try store.imageBy(a, &units, 1, @splat(2), &.{}, .older)).reads[0]));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "" });
    const made = try store.imageBy(a, &units, 1, @splat(2), &.{}, .older);
    try t.expectEqual(1, made.reads.len);
    try t.expectEqualStrings(tool.package.dir, made.reads[0]);
    // A script below the package's top reaches the package's own files that way.
    try tmp.dir.createDirPath(t.io, "app/build");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/build/main.rs", .data = "#[path = \"../src/log.rs\"]\nmod log;\n#[path = \"../../shared/configure.rs\"]\nmod configure;\n" });
    var deeper = units[1];
    deeper.root = try join(a, &.{ base, "app", "build", "main.rs" });
    const beside = try host.modules.siblings(a, t.io, deeper);
    try t.expectEqual(1, beside.len);
    try t.expectEqualStrings(try join(a, &.{ base, "shared" }), beside[0]);
    // The macros of a script ran before it compiled.
    units[0].target.kind = .proc_macro;
    try t.expectEqual(0, (try store.imageBy(a, &units, 1, @splat(2), &.{}, .older)).reads.len);
    // A run that has not finished takes nothing from a reader.
    try t.expect(try Store.open(a, t.io, base) == null);
    var done = store;
    done.tools = &@as([64]u8, @splat('2'));
    done.count, done.roots = .{ 3, 300 };
    try done.commit(a);
    try t.expectEqualDeep(done, (try Store.open(a, t.io, base)).?);
}

test "rust.host a script gets the package of a direct dependency from the registry whose metadata it reads" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const store = Store{ .io = t.io, .home = base, .tools = "0" };
    try withTools(a, store);
    // Each reads the metadata of the one before.
    var units: [3]Unit = undefined;
    for (&units, [_]S{ "far", "near", "app" }, 0..) |*unit, name, i| {
        const dir = try join(a, &.{ base, name });
        try tmp.dir.createDirPath(t.io, name);
        try tmp.dir.writeFile(t.io, .{ .sub_path = try join(a, &.{ name, "build.rs" }), .data = "" });
        unit.* = .{ .package = .{ .dir = dir, .name = name, .version = "1.0.0", .checksum = @splat(@intCast(i)) }, .target = .{ .kind = .build, .name = "build", .path = "build.rs" }, .root = try join(a, &.{ dir, "build.rs" }), .crate_name = "build", .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
    }
    units[1].metadata_sources = &.{.{ .script = 0, .links = "far" }};
    units[2].metadata_sources = &.{.{ .script = 1, .links = "near" }};
    const given: host.Output = .{ .digest = @splat(1), .out_dir = "", .ordered = &.{}, .stdout = "", .stderr = "" };
    const outputs = [_]?host.Output{ given, given, null };
    const first = try store.imageBy(a, &units, 2, @splat(2), &outputs, .older);
    try t.expectEqual(0, first.reads.len);
    try t.expectEqualDeep(@as([]const cache.Published, &.{.{ .dir = units[1].package.dir, .checksum = @splat(1) }}), first.published);
    var runs: [4]Digest = .{ first.run, undefined, undefined, undefined };
    const near = &units[1].package;
    const old = near.*;
    for (runs[1..], 0..) |*run, i| {
        near.* = old;
        switch (i) {
            0 => near.checksum = @splat(9),
            1 => near.version = "1.0.1",
            else => near.checksum = null,
        }
        const image = try store.imageBy(a, &units, 2, @splat(2), &outputs, .older);
        try t.expectEqual(@as(usize, if (i == 2) 0 else 1), image.published.len);
        run.* = image.run;
    }
    for (runs, 0..) |x, i| for (runs[0..i]) |y| try t.expect(!std.mem.eql(u8, &x, &y));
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
    var store = Store{ .io = t.io, .home = home, .tools = try hex(a, @splat(4)), .count = 5 };
    try withTools(a, store);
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
    try t.expectEqualDeep(Compiler{ .native = native }, try store.compiled(a, id));
    // A program that a reader no longer takes gave no output that counts.
    try t.expectEqual(null, try store.unread(a));
    try store.settle(a, &.{try hex(a, id)});
    try t.expectEqual(0, try store.unread(a));
    try tmp.dir.deleteFile(t.io, try join(a, &.{ try hex(a, id), try (Compiler{ .native = native }).file(a) }));
    try t.expectEqual(1, try store.unread(a));
    try t.expectError(error.MissingScriptProgram, store.settle(a, &.{try hex(a, id)}));
    try tmp.dir.writeFile(t.io, .{ .sub_path = "made", .data = "native" });
    try (Builder{ .store = store }).adopt(a, id, native, try join(a, &.{ home, "made" }));
    // A later compiler that makes the same bytes uses the first one's program, and so does the one after it.
    var later = store;
    var last = native;
    for ([_]Digest{ @splat(7), @splat(8), @splat(9) }, [_]S{ "native", "native", "changed" }) |digest, bytes| {
        later.earlier, later.native = .{ last, digest };
        try tmp.dir.writeFile(t.io, .{ .sub_path = "made", .data = bytes });
        try (Builder{ .store = later }).adopt(a, id, digest, try join(a, &.{ home, "made" }));
        const by = Compiler{ .native = if (bytes[0] == 'n') native else digest };
        try t.expectEqualDeep(by, (try later.ours(a, id, digest)).?);
        try t.expectEqualStrings(bytes, try Dir.cwd().readFileAlloc(t.io, try later.program(a, id, by), a, .unlimited));
        last = digest;
    }
    const runs = macroProgram(id);
    try t.expectEqual(null, try store.macrosOf(a, id));
    try tmp.dir.createDirPath(t.io, try hex(a, runs));
    const file = try store.program(a, runs, .{ .native = native });
    try Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = "" });
    try t.expectEqualStrings(file, (try store.macrosOf(a, id)).?);
    try tmp.dir.createDirPath(t.io, "script");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "script/build.rs", .data = "fn main() {}" });
    const dir = try join(a, &.{ home, "script" });
    const units = [_]Unit{.{ .package = .{ .dir = dir, .name = "s", .version = "1.0.0" }, .target = .{ .kind = .build, .name = "build", .path = "build.rs" }, .root = try join(a, &.{ dir, "build.rs" }), .crate_name = "build", .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false }};
    const one = try store.imageBy(a, &units, 0, id, &.{}, .older);
    const two = try store.imageBy(a, &units, 0, id, &.{}, .{ .native = native });
    try t.expect(!std.mem.eql(u8, one.library, two.library));
    try t.expect(!std.mem.eql(u8, one.runtime.out_dir, two.runtime.out_dir));
    // What a script before it gave can change under the same key, and both outputs stay.
    var fed = [_]Unit{ units[0], units[0] };
    fed[1].metadata_sources = &.{.{ .script = 0, .links = "x" }};
    var given = [_]?host.Output{ .{ .digest = @splat(1), .out_dir = "", .ordered = &.{}, .stdout = "", .stderr = "" }, null };
    const before = try store.imageBy(a, &fed, 1, id, &given, .older);
    const first = given[0].?;
    var other = [_]host.Output{ first, first, first };
    other[0].digest = @splat(2);
    other[1].out_dir = "/elsewhere";
    other[2].ordered = &.{.{ .metadata = .{ .name = "root", .value = "/r" } }};
    for (other) |o| {
        given[0] = o;
        try t.expect(!std.mem.eql(u8, before.runtime.out_dir, (try store.imageBy(a, &fed, 1, id, &given, .older)).runtime.out_dir));
    }
}

test "rust.host a new macro library keeps the tools and the output directories of scripts" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "zig/lib", "moved/lib", "home" }) |name| try tmp.dir.createDirPath(t.io, name);
    for ([_][2]S{ .{ "worker", "w" }, .{ "shim", "s" }, .{ "shim2", "t" }, .{ "one", "1" }, .{ "two", "2" }, .{ "parents", "p" }, .{ "zig/zig", "z" }, .{ "moved/zig", "z" } }) |file|
        try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    const home = try join(a, &.{ base, "home" });
    const Made = struct {
        fn with(b: A, root: S, library: S, shim: S, zig: S) !Store {
            var from = Parts{ .worker = "worker", .library = library, .shim = shim, .parents = "parents", .zig = zig };
            inline for (comptime std.meta.fieldNames(Parts)) |name| @field(from, name) = try join(b, &.{ root, @field(from, name) });
            return (try Builder.install(b, t.io, try join(b, &.{ root, "home" }), from)).store;
        }
    };
    const one = try Made.with(a, base, "one", "shim", "zig");
    const two = try Made.with(a, base, "two", "shim", "moved");
    try t.expectEqualStrings(one.tools, two.tools);
    try t.expect(!std.mem.eql(u8, try one.expanding(a), try two.expanding(a)));
    try t.expect(!std.mem.eql(u8, one.tools, (try Made.with(a, base, "one", "shim2", "zig")).tools));
    try two.commit(a);
    try t.expectEqualDeep(two, (try Store.open(a, t.io, home)).?);
}
