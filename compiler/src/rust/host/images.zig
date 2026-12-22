//! Compiled build scripts on disk, one directory per module id:
//!   HOME/ready-<scheme>           what a reader uses: compiler and tool digests, how many
//!                                 scripts have outputs, library path and outputs digest
//!   HOME/tools-<tools>/{worker,rustc,macros}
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
        try replace(self.io, try join(a, &.{ self.home, try ready(a) }), try self.text(a));
    }

    /// What `open` reads.
    pub fn text(self: Store, a: A) !S {
        const library = self.published orelse Library{ .root = "", .outputs = "" };
        return std.fmt.allocPrint(a, "{s}\n{s}\n{d}\n{s}\n{s}\n{s}\n{d}\n", .{ try hex(a, self.compiler), self.tools, self.count, library.root, if (self.published == null) "" else library.outputs[library.outputs.len - 64 ..], if (self.native) |digest| try hex(a, digest) else "", self.roots });
    }

    pub fn tool(self: Store, a: A, name: S) !S {
        return join(a, &.{ self.home, try std.mem.concat(a, u8, &.{ "tools-", self.tools }), name });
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

    fn scratch(self: Store, a: A, id: Digest) !S {
        return join(a, &.{ self.home, try hex(a, id), "work" });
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
        cache.add(&h, @embedFile("macros.zig"));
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
            .program = .{ .rustc = rustc },
            // Only `rustc` exists. The sandbox lets the script start nothing else.
            .runtime = .{ .library = self.library, .out_dir = try join(a, &.{ self.home, try hex(a, id), out }), .cargo = try self.tool(a, "cargo"), .rustc_probe = rustc, .rustdoc = try self.tool(a, "rustdoc"), .jobs = 1, .debug_info = true, .opt_level = .@"0", .profile = .debug, .rustflags = &.{} },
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

/// Until the native back end compiles std programs, the installed older
/// compiler links a script from a package written here. That package has no
/// macro crate: macros.zig expands the calls first. And its only build scripts are written here too: each prints
/// what the confined run of a library's own script gave. So compiling it runs
/// no code of a package. A script that needs more is refused by name.
pub const Builder = struct {
    store: Store,
    blaze: S,
    diagnostic: S = "",

    /// Puts the tools beside earlier ones. `Store.commit` makes readers use them. The caller holds HOME/lock.
    pub fn install(a: A, io: std.Io, home: S, blaze: S, worker: S, rustc: S, library: S) !Builder {
        const cwd = Dir.cwd();
        const compiler = try cwd.realPathFileAlloc(io, blaze, a);
        var h = std.crypto.hash.Blake3.init(.{});
        for ([_]S{ worker, rustc, library }) |path| cache.add(&h, &try cache.fileHash(io, cwd, path));
        const tools = try hex(a, cache.finish(&h));
        const store = Store{ .io = io, .home = try cwd.realPathFileAlloc(io, home, a), .compiler = try cache.fileHash(io, cwd, compiler), .tools = tools };
        try cwd.createDirPath(io, try join(a, &.{ store.home, "records" }));
        for ([_]S{ worker, rustc, library }, [_]S{ "worker", "rustc", "macros" }) |from, name| {
            _ = try cwd.updateFile(io, from, cwd, try store.tool(a, name), .{});
        }
        return .{ .store = store, .blaze = compiler };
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

    /// Writes the package that `compile` reads. Later calls need no unit graph.
    /// The programs of the script's macro crates must exist.
    pub fn prepare(self: *Builder, a: A, units: []const Unit, index: usize, keys: []const Digest, outputs: []const ?host.Output) !void {
        const work = try self.store.scratch(a, keys[index]);
        try Dir.cwd().deleteTree(self.store.io, work);
        errdefer Dir.cwd().deleteTree(self.store.io, work) catch |err| std.debug.print("{s}: {t}\n", .{ work, err });
        try self.materialize(a, units, index, work, outputs, keys);
    }

    /// Writes the package of the program that runs the macros of unit `index`.
    pub fn prepareMacros(self: *Builder, a: A, units: []const Unit, index: usize, id: Digest, outputs: []const ?host.Output) !void {
        const work = try self.store.scratch(a, id);
        try Dir.cwd().deleteTree(self.store.io, work);
        errdefer Dir.cwd().deleteTree(self.store.io, work) catch |err| std.debug.print("{s}: {t}\n", .{ work, err });
        try self.materialize(a, units, index, work, outputs, &.{});
    }

    /// The text of a script with its macro calls expanded.
    fn expanded(self: *Builder, a: A, units: []const Unit, index: usize, text: S, outputs: []const ?host.Output, keys: []const Digest) !S {
        const io = self.store.io;
        const cwd = Dir.cwd();
        const unit = units[index];
        var externs: std.ArrayList(S) = .empty;
        for (unit.dependencies) |dep| if (units[dep.unit].target.kind == .proc_macro) try externs.append(a, dep.extern_name);
        if (externs.items.len == 0) return text;
        const script = try macros.Script.parse(a, unit.root, text, unit.edition, externs.items);
        const answers = try a.alloc(S, script.calls.len);
        for (unit.dependencies) |dep| {
            if (units[dep.unit].target.kind != .proc_macro) continue;
            const requests = try script.requests(a, dep.extern_name, try defines(a, io, units, dep.unit, outputs));
            if (requests.len == 0) continue;
            const id = macroProgram(keys[dep.unit]);
            const out = try join(a, &.{ self.store.home, try hex(a, id), "expand" });
            try cwd.deleteTree(io, out);
            try cwd.createDirPath(io, out);
            defer cwd.deleteTree(io, out) catch |err| std.debug.print("{s}: {t}\n", .{ out, err });
            const library = try self.store.tool(a, "macros");
            var runner = host.Runner{ .io = io, .worker = try self.store.tool(a, "worker"), .program = .{ .library = library } };
            errdefer self.diagnostic = runner.diagnostic;
            const env = try std.mem.concat(a, @import("../package/model.zig").Env, &.{ unit.env, &.{.{ .name = "BLAZE_MACRO_HOST", .value = library }} });
            const packet = try host.batch.encode(a, requests, unit.package.dir, null, &.{}, unit.env);
            const ran = try runner.expand(a, try self.store.program(a, id, .older), unit.package.dir, out, env, packet);
            const response = try host.batch.answers(a, ran.stdout, requests);
            var next: usize = 0;
            for (script.calls, answers) |call, *answer| {
                if (!std.mem.eql(u8, call.crate, dep.extern_name)) continue;
                const expansion = switch (response[next]) {
                    .expanded => |e| e,
                    .panicked, .refused => |why| {
                        runner.diagnostic = why;
                        return error.MacroReportedError;
                    },
                    .positions => return error.MacroNeedsPositions,
                };
                for (expansion.diagnostics) |d| if (d.level == .err) {
                    runner.diagnostic = d.message;
                    return error.MacroReportedError;
                };
                answer.* = try macros.spelled(a, expansion, requests[next].spans.len, unit.edition);
                next += 1;
            }
        }
        return script.replaced(a, answers);
    }

    fn defines(a: A, io: std.Io, units: []const Unit, index: usize, outputs: []const ?host.Output) ![]const macros.Macro {
        const unit = units[index];
        const script = unit.build_script orelse return macros.defined(a, io, unit);
        return macros.defined(a, io, try (outputs[script] orelse return error.MissingBuildScriptOutput).apply(a, unit));
    }

    /// Compiles one prepared package. The answer is null, or why the script does
    /// not compile. Calls for different ids may run at the same time.
    pub fn compile(self: *const Builder, a: A, id: Digest) !?S {
        const io = self.store.io;
        const cwd = Dir.cwd();
        const work = try self.store.scratch(a, id);
        defer cwd.deleteTree(io, work) catch |err| std.debug.print("{s}: {t}\n", .{ work, err });
        // Builds share one store and one set of CPU slots, and give up when
        // either stays busy. That says nothing about the script: ask again.
        for (0..300) |_| {
            const run = std.process.run(a, io, .{
                .argv = &.{ self.blaze, "build", ".", "--aot-experimental", "--offline", "--workers", "2", "-o", "program" },
                .cwd = .{ .path = work },
                .stdout_limit = .limited(16 << 20),
                .stderr_limit = .limited(16 << 20),
                .timeout = .{ .duration = .{ .raw = .fromSeconds(900), .clock = .awake } },
            }) catch |err| switch (err) {
                // One slow program does not end the run for the others.
                error.Timeout => return "not compiled within 900 s",
                else => return err,
            };
            const built = try join(a, &.{ work, "program" });
            if (run.term == .exited and run.term.exited == 0 and try exists(io, built)) {
                try cwd.rename(built, cwd, try self.store.program(a, id, .older), io);
                return null;
            }
            const busy = for ([_]S{ "could not reserve CPU slots", "the plain store stopped while committing", "the code store failed" }) |text| {
                if (std.mem.find(u8, run.stderr, text) != null) break true;
            } else false;
            if (!busy) return reason(run.stderr) orelse reason(run.stdout) orelse "no error line";
            try std.Io.sleep(io, .fromSeconds(2), .awake);
        }
        return error.HostCompilerBusy;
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

    fn materialize(self: *Builder, a: A, units: []const Unit, index: usize, work: S, outputs: []const ?host.Output, keys: []const Digest) !void {
        const io = self.store.io;
        const used = try closure(a, units, index);
        // The older compiler checks every body of a workspace member, borrows too,
        // and has false borrow errors. A path outside the workspace it only compiles.
        var outside = std.Io.Writer.Allocating.init(a);
        try outside.writer.writeAll("[workspace]\nexclude = [");
        for (used, 0..) |u, i| if (u and (i != index or units[i].target.kind == .proc_macro)) try outside.writer.print("\"unit{d}\", ", .{i});
        try outside.writer.writeAll("]\n");
        const workspace = outside.written();
        var identity: Identity = .{};
        for (used, 0..) |u, i| {
            if (!u) continue;
            const unit = units[i];
            self.diagnostic = unit.package.name;
            const macro = unit.target.kind == .proc_macro;
            if (macro and i != index) return error.BuildScriptUsesMacroCrate;
            const dir = if (i == index and !macro) try join(a, &.{ work, "script" }) else try std.fmt.allocPrint(a, "{s}/unit{d}", .{ work, i });
            try copy(a, io, unit.package.dir, try join(a, &.{ dir, "package" }));
            for (try host.modules.siblings(a, io, unit)) |from| {
                try copy(a, io, from, try join(a, &.{ dir, std.fs.path.basename(from) }));
            }
            const source = try Dir.cwd().readFileAlloc(io, unit.root, a, .limited(16 << 20));
            // The crate links as an ordinary library, which cannot name the
            // macro interface before it asks for it.
            const text = if (macro)
                if (std.mem.find(u8, source, "extern crate proc_macro;") != null) source else try std.mem.concat(a, u8, &.{ source, "\nextern crate proc_macro;\n" })
            else if (i == index) try self.expanded(a, units, index, try splice(a, io, unit, source), outputs, keys) else source;
            if (text.ptr != source.ptr) {
                if (!std.mem.startsWith(u8, unit.root, unit.package.dir)) return error.OutsideSourceRoot;
                try Dir.cwd().writeFile(io, .{ .sub_path = try std.mem.concat(a, u8, &.{ dir, "/package", unit.root[unit.package.dir.len..] }), .data = text });
            }
            // The written manifest holds only the name and the version.
            var rest = text;
            while (std.mem.find(u8, rest, "env!(\"CARGO_PKG_")) |at| {
                rest = rest[at + "env!(\"CARGO_PKG_".len ..];
                if (!std.mem.startsWith(u8, rest, "NAME\"") and !std.mem.startsWith(u8, rest, "VERSION")) return error.UnsupportedScriptVariable;
            }
            if (i == index) identity = .of(text, unit);
            // Each written script costs the older compiler 30 s, so one that says nothing stays out.
            const output = if (unit.build_script) |script| outputs[script] orelse return error.MissingBuildScriptOutput else null;
            const flag: ?S = if (macro and try asks(a, io, unit.package.dir, "proc_macro")) "proc_macro" else null;
            const again = try repeat(a, io, output, dir, flag);
            if (again) |script| try Dir.cwd().writeFile(io, .{ .sub_path = try join(a, &.{ dir, "outputs.rs" }), .data = script });
            try Dir.cwd().writeFile(io, .{ .sub_path = try join(a, &.{ dir, "Cargo.toml" }), .data = try manifest(a, units, i, again != null, null, "") });
        }
        if (units[index].target.kind == .proc_macro) {
            try Dir.cwd().writeFile(io, .{ .sub_path = try join(a, &.{ work, "main.rs" }), .data = try macros.source(a, try defines(a, io, units, index, outputs)) });
            var out = std.Io.Writer.Allocating.init(a);
            try out.writer.writeAll("[package]\nname = \"macro-program\"\nversion = \"0.0.0\"\nedition = \"2024\"\nbuild = false\nautobins = false\n");
            try out.writer.writeAll(workspace);
            try out.writer.writeAll("[[bin]]\nname = \"macro_program\"\npath = \"main.rs\"\n");
            try dependency(&out.writer, units, .{ .extern_name = "macros", .unit = index }, "");
            return Dir.cwd().writeFile(io, .{ .sub_path = try join(a, &.{ work, "Cargo.toml" }), .data = out.written() });
        }
        // The program itself is the root package, whose sources sit beside its manifest.
        try Dir.cwd().writeFile(io, .{ .sub_path = try join(a, &.{ work, "Cargo.toml" }), .data = try manifest(a, units, index, false, identity, workspace) });
    }
};

/// A build script that prints the flags and variables of `output` again. The
/// written package has another OUT_DIR, so its files are copied to `to` under
/// numbers and written again. It links nothing, so linker directives are refused.
/// `flag` is one that rustc itself would set. Null when nothing is left to say.
fn repeat(a: A, io: std.Io, ran: ?host.Output, to: S, flag: ?S) !?S {
    const own: []const host.directives.Directive = if (flag) |f| &.{.{ .cfg = f }} else &.{};
    const output = ran orelse return if (own.len == 0) null else try repeated(a, own, &.{});
    var dir = try Dir.cwd().openDir(io, output.out_dir, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    var paths: std.ArrayList(S) = .empty;
    while (try walk.next(io)) |item| switch (item.kind) {
        .directory => {},
        // The script is the same text on every system, and rustc takes / on each.
        .file => try paths.append(a, try @import("../paths.zig").slashed(a, item.path)),
        else => return error.UnsupportedHostFile,
    };
    std.mem.sort(S, paths.items, {}, struct {
        fn less(_: void, x: S, y: S) bool {
            return std.mem.lessThan(u8, x, y);
        }
    }.less);
    for (paths.items, 0..) |path, i| {
        _ = try dir.updateFile(io, path, Dir.cwd(), try std.fmt.allocPrint(a, "{s}/files/{d}", .{ to, i }), .{});
    }
    const ordered = try std.mem.concat(a, host.directives.Directive, &.{ own, output.ordered });
    const text = try repeated(a, ordered, paths.items);
    if (paths.items.len != 0) return text;
    for (ordered) |item| switch (item) {
        .cfg, .env => return text,
        .err, .link_arg, .link_lib, .link_search, .metadata, .rerun_path, .rerun_env, .warning, .check_cfg => {},
    };
    return null;
}

/// Whether a condition in a source file of `dir` names `flag`. It may say yes
/// for a comment or a string.
fn asks(a: A, io: std.Io, path: S, flag: S) !bool {
    var dir = try Dir.cwd().openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
    defer dir.close(io);
    var walk = try dir.walk(a);
    defer walk.deinit();
    while (try walk.next(io)) |item| {
        if (item.kind != .file or !std.mem.endsWith(u8, item.path, ".rs")) continue;
        const text = try dir.readFileAlloc(io, item.path, a, .limited(16 << 20));
        defer a.free(text);
        var at: usize = 0;
        while (std.mem.findPos(u8, text, at, "cfg")) |start| {
            at = start + 3;
            const open = std.mem.findScalarPos(u8, text, at, '(') orelse break;
            var depth: usize = 1;
            var end = open + 1;
            while (end < text.len and depth != 0) : (end += 1) switch (text[end]) {
                '(' => depth += 1,
                ')' => depth -= 1,
                else => {},
            };
            var rest = text[open..end];
            while (std.mem.find(u8, rest, flag)) |i| {
                const after = i + flag.len;
                const word = (after < rest.len and (std.ascii.isAlphanumeric(rest[after]) or rest[after] == '_')) or std.ascii.isAlphanumeric(rest[i - 1]) or rest[i - 1] == '_';
                if (!word) return true;
                rest = rest[after - 1 ..];
            }
        }
    }
    return false;
}

fn repeated(a: A, ordered: []const host.directives.Directive, paths: []const S) !S {
    var out = std.Io.Writer.Allocating.init(a);
    const w = &out.writer;
    try w.writeAll("fn main() {\n");
    if (paths.len != 0) try w.writeAll("    let out = std::path::PathBuf::from(std::env::var_os(\"OUT_DIR\").unwrap());\n");
    for (paths, 0..) |path, i| {
        try w.writeAll("    let file = out.join(\"");
        try quoted(w, path);
        try w.print("\");\n    std::fs::create_dir_all(file.parent().unwrap()).unwrap();\n    std::fs::write(file, include_bytes!(\"files/{d}\")).unwrap();\n", .{i});
    }
    for (ordered) |item| {
        const line = switch (item) {
            .cfg => |flag| try std.mem.concat(a, u8, &.{ "cargo:rustc-cfg=", flag }),
            .env => |v| try std.mem.concat(a, u8, &.{ "cargo:rustc-env=", v.name, "=", v.value }),
            .err => return error.BuildScriptDiagnostic,
            .link_arg, .link_lib, .link_search => return error.BuildScriptDependencyLinks,
            .metadata, .rerun_path, .rerun_env, .warning, .check_cfg => continue,
        };
        try w.writeAll("    println!(\"{}\", \"");
        try quoted(w, line);
        try w.writeAll("\");\n");
    }
    try w.writeAll("}\n");
    return out.written();
}

/// The inside of a Rust string literal.
fn quoted(w: *std.Io.Writer, text: S) !void {
    if (!std.unicode.utf8ValidateSlice(text)) return error.InvalidUtf8;
    for (text) |c| switch (c) {
        '"', '\\' => try w.print("\\{c}", .{c}),
        0...0x1f, 0x7f => try w.print("\\x{x:0>2}", .{c}),
        else => try w.writeByte(c),
    };
}

/// What the source of a script can observe of its package at compile time. The
/// compiler keeps what it proved about the library per identity of the program,
/// and proves it again, for 30 s, under a new one. So scripts that cannot tell
/// share one identity.
const Identity = struct {
    named: bool = true,
    features: bool = true,

    fn of(text: S, unit: Unit) Identity {
        // Other files and macros of a library can hold what this text does not.
        const alone = unit.dependencies.len == 0 and std.mem.find(u8, text, "mod ") == null and std.mem.find(u8, text, "include!") == null;
        return .{
            .named = !alone or std.mem.find(u8, text, "CARGO_") != null and std.mem.find(u8, text, "env!") != null,
            .features = !alone or std.mem.find(u8, text, "feature") != null,
        };
    }
};

/// The older compiler loses the bodies of functions that `include!` brings in,
/// so write the included items in place, which is what the macro means there.
/// Only whole lines at the left margin count, so never a macro argument.
fn splice(a: A, io: std.Io, unit: Unit, source: S) !S {
    const start = "include!(\"";
    const end = "\");";
    if (std.mem.find(u8, source, "\n" ++ start) == null) return source;
    var out: std.ArrayList(u8) = .empty;
    var lines = std.mem.splitScalar(u8, source, '\n');
    while (lines.next()) |line| {
        if (std.mem.startsWith(u8, line, start) and std.mem.endsWith(u8, line, end)) {
            const name = line[start.len .. line.len - end.len];
            if (std.fs.path.isAbsolute(name) or std.mem.find(u8, name, "..") != null or std.mem.findAny(u8, name, "\\\"") != null) return error.OutsideSourceRoot;
            const file = try join(a, &.{ std.fs.path.dirname(unit.root).?, name });
            try out.appendSlice(a, try Dir.cwd().readFileAlloc(io, file, a, .limited(16 << 20)));
        } else try out.appendSlice(a, line);
        try out.append(a, '\n');
    }
    return out.items;
}

fn manifest(a: A, units: []const Unit, index: usize, script: bool, program: ?Identity, workspace: S) !S {
    const unit = units[index];
    const root = program != null;
    const named = if (program) |p| p.named else true;
    const features: []const S = if (program == null or program.?.features) unit.features else &.{};
    var out = std.Io.Writer.Allocating.init(a);
    const w = &out.writer;
    if (!std.mem.startsWith(u8, unit.root, unit.package.dir)) return error.OutsideSourceRoot;
    const file = unit.root[unit.package.dir.len + 1 ..];
    for ([_]S{ unit.package.name, unit.package.version, file, unit.crate_name }) |v| {
        if (std.mem.findAny(u8, v, "\"\\\r\n") != null) return error.InvalidScriptPackage;
    }
    try w.print("[package]\nname = \"{s}\"\nversion = \"{s}\"\nedition = \"{s}\"\nbuild = {s}\nautobins = false\nautoexamples = false\nautotests = false\nautobenches = false\n", .{ if (named) unit.package.name else "build-script", if (named) unit.package.version else "0.0.0", unit.edition.name(), if (script) "\"outputs.rs\"" else "false" });
    if (root) {
        try w.print("{s}[[bin]]\nname = \"{s}\"\npath = \"script/package/{s}\"\n", .{ workspace, unit.crate_name, file });
    } else try w.print("[lib]\nname = \"{s}\"\npath = \"package/{s}\"\n", .{ unit.crate_name, file });
    try w.writeAll("[features]\n");
    if (root) {
        try w.writeAll("default = [");
        for (features) |f| if (!std.mem.eql(u8, f, "default")) try w.print("\"{s}\", ", .{f});
        try w.writeAll("]\n");
    }
    for (features) |f| if (!root or !std.mem.eql(u8, f, "default")) try w.print("\"{s}\" = []\n", .{f});
    for (unit.dependencies) |dep| {
        if (unit.target.kind == .build and units[dep.unit].target.kind == .proc_macro) continue;
        try dependency(w, units, dep, if (root) "" else "../");
    }
    return out.written();
}

fn dependency(w: *std.Io.Writer, units: []const Unit, dep: @import("../package/units.zig").Dependency, up: S) !void {
    const d = units[dep.unit];
    try w.print("[dependencies.{s}]\npackage = \"{s}\"\npath = \"{s}unit{d}\"\ndefault-features = false\nfeatures = [", .{ dep.extern_name, d.package.name, up, dep.unit });
    for (d.features) |f| try w.print("\"{s}\", ", .{f});
    try w.writeAll("]\n");
}

fn copy(a: A, io: std.Io, from: S, to: S) !void {
    var source = try Dir.cwd().openDir(io, from, .{ .iterate = true, .follow_symlinks = false });
    defer source.close(io);
    try Dir.cwd().createDirPath(io, to);
    var dest = try Dir.cwd().openDir(io, to, .{});
    defer dest.close(io);
    var walk = try source.walk(a);
    defer walk.deinit();
    while (try walk.next(io)) |item| switch (item.kind) {
        .directory => try dest.createDirPath(io, item.path),
        .file => {
            const name = std.fs.path.basename(item.path);
            // The compiler reads only the manifests written here.
            if (std.mem.eql(u8, name, "Cargo.toml") or std.mem.eql(u8, name, "Cargo.lock") or std.mem.startsWith(u8, name, "rust-toolchain")) continue;
            _ = try source.updateFile(io, item.path, dest, item.path, .{});
        },
        else => return error.UnsupportedHostFile,
    };
}

fn replace(io: std.Io, path: S, text: S) !void {
    var file = try Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
    defer file.deinit(io);
    try file.file.writeStreamingAll(io, text);
    try file.replace(io);
}

fn reason(text: S) ?S {
    var lines = std.mem.tokenizeScalar(u8, text, '\n');
    while (lines.next()) |line| {
        // A stage of the timing report may have the word in its name.
        for ([_]S{ "error: ", "error[" }) |start| if (std.mem.find(u8, line, start)) |at| return line[at..];
    }
    return null;
}

test "rust.host image packages name every library and no macro crate" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    inline for (.{ "tool", "app" }) |name| {
        try tmp.dir.createDirPath(t.io, name);
        try tmp.dir.writeFile(t.io, .{ .sub_path = name ++ "/entry.rs", .data = "const V: &str = env!(\"CARGO_PKG_VERSION\");" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname = 'original'\nbuild = 'other.rs'\n" });
    }
    const tool = Unit{ .package = .{ .dir = try join(a, &.{ base, "tool" }), .name = "a-tool", .version = "1.0.0" }, .target = .{ .kind = .lib, .name = "a_tool", .path = "entry.rs" }, .root = try join(a, &.{ base, "tool", "entry.rs" }), .crate_name = "a_tool", .edition = .rust2015, .features = &.{ "default", "x" }, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
    var script = tool;
    script.package = .{ .dir = try join(a, &.{ base, "app" }), .name = "app", .version = "2.0.0" };
    script.root = try join(a, &.{ base, "app", "entry.rs" });
    script.target.kind = .build;
    script.crate_name = "build_script_build";
    script.dependencies = &.{.{ .extern_name = "helper", .unit = 0 }};
    var units = [_]Unit{ tool, script };
    const store = Store{ .io = t.io, .home = base, .compiler = @splat(1), .tools = "0" };
    var builder = Builder{ .store = store, .blaze = "" };
    const work = try join(a, &.{ base, "work" });
    try builder.materialize(a, &units, 1, work, &.{ null, null }, &.{});
    const root = try tmp.dir.readFileAlloc(t.io, "work/Cargo.toml", a, .limited(4096));
    for ([_]S{ "path = \"script/package/entry.rs\"", "name = \"app\"\nversion = \"2.0.0\"", "[dependencies.helper]\npackage = \"a-tool\"\npath = \"unit0\"", "features = [\"default\", \"x\", ]", "default = [\"x\", ]", "build = false" }) |part| {
        try t.expect(std.mem.find(u8, root, part) != null);
    }
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "work/unit0/package/Cargo.toml", .{}));
    // Sources outside the package and included items reach the written package.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "#[path = \"../shared/configure.rs\"]\nmod configure;\ninclude!(\"part.rs\");\nfn main() {}\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/part.rs", .data = "fn part() {}" });
    try tmp.dir.createDirPath(t.io, "shared");
    var planner = host.modules.Planner{ .a = a, .io = t.io, .compiler = @splat(0) };
    var ids: [2]Digest = undefined;
    for (&ids, [_]S{ "pub fn a() {}", "pub fn b() {}" }) |*id, data| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "shared/configure.rs", .data = data });
        id.* = try planner.next(units[1], &.{@splat(3)}, null);
    }
    try t.expect(!std.mem.eql(u8, &ids[0], &ids[1]));
    try t.expectEqualStrings("shared", std.fs.path.basename((try store.imageBy(a, &units, 1, @splat(2), .older)).reads[0]));
    try builder.materialize(a, &units, 1, work, &.{ null, null }, &.{});
    try tmp.dir.access(t.io, "work/script/shared/configure.rs", .{});
    try t.expect(std.mem.find(u8, try tmp.dir.readFileAlloc(t.io, "work/script/package/entry.rs", a, .limited(4096)), "mod configure;\nfn part() {}\nfn main") != null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "" });
    const made = try store.imageBy(a, &units, 1, @splat(2), .older);
    try t.expectEqual(1, made.reads.len);
    try t.expectEqualStrings(tool.package.dir, made.reads[0]);
    // A script that cannot see its package shares the identity of all such scripts.
    units[1].dependencies = &.{};
    for ([_]struct { S, bool, bool }{
        .{ "fn main() { println!(\"{:?}\", std::env::var(\"CARGO_PKG_NAME\")); }", false, false },
        .{ "fn main() { println!(env!(\"CARGO_PKG_NAME\")); }", true, false },
        .{ "#[cfg(feature = \"x\")] fn main() {}", false, true },
        .{ "mod other; fn main() {}", true, true },
    }) |case| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = case[0] });
        try builder.materialize(a, &units, 1, work, &.{ null, null }, &.{});
        const text = try tmp.dir.readFileAlloc(t.io, "work/Cargo.toml", a, .limited(4096));
        try t.expectEqual(case[1], std.mem.find(u8, text, "name = \"app\"") != null);
        try t.expectEqual(case[2], std.mem.find(u8, text, "\"x\" = []") != null);
    }
    units[1].dependencies = script.dependencies;
    // A library whose own script ran gets a script that repeats what it printed.
    units[0].build_script = 2;
    try tmp.dir.createDirPath(t.io, "ran");
    try tmp.dir.createDirPath(t.io, "wrote/sub");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "wrote/sub/g.rs", .data = "made" });
    const empty = try join(a, &.{ base, "ran" });
    for ([_]struct { []const host.directives.Directive, S, anyerror!S }{
        .{ &.{ .{ .cfg = "k=\"v\"" }, .{ .warning = "w" }, .{ .env = .{ .name = "V", .value = "a\\b" } } }, empty, "fn main() {\n    println!(\"{}\", \"cargo:rustc-cfg=k=\\\"v\\\"\");\n    println!(\"{}\", \"cargo:rustc-env=V=a\\\\b\");\n}\n" },
        .{ &.{.{ .link_lib = "z" }}, empty, error.BuildScriptDependencyLinks },
        .{ &.{}, try join(a, &.{ base, "wrote" }), "fn main() {\n    let out = std::path::PathBuf::from(std::env::var_os(\"OUT_DIR\").unwrap());\n    let file = out.join(\"sub/g.rs\");\n    std::fs::create_dir_all(file.parent().unwrap()).unwrap();\n    std::fs::write(file, include_bytes!(\"files/0\")).unwrap();\n}\n" },
    }) |case| {
        const outputs = [_]?host.Output{ null, null, .{ .digest = @splat(0), .out_dir = case[1], .ordered = case[0], .stderr = "", .stdout = "" } };
        const made_now = builder.materialize(a, &units, 1, work, &outputs, &.{});
        if (case[2]) |text| {
            try made_now;
            try t.expectEqualStrings(text, try tmp.dir.readFileAlloc(t.io, "work/unit0/outputs.rs", a, .limited(4096)));
            try t.expect(std.mem.find(u8, try tmp.dir.readFileAlloc(t.io, "work/unit0/Cargo.toml", a, .limited(4096)), "build = \"outputs.rs\"") != null);
        } else |err| try t.expectError(err, made_now);
    }
    try t.expectError(error.MissingBuildScriptOutput, builder.materialize(a, &units, 1, work, &.{ null, null, null }, &.{}));
    units[0].build_script = null;
    // A macro crate becomes a program of its own and leaves the script's package.
    units[0].target.kind = .proc_macro;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "tool/entry.rs", .data = "#[proc_macro] pub fn m(i: S) -> S { i }\nconst C: bool = cfg!(all(x, proc_macro));" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "fn main() {}" });
    for ([_]struct { usize, S, S, bool }{
        .{ 1, "Cargo.toml", "dependencies", false },
        .{ 0, "Cargo.toml", "[dependencies.macros]\npackage = \"a-tool\"\npath = \"unit0\"", true },
        .{ 0, "main.rs", "macros::r#m", true },
        .{ 0, "unit0/outputs.rs", "cargo:rustc-cfg=proc_macro", true },
        .{ 0, "Cargo.toml", "[workspace]\nexclude = [\"unit0\", ]", true },
        .{ 0, "unit0/package/entry.rs", "extern crate proc_macro;", true },
    }) |case| {
        try tmp.dir.deleteTree(t.io, "work");
        try builder.materialize(a, &units, case[0], work, &.{ null, null }, &.{});
        const text = try tmp.dir.readFileAlloc(t.io, try join(a, &.{ "work", case[1] }), a, .limited(16384));
        try t.expectEqual(case[3], std.mem.find(u8, text, case[2]) != null);
    }
    // A script that would say nothing is not written.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "tool/entry.rs", .data = "#[proc_macro] pub fn m(i: S) -> S { i }\n#[cfg(proc_macro2)] fn proc_macro() {}" });
    try tmp.dir.deleteTree(t.io, "work");
    try builder.materialize(a, &units, 0, work, &.{ null, null }, &.{});
    try t.expectError(error.FileNotFound, tmp.dir.access(t.io, "work/unit0/outputs.rs", .{}));
    try t.expect(std.mem.find(u8, try tmp.dir.readFileAlloc(t.io, "work/unit0/Cargo.toml", a, .limited(4096)), "build = false") != null);
    var user = tool;
    user.dependencies = script.dependencies;
    units[1].dependencies = &.{.{ .extern_name = "user", .unit = 1 }};
    try t.expectError(error.BuildScriptUsesMacroCrate, builder.materialize(a, &.{ units[0], user, units[1] }, 2, work, &.{ null, null, null }, &.{}));
    units[1].dependencies = script.dependencies;
    units[0] = tool;
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/entry.rs", .data = "env!(\"CARGO_PKG_AUTHORS\")" });
    try t.expectError(error.UnsupportedScriptVariable, builder.materialize(a, &units, 1, work, &.{ null, null }, &.{}));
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
    try (Builder{ .store = store, .blaze = "" }).adopt(a, id, native, try join(a, &.{ home, "made" }));
    // Readers have to be told of the second compiler.
    try t.expectEqual(null, try store.compiled(a, id));
    store.native = native;
    try store.commit(a);
    store = (try Store.open(a, t.io, home)).?;
    try t.expectEqual(5, store.count);
    try t.expectEqualDeep(Compiler{ .native = native }, try store.compiled(a, id));
    try tmp.dir.writeFile(t.io, .{ .sub_path = try join(a, &.{ try hex(a, id), "program" }), .data = "older" });
    try t.expectEqualDeep(@as(Compiler, .older), try store.compiled(a, id));
    try tmp.dir.createDirPath(t.io, "script");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "script/build.rs", .data = "fn main() {}" });
    const dir = try join(a, &.{ home, "script" });
    const units = [_]Unit{.{ .package = .{ .dir = dir, .name = "s", .version = "1.0.0" }, .target = .{ .kind = .build, .name = "build", .path = "build.rs" }, .root = try join(a, &.{ dir, "build.rs" }), .crate_name = "build", .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false }};
    const one = try store.imageBy(a, &units, 0, id, .older);
    const two = try store.imageBy(a, &units, 0, id, .{ .native = native });
    try t.expect(!std.mem.eql(u8, one.library, two.library));
    try t.expect(!std.mem.eql(u8, one.runtime.out_dir, two.runtime.out_dir));
}
