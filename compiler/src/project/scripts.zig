//! The outputs of build scripts and the programs of macro crates that a plan needs. A program that stops is made and run
//! once, confined, and every later command reads what it left. What published packages need is kept with their sources
//! in the corpus, all else in ~/.blaze/store/host.
const std = @import("std");
const host = @import("../rust/host/mod.zig");
const session = @import("../rust/session.zig");
const files = @import("files.zig");
const host_program = @import("host_program.zig");
const library = @import("library.zig");
const pool = @import("../fast/work_pool.zig");
const Prober = @import("prober.zig").Prober;
const now = @import("../accel/platform.zig").now;
const below = @import("../rust/paths.zig").below;
const Unit = @import("../rust/package/mod.zig").Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;

/// Why a script has no output, or a macro crate no program.
pub const Refusal = struct { id: S, script: S, err: S, detail: S };

/// A script with an output: `unit` while its plan is at hand, and then whether a system library is missing for it, so
/// that its output is for checking only.
pub const Ran = struct { unit: ?usize, checking: bool = false };

/// Changes with what the store in `home` gives for one id, but not when it gives something for more of them: `Uses` tells that.
pub fn identity(a: A, io: Io, home: S) !S {
    return (try storeOf(a, io, home) orelse return "").makers(a);
}

fn storeOf(a: A, io: Io, home: S) !?host.images.Store {
    return host.images.Store.open(a, io, try path.join(a, &.{ home, "host" }));
}

/// The programs of the store that a plan asked for. While they are the same, so are the outputs that it got.
pub const Uses = struct {
    programs: []const struct { id: [32]u8, by: ?host.images.Compiler } = &.{},
    /// Set when a program was there and its output was not: then any later run can bring it.
    unsettled: ?S = null,

    pub fn current(self: Uses, a: A, io: Io, home: S) !bool {
        return self.same(a, try storeOf(a, io, home) orelse return self.programs.len == 0);
    }

    fn same(self: Uses, a: A, store: host.images.Store) !bool {
        if (self.unsettled) |text| if (!std.mem.eql(u8, text, try store.readyText(a))) return false;
        for (self.programs) |p| if (!std.meta.eql(p.by, try store.compiled(a, p.id))) return false;
        return true;
    }
};

/// A store with the directories that its scripts use.
pub const Place = struct {
    store: host.images.Store,
    records: Io.Dir,
    probes: Io.Dir,

    pub fn open(a: A, store: host.images.Store) !Place {
        const records = try Io.Dir.cwd().createDirPathOpen(store.io, try path.join(a, &.{ store.home, "records" }), .{});
        errdefer records.close(store.io);
        return .{ .store = store, .records = records, .probes = try Io.Dir.cwd().createDirPathOpen(store.io, try path.join(a, &.{ store.home, "probes" }), .{}) };
    }

    /// `corpus` is the store of published packages, and `base` the library.
    fn reruns(p: Place, a: A, corpus: host.images.Store, base: S) !*host.reruns.Reruns {
        const result = try a.create(host.reruns.Reruns);
        const src = try path.join(a, &.{ path.dirname(corpus.home) orelse return error.InvalidHostStore, "src" });
        const dir = try Io.Dir.cwd().createDirPathOpen(p.store.io, try path.join(a, &.{ p.store.home, "reruns" }), .{});
        result.* = .{ .a = a, .io = p.store.io, .dir = dir, .published = try a.dupe(S, &.{ src, base }) };
        return result;
    }

    fn close(p: Place) void {
        p.records.close(p.store.io);
        p.probes.close(p.store.io);
    }

    fn ofImage(p: Place, a: A) !@FieldType(host.Image, "place") {
        return .{ .worker = try p.store.tool(a, "worker"), .records = p.records, .probes = p.probes };
    }
};

/// Whether `unit` lies in the corpus of `store` or in the library in `base`.
fn isPublished(store: host.images.Store, base: S, unit: Unit) bool {
    const corpus = path.dirname(store.home) orelse return false;
    const file = below(corpus, unit.package.dir);
    return (file != null and below("src", file.?) != null) or below(base, unit.package.dir) != null;
}

/// The macro crates that a needed unit can call. One that is only checked needs no program, so an edit makes none.
fn calledMacros(a: A, units: []const Unit, needed: []const bool) ![]const bool {
    const called = try a.alloc(bool, units.len);
    @memset(called, false);
    for (units, needed) |unit, wanted| if (wanted) for (unit.dependencies) |dep| {
        if (units[dep.unit].target.kind == .proc_macro) called[dep.unit] = true;
    };
    return called;
}

fn homes(a: A, published: Place, own: ?Place) ![]const S {
    return if (own) |p| a.dupe(S, &.{ published.store.home, p.store.home }) else a.dupe(S, &.{published.store.home});
}

/// What runs the macros that `units` call. An answer holds the text of the crate that asked, so it lies where the
/// outputs of that crate do.
fn expanders(a: A, published: Place, own: ?Place, base: S, units: []const Unit, ids: []const ?[32]u8, why: []const S) !*const host.expander.Macros {
    const shared = try a.create(host.expander.Macros);
    shared.* = try .stored(a, published.store, published.records, ids);
    shared.why = why;
    const p = own orelse return shared;
    const mine = try a.alloc(bool, units.len);
    for (units, mine) |unit, *yes| yes.* = !isPublished(published.store, base, unit);
    const macros = try a.create(host.expander.Macros);
    macros.* = try .stored(a, p.store, p.records, ids);
    macros.why = why;
    macros.published = published.store;
    shared.own = .{ .macros = macros, .units = mine };
    return shared;
}

/// The three programs that confine a script, and the pinned Zig.
const Tools = struct {
    worker: S,
    macros: S,
    shim: S,
    zig: S,

    /// Beside this program, or those that `published` uses. Null when neither has them.
    fn find(a: A, io: Io, home: S, published: ?host.images.Store) !?Tools {
        const bin = try std.process.executableDirPathAlloc(io, a);
        const t: Tools = .{ .worker = try path.join(a, &.{ bin, "blaze-host-worker" }), .macros = try path.join(a, &.{ bin, "libblaze-macro-host.dylib" }), .shim = try path.join(a, &.{ bin, "blaze-host-tool" }), .zig = try path.join(a, &.{ home, ".local", "zig" }) };
        for ([_]S{ t.worker, t.macros, t.shim }) |file| {
            if (!try files.hasFile(io, file)) break;
        } else return t;
        const store = published orelse return null;
        const chain = try store.toolchain(a) orelse return null;
        return .{ .worker = try store.tool(a, "worker"), .macros = try store.macroLibrary(a), .shim = try path.join(a, &.{ chain.shims, "rustc" }), .zig = chain.zig };
    }

    fn same(t: Tools, a: A, io: Io, store: host.images.Store) !bool {
        const fileHash = @import("../rust/host/cache.zig").fileHash;
        for ([_]S{ t.worker, t.macros, t.shim }, [_]S{ try store.tool(a, "worker"), try store.macroLibrary(a), try store.tool(a, "bin/rustc") }) |file, installed| {
            const there = fileHash(io, .cwd(), installed) catch |err| if (err == error.FileNotFound) return false else return err;
            if (!std.mem.eql(u8, &try fileHash(io, .cwd(), file), &there)) return false;
        }
        for (host.tool_broker.Tools.names) |name| {
            if (!try files.hasFile(io, try store.tool(a, try path.join(a, &.{ "bin", name })))) return false;
        }
        return true;
    }
};

/// What a command makes missing outputs with.
const Making = struct {
    a: A,
    io: Io,
    w: *Io.Writer,
    workers: *pool.WorkPool,
    home: S,
    /// This machine's, with the outputs of its own scripts. Loaded when it is asked for and not there.
    library: ?*const library.Library = null,
    live: Live = undefined,
    cache: host.Cache = undefined,
    prober: Prober = undefined,

    fn directory(m: *const Making) !S {
        const dir = try path.join(m.a, &.{ m.home, ".blaze", "store", "host" });
        try Io.Dir.cwd().createDirPath(m.io, dir);
        return Io.Dir.cwd().realPathFileAlloc(m.io, dir, m.a);
    }

    /// The store in `dir`, whose tools are those that this program came with. Null when it came with none.
    fn install(m: *const Making, dir: S, published: ?host.images.Store) !?host.images.Store {
        const guard = try Io.Dir.cwd().createFile(m.io, try path.join(m.a, &.{ dir, "lock" }), .{ .truncate = false, .lock = .exclusive });
        defer guard.close(m.io);
        const tools = try Tools.find(m.a, m.io, m.home, published) orelse return null;
        const native = try host_program.Compiler.digest(m.a);
        if (try host.images.Store.open(m.a, m.io, dir)) |store| {
            if (store.native != null and std.mem.eql(u8, &store.native.?, &native) and try tools.same(m.a, m.io, store)) return store;
        }
        var store = (try host.images.Builder.install(m.a, m.io, dir, tools.worker, tools.macros, tools.shim, tools.zig)).store;
        store.native = native;
        return store;
    }

    /// Lets readers use `store`, unless another command did it first.
    fn commit(m: *const Making, store: host.images.Store) !void {
        const guard = try Io.Dir.cwd().createFile(m.io, try path.join(m.a, &.{ store.home, "lock" }), .{ .truncate = false, .lock = .exclusive });
        defer guard.close(m.io);
        try store.commit(m.a);
    }

    fn open(m: *Making, published: Place, own: ?Place) !*Live {
        const base = try session.pinned(m.a);
        m.cache = try published.store.cached(m.a, false);
        m.prober = .{ .io = m.io, .source = base, .context = &m.live, .library = Live.probed };
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(&try @import("../store/artifact_cache.zig").compilerId(m.io));
        h.update(base);
        var by: [32]u8 = undefined;
        h.final(&by);
        try m.live.open(m.a, m.io, published, own, &m.cache, &m.prober, by, m.w, true, m.workers);
        return &m.live;
    }
};

/// `store` for a command whose own back end is `native`: it makes again what another one made, and `Store.earlier`
/// tells it which outputs stay.
fn madeBy(store: host.images.Store, native: [32]u8) host.images.Store {
    var result = store;
    if (store.native) |last| if (!std.mem.eql(u8, &last, &native)) {
        result.earlier = last;
    };
    result.native = native;
    return result;
}

/// Reads outputs of earlier runs. It never compiles, and starts only macros, confined, unless it is a command's.
pub const Replay = struct {
    /// Of published packages, and of all without `making`.
    store: host.images.Store,
    cache: host.Cache,
    own: ?Place = null,
    making: ?*Making = null,

    pub fn open(a: A, io: Io, home: S) !?Replay {
        const store = try host.images.Store.open(a, io, try path.join(a, &.{ home, "host" })) orelse return null;
        return .{ .store = store, .cache = try store.cached(a, true) };
    }

    /// For a command, which makes what is missing. Null when nothing here can confine a script.
    pub fn command(a: A, io: Io, corpus: S, home: S, workers: *pool.WorkPool, w: *Io.Writer) !?Replay {
        const making = try a.create(Making);
        making.* = .{ .a = a, .io = io, .w = w, .workers = workers, .home = home };
        var self = try open(a, io, corpus) orelse first: {
            // The library's own scripts run before anything is built on it.
            const dir = try path.join(a, &.{ corpus, "host" });
            try Io.Dir.cwd().createDirPath(io, dir);
            var store = try making.install(dir, null) orelse return null;
            const place = try Place.open(a, store);
            defer place.close();
            const live = try making.open(place, null);
            defer making.cache.store.?.close(io);
            defer live.of_library.deinit();
            try live.libraryScripts();
            for (live.met.items) |r| try w.print("refused {s}: {s}: {s}\n", .{ r.script, r.err, r.detail });
            store.count = live.ran.count();
            try making.commit(store);
            break :first try open(a, io, corpus) orelse return error.CorruptHostStore;
        };
        self.making = making;
        // Programs of another version of our back end are not used, also when the store was filled with them.
        const native = try host_program.Compiler.digest(a);
        self.store = madeBy(self.store, native);
        if (try host.images.Store.open(a, io, try making.directory())) |store| self.own = try .open(a, madeBy(store, native));
        return self;
    }

    pub fn close(self: *Replay) void {
        self.cache.store.?.close(self.store.io);
        if (self.own) |own| own.close();
    }

    /// Directories that generated sources lie in.
    pub fn roots(self: *const Replay, a: A) ![]const S {
        return if (self.own) |own| a.dupe(S, &.{ self.store.home, own.store.home }) else a.dupe(S, &.{self.store.home});
    }

    /// Null for a command: it looks again each time.
    /// `anyerror`, as making an output can load the library, which reads outputs itself.
    pub fn outputs(self: *Replay, a: A, plan: *session.Session.Plan) anyerror!?Uses {
        const Supply = struct {
            a: A,
            store: host.images.Store,
            own: ?Place,
            making: bool,
            base: S,

            pub fn image(s: @This(), units: []const Unit, index: usize, keys: []const [32]u8, _: []const ?host.Output) !?host.Image {
                if (!s.making or isPublished(s.store, s.base, units[index])) return s.store.image(s.a, units, index, keys[index]);
                const own = s.own orelse return null;
                var result = try own.store.image(s.a, units, index, keys[index]) orelse return null;
                result.place = try own.ofImage(s.a);
                return result;
            }

            pub fn refused(_: @This(), _: usize, err: anyerror) !void {
                if (err != error.MissingHostTranscript) return err;
            }
        };
        const base = try session.pinned(a);
        if (self.making != null) if (self.own) |own| {
            self.cache.reruns = try own.reruns(a, self.store, base);
        };
        defer if (self.cache.reruns) |r| {
            r.dir.close(r.io);
            self.cache.reruns = null;
        };
        var found = try self.cache.collect(a, plan.units, plan.needed, Supply{ .a = a, .store = self.store, .own = self.own, .making = self.making != null, .base = base });
        const records = self.cache.store.?;
        const published: Place = .{ .store = self.store, .records = records, .probes = records };
        const making = self.making orelse {
            plan.scripts = found.outputs;
            plan.macros = try expanders(a, published, null, base, plan.units, found.macros, &.{});
            return try self.used(a, found);
        };
        var why: []const S = &.{};
        const called = try calledMacros(a, plan.units, plan.needed);
        if (try self.lacks(a, plan, called, found, base)) {
            const mine = for (plan.units, plan.needed) |unit, needed| {
                if (needed and !isPublished(self.store, base, unit)) break true;
            } else false;
            if (mine) if (try making.install(try making.directory(), self.store)) |store| {
                if (self.own) |old| old.close();
                self.own = try .open(making.a, store);
            };
            const probes: Place = try .open(a, self.store);
            defer probes.close();
            const live = try making.open(probes, if (mine) self.own else null);
            defer making.cache.store.?.close(making.io);
            live.library = making.library orelse blk: {
                const lib = try making.a.create(library.Library);
                lib.* = try .load(making.a, std.heap.smp_allocator, making.io, .{}, making.workers);
                making.library = lib;
                break :blk lib;
            };
            if (mine) making.cache.reruns = try self.own.?.reruns(a, self.store, base);
            defer if (making.cache.reruns) |r| r.dir.close(r.io);
            live.probes = true;
            // Trees that the first look hashed.
            making.cache.hashes = self.cache.hashes;
            found = try live.replay(a, plan.units, plan.needed, called);
            if (making.cache.executions != 0) try making.w.print("  ran {d} build script{s}\n", .{ making.cache.executions, if (making.cache.executions == 1) "" else "s" });
            why = live.why;
            if (mine) try making.commit(self.own.?.store);
        }
        plan.scripts = found.outputs;
        plan.why = why;
        plan.macros = try expanders(a, published, self.own, base, plan.units, found.macros, why);
        return null;
    }

    /// What the store had of the programs that a plan asked for.
    fn used(self: *const Replay, a: A, found: host.Cache.Collected) !Uses {
        var programs: std.ArrayList(std.meta.Elem(@FieldType(Uses, "programs"))) = .empty;
        var unsettled = false;
        for (found.scripts, found.outputs) |script, output| if (script) |id| {
            const by = try self.store.compiled(a, id);
            try programs.append(a, .{ .id = id, .by = by });
            unsettled = unsettled or (by != null and output == null);
        };
        for (found.macros) |crate| if (crate) |digest| {
            const id = host.images.macroProgram(digest);
            try programs.append(a, .{ .id = id, .by = try self.store.compiled(a, id) });
        };
        return .{ .programs = programs.items, .unsettled = if (unsettled) try self.store.readyText(a) else null };
    }

    fn lacks(self: *const Replay, a: A, plan: *const session.Session.Plan, called: []const bool, found: host.Cache.Collected, base: S) !bool {
        for (plan.units, plan.needed, 0..) |unit, needed, i| {
            if (!needed) continue;
            if (unit.build_script) |script| if (found.outputs[script] == null) return true;
            if (!called[i]) continue;
            const id = found.macros[i] orelse return true;
            const store = if (isPublished(self.store, base, unit)) self.store else (self.own orelse return true).store;
            if (try store.macrosOf(a, id) == null) return true;
        }
        return false;
    }
};

/// Makes and runs, confined, the scripts and the macro programs that no store has. `--scripts` does it for the corpus,
/// `blaze check` and `blaze build` for the package at hand.
pub const Live = struct {
    a: A,
    keep: A,
    io: Io,
    w: *Io.Writer,
    published: Place,
    /// For packages that nobody published. Without it all are kept with the published ones.
    own: ?Place,
    cache: *host.Cache,
    /// Why the program at hand was not made.
    diagnostic: S = "",
    refusals: std.AutoArrayHashMapUnmanaged([32]u8, Refusal) = .empty,
    ran: std.AutoArrayHashMapUnmanaged([32]u8, Ran) = .empty,
    /// The refusals that the task at hand met.
    met: std.ArrayList(Refusal) = .empty,
    /// Held while this process makes or runs the script at hand, whose key another task can have too.
    held: ?Io.File = null,
    /// This compiler and the library.
    by: [32]u8,
    /// Something was refused that may work next time.
    passing: bool = false,
    units: []const Unit = &.{},
    /// By unit of the plan at hand: why its script or its macros were refused. Empty where they were not.
    why: []S = &.{},
    id: [32]u8 = undefined,
    out_dir: ?S = null,
    /// False leaves out macro crates that have no program yet and that no script calls.
    compiles_macros: bool,
    compiled: usize = 0,
    /// The pinned library's directory.
    base: S,
    workers: ?*pool.WorkPool,
    library: ?*const library.Library = null,
    of_library: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
    /// Of the library's own scripts. None while those run.
    outputs: []const ?host.Output = &.{},
    /// Whether the library has `outputs`, so that a source can be checked.
    probes: bool = false,

    /// `cache` runs what is missing. `prober` answers what a script asks `rustc`, and `by` names the program it is in.
    pub fn open(l: *Live, keep: A, io: Io, published: Place, own: ?Place, cache: *host.Cache, prober: *const Prober, by: [32]u8, w: *Io.Writer, compiles_macros: bool, workers: ?*pool.WorkPool) !void {
        // The library and the unpacked crates never change under a finished path.
        cache.immutable = true;
        l.* = .{ .a = keep, .keep = keep, .io = io, .w = w, .published = published, .own = own, .cache = cache, .base = try session.pinned(keep), .compiles_macros = compiles_macros, .workers = workers, .by = by };
        cache.runner.probes = .{ .io = io, .dir = published.probes, .compiler = prober.compiler(), .by = by };
        for ([_]?Place{ published, own }) |place| if (place) |p| for ([_]S{ "locks", "refused" }) |name| try Io.Dir.cwd().createDirPath(io, try path.join(keep, &.{ p.store.home, name }));
    }

    pub fn at(l: *const Live, unit: Unit) Place {
        return if (l.own) |own| (if (l.mine(unit)) own else l.published) else l.published;
    }

    fn mine(l: *const Live, unit: Unit) bool {
        return l.own != null and !isPublished(l.published.store, l.base, unit);
    }

    fn known(l: *Live, index: usize, id: [32]u8) !bool {
        const r = l.refusals.get(id) orelse blk: {
            const text = Io.Dir.cwd().readFileAlloc(l.io, try l.refusalFile(index, id), l.keep, .limited(1 << 20)) catch |err| switch (err) {
                error.FileNotFound => return false,
                else => return err,
            };
            const kept = std.json.parseFromSliceLeaky(Refusal, l.keep, text, .{}) catch return error.CorruptHostStore;
            try l.refusals.put(l.keep, id, kept);
            break :blk kept;
        };
        try l.meet(index, r);
        return true;
    }

    /// This compiler refuses the same program again, so it is not asked again.
    fn refusalFile(l: *const Live, index: usize, id: [32]u8) !S {
        const name = try std.fmt.allocPrint(l.a, "{x}-{x}", .{ &id, l.by[0..8] });
        return path.join(l.a, &.{ l.at(l.units[index]).store.home, "refused", name });
    }

    fn meet(l: *Live, index: usize, r: Refusal) !void {
        try l.met.append(l.keep, r);
        l.why[index] = try std.mem.concat(l.a, u8, &.{ r.script, ": ", r.err, if (r.detail.len == 0) "" else ": ", r.detail });
    }

    fn lock(l: *Live, unit: Unit, id: [32]u8) !Io.File {
        const file = try path.join(l.a, &.{ l.at(unit).store.home, "locks", &std.fmt.bytesToHex(id, .lower) });
        return Io.Dir.cwd().createFile(l.io, file, .{ .truncate = false, .lock = .exclusive });
    }

    fn release(l: *Live) void {
        if (l.held) |file| file.close(l.io);
        l.held = null;
    }

    pub fn probed(context: *anyopaque) !?*const library.Library {
        const l: *Live = @ptrCast(@alignCast(context));
        if (!l.probes) return null;
        if (l.library == null) try l.load(l.outputs);
        return l.library;
    }

    pub fn image(l: *Live, units: []const Unit, index: usize, keys: []const [32]u8, outputs: []const ?host.Output) !?host.Image {
        const id = keys[index];
        if (try l.known(index, id)) return null;
        l.release();
        l.held = try l.lock(units[index], id);
        l.units = units;
        l.id = id;
        l.out_dir = null;
        l.diagnostic = "";
        const place = l.at(units[index]);
        const builder: host.images.Builder = .{ .store = place.store };
        var result = try builder.image(l.a, units, index, id) orelse made: {
            const crates = try l.a.alloc(?[32]u8, index + 1);
            for (crates, units[0 .. index + 1], keys[0 .. index + 1]) |*to, unit, key| to.* = if (unit.target.kind == .proc_macro) key else null;
            try l.compile(units, index, id, crates, outputs, try l.script(units[index]));
            break :made try builder.image(l.a, units, index, id) orelse return error.MissingHostProgram;
        };
        result.place = try place.ofImage(l.a);
        l.out_dir = result.runtime.out_dir;
        try l.ran.put(l.keep, id, .{ .unit = index });
        return result;
    }

    /// Compiles unit `index` as program `id`: a script, or the program that runs the macros of a macro crate. What this compiler cannot build is refused by its causes. `crates` are the keys of the macro crates.
    fn compile(l: *Live, units: []const Unit, index: usize, id: [32]u8, crates: []const ?[32]u8, outputs: []const ?host.Output, name: S) !void {
        const place = l.at(units[index]);
        const store = place.store;
        const plan = try session.Session.Plan.init(l.a, units, &.{index});
        const needed_crates = try l.a.alloc(?[32]u8, index + 1);
        for (needed_crates, plan.needed, crates[0 .. index + 1], 0..) |*to, needed, key, i| {
            to.* = if (needed) key else null;
            // A macro crate that has no program is a named gap of the crate that calls it.
            if (i != index and to.* != null and (units[index].target.kind != .proc_macro or l.compiles_macros)) try l.macros(units, i, crates, outputs);
        }
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (l.library == null) try l.load(l.outputs);
        const start = now();
        const dir = path.dirname(try store.program(a, id, .older)).?;
        try Io.Dir.cwd().createDirPath(l.io, dir);
        const stored = try expanders(a, l.published, l.own, l.base, units, needed_crates, &.{});
        const to = try path.join(a, &.{ dir, "new" });
        const compiler: host_program.Compiler = .{ .io = l.io, .library = l.library.?, .code = store.home, .stored = try homes(a, l.published, l.own), .workers = l.workers };
        // The compiler reads real paths.
        var seen: files.Reader.Seen = .{ .a = a, .dir = try Io.Dir.cwd().realPathFileAlloc(l.io, units[index].package.dir, a) };
        if (try compiler.compile(a, units, index, outputs, stored, &seen, to)) |text| {
            var line = Io.Writer.Allocating.init(l.a);
            for (try host_program.causes(a, text), 0..) |cause, i| try line.writer.print("{s}{f}", .{ if (i == 0) "" else "; ", cause });
            l.diagnostic = line.written();
            return error.HostProgramDoesNotCompile;
        }
        if (units[index].target.kind == .build) try Io.Dir.cwd().writeFile(l.io, .{ .sub_path = try path.join(a, &.{ dir, "sources" }), .data = try std.mem.join(a, "\n", seen.files.keys()) });
        try (host.images.Builder{ .store = store }).adopt(a, id, store.native.?, to);
        l.compiled += 1;
        try l.w.print("  {s} in {d:.1} s\n", .{ name, @as(f64, @floatFromInt(now() - start)) / 1e9 });
        try l.w.flush();
    }

    /// Makes the program that runs the macros of unit `index`, unless this run refused it before.
    fn macros(l: *Live, units: []const Unit, index: usize, crates: []const ?[32]u8, outputs: []const ?host.Output) anyerror!void {
        const store = l.at(units[index]).store;
        const id = host.images.macroProgram(crates[index].?);
        const guard = try l.lock(units[index], id);
        defer guard.close(l.io);
        if (try store.ours(l.a, id, store.native.?) != null) return;
        if (try l.known(index, id)) return;
        const unit = units[index];
        const name = try std.fmt.allocPrint(l.keep, "the macros of {s}-{s}", .{ unit.package.name, unit.package.version });
        l.diagnostic = "";
        l.compile(units, index, id, crates, outputs, name) catch |err| return l.stopped(index, id, name, err);
    }

    fn stopped(l: *Live, index: usize, id: [32]u8, name: S, err: anyerror) !void {
        if (err == error.OutOfMemory) return err;
        try l.refuse(index, id, name, err, l.diagnostic);
    }

    /// The library for the scripts to come, with the outputs of its own scripts once those ran.
    pub fn load(l: *Live, outputs: []const ?host.Output) !void {
        // Not `keep`: a probe can ask for the library while the script runs.
        const a = l.of_library.allocator();
        var plan = try library.plan(a, l.io, l.base, .{});
        plan.scripts = outputs;
        const lib = try a.create(library.Library);
        lib.* = try .build(a, std.heap.smp_allocator, l.io, plan, &.{ l.base, l.published.store.home }, l.workers);
        _ = try lib.index(a, std.heap.smp_allocator, if (l.workers) |p| @intCast(p.threadCount()) else 1);
        l.library = lib;
    }

    fn script(l: *Live, unit: Unit) !S {
        return std.fmt.allocPrint(l.keep, "{s}-{s}", .{ unit.package.name, unit.package.version });
    }

    /// Runs the scripts that `targets` need and makes the programs of the macro crates in `programs`.
    pub fn replay(l: *Live, a: A, units: []const Unit, targets: []const bool, programs: []const bool) !host.Cache.Collected {
        l.a = a;
        l.units = units;
        l.why = try a.alloc(S, units.len);
        @memset(l.why, "");
        defer l.release();
        const found = try l.cache.collect(a, units, targets, l);
        l.release();
        for (l.ran.keys(), l.ran.values()) |id, *r| if (r.unit) |i| {
            if (l.cache.reruns) |reruns| if (found.outputs[i]) |output| {
                const name = try path.join(a, &.{ path.dirname(try l.at(units[i]).store.program(a, id, .older)).?, "sources" });
                // Without it nobody knows what the program is made of.
                if (Io.Dir.cwd().readFileAlloc(l.io, name, a, .limited(16 << 20))) |text| {
                    var list: std.ArrayList(S) = .empty;
                    var lines = std.mem.tokenizeScalar(u8, text, '\n');
                    while (lines.next()) |line| try list.append(a, line);
                    try reruns.keep(a, i, units[i], list.items, output.ordered);
                } else |err| if (err != error.FileNotFound) return err;
            };
            r.* = .{ .unit = null, .checking = if (found.outputs[i]) |o| o.without.len != 0 else false };
        };
        for (found.macros, programs, 0..) |key, wanted, i| if (wanted and key != null) try l.macros(units, i, found.macros, found.outputs);
        for (try host.Cache.required(a, units, targets), units, found.outputs, l.why) |need, unit, output, *why| {
            if (need and unit.target.kind == .build and output == null and why.len == 0) why.* = "a script or a macro crate that it needs was refused";
        }
        return found;
    }

    fn refuse(l: *Live, index: usize, id: [32]u8, name: S, err: anyerror, detail: S) !void {
        const r: Refusal = .{ .id = try std.fmt.allocPrint(l.keep, "{x}", .{&id}), .script = name, .err = @errorName(err), .detail = try gist(l.keep, detail) };
        try l.refusals.put(l.keep, id, r);
        try l.meet(index, r);
        // Anything else can go another way next time, and so can what was compiled without it.
        if (err != error.HostProgramDoesNotCompile) l.passing = true;
        if (l.passing) return;
        var file = try Io.Dir.cwd().createFileAtomic(l.io, try l.refusalFile(index, id), .{ .replace = true });
        defer file.deinit(l.io);
        try file.file.writeStreamingAll(l.io, try std.json.Stringify.valueAlloc(l.a, r, .{}));
        try file.replace(l.io);
    }

    /// The end of what a script said, where its reason is.
    fn gist(a: A, said: S) !S {
        var kept: [3]S = @splat("");
        var lines = std.mem.tokenizeAny(u8, said, "\r\n");
        while (lines.next()) |line| {
            if (std.mem.startsWith(u8, line, "note: run with ")) continue;
            kept = .{ kept[1], kept[2], line[0..@min(line.len, 400)] };
        }
        return std.mem.trim(u8, try std.mem.join(a, " | ", &kept), " |");
    }

    pub fn refused(l: *Live, index: usize, err: anyerror) !void {
        _ = l.ran.swapRemove(l.id);
        const detail = if (l.out_dir != null) l.cache.runner.diagnostic else l.diagnostic;
        try l.refuse(index, l.id, try l.script(l.units[index]), err, detail);
        // The recorded files stay as evidence.
        if (err == error.ChangedHostOutput) return;
        if (l.out_dir) |dir| try Io.Dir.cwd().deleteTree(l.io, dir);
    }

    /// Runs the library's own scripts. Later ones compile against, and probe, the library that their package will see.
    pub fn libraryScripts(l: *Live) !void {
        const plan = try library.plan(l.keep, l.io, l.base, .{});
        l.outputs = (try l.replay(l.keep, plan.units, plan.needed, try calledMacros(l.keep, plan.units, plan.needed))).outputs;
        l.probes = true;
        l.library = null;
        _ = l.of_library.reset(.free_all);
    }
};

test "rust.check outputs lie with published sources only when the package is published" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = if (@import("builtin").os.tag == .windows) "C:\\h" else "/h";
    const store: host.images.Store = .{ .io = t.io, .home = try path.join(a, &.{ root, "corpus", "host" }), .tools = "" };
    var unit: Unit = undefined;
    for ([_]struct { []const S, bool }{
        .{ &.{ root, "corpus", "src", "serde-1.0.0" }, true },
        .{ &.{ root, "library", "std" }, true },
        .{ &.{ root, "corpus", "out", "src", "serde-1.0.0" }, false },
        .{ &.{ root, "corpus-src", "x" }, false },
        .{ &.{ root, "app" }, false },
    }) |case| {
        unit.package.dir = try path.join(a, case[0]);
        try t.expectEqual(case[1], isPublished(store, try path.join(a, &.{ root, "library" }), unit));
    }
}

test "rust.check only a macro crate that is called needs a program" {
    const t = std.testing;
    var units: [3]Unit = undefined;
    for (&units) |*u| {
        u.target.kind = .proc_macro;
        u.dependencies = &.{};
    }
    units[2].target.kind = .lib;
    units[2].dependencies = &.{.{ .extern_name = "m", .unit = 0 }};
    const with = try calledMacros(t.allocator, &units, &.{ true, true, true });
    defer t.allocator.free(with);
    try t.expectEqualSlices(bool, &.{ true, false, false }, with);
    const alone = try calledMacros(t.allocator, &units, &.{ true, true, false });
    defer t.allocator.free(alone);
    try t.expectEqualSlices(bool, &.{ false, false, false }, alone);
}

test "rust.check a refused compile is remembered by this compiler, and nothing that may pass next time is" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "refused");
    const store: host.images.Store = .{ .io = t.io, .home = try tmp.dir.realPathFileAlloc(t.io, ".", a), .tools = "" };
    var unit: Unit = undefined;
    unit.package.dir = "/app";
    var why = [_]S{""};
    var cache: host.Cache = undefined;
    const fresh: Live = .{ .a = a, .keep = a, .io = t.io, .w = undefined, .published = .{ .store = store, .records = undefined, .probes = undefined }, .own = null, .cache = &cache, .by = @splat(1), .units = &.{unit}, .why = &why, .compiles_macros = true, .base = "/library", .workers = null };
    var live = fresh;
    try live.refuse(0, @splat(7), "app-1.0.0", error.HostProgramDoesNotCompile, "a cause");
    try live.refuse(0, @splat(8), "app-1.0.0", error.HostScriptTimeout, "");
    // It was compiled without what the last one would have made.
    try live.refuse(0, @splat(9), "app-1.0.0", error.HostProgramDoesNotCompile, "a cause");
    live = fresh;
    why[0] = "";
    try t.expect(try live.known(0, @splat(7)));
    try t.expectEqualStrings("app-1.0.0: HostProgramDoesNotCompile: a cause", why[0]);
    try t.expect(!try live.known(0, @splat(8)));
    try t.expect(!try live.known(0, @splat(9)));
    live = fresh;
    live.by = @splat(2);
    try t.expect(!try live.known(0, @splat(7)));
}

test "project the library is read again only for programs that it asked for" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const native: [32]u8 = @splat(7);
    const store: host.images.Store = .{ .io = t.io, .home = home, .tools = "", .count = 3, .native = native };
    var later = store;
    later.count = 4;
    const Compiler = host.images.Compiler;
    const Program = std.meta.Elem(@FieldType(Uses, "programs"));
    const asked = [_]Program{ .{ .id = @splat(1), .by = .{ .native = native } }, .{ .id = @splat(2), .by = null } };
    const add = struct {
        fn add(mem: A, s: host.images.Store, id: [32]u8, by: Compiler) !void {
            const file = try s.program(mem, id, by);
            try Io.Dir.cwd().createDirPath(s.io, path.dirname(file).?);
            try Io.Dir.cwd().writeFile(s.io, .{ .sub_path = file, .data = "" });
        }
    }.add;
    try add(a, store, @splat(1), .{ .native = native });
    const settled: Uses = .{ .programs = &asked };
    const waiting: Uses = .{ .programs = &asked, .unsettled = try store.readyText(a) };
    try t.expect(try settled.same(a, store) and try waiting.same(a, store));
    // Another crate's script has run.
    try add(a, store, @splat(3), .{ .native = native });
    try t.expectEqualStrings(try store.makers(a), try later.makers(a));
    try t.expect(try settled.same(a, later) and !try waiting.same(a, later));
    // One that the library waits for.
    try add(a, store, @splat(2), .{ .native = native });
    try t.expect(!try settled.same(a, later));
}
