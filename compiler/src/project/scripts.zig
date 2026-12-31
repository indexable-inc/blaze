//! The outputs of build scripts and the programs of macro crates that a plan needs. A program that stops is made and
//! run once, confined, and every later command reads what it left. What published packages need is kept with their
//! sources in the corpus, all else in ~/.blaze/store/host.
const std = @import("std");
const Arena = @import("../fast/arena.zig");
const host = @import("../rust/host/mod.zig");
const session = @import("../rust/session.zig");
const files = @import("files.zig");
const inputs = @import("inputs.zig");
const replay = @import("replay.zig");
const Replay = replay.Replay;
const Place = replay.Place;
const isPublished = replay.isPublished;
const homes = replay.homes;
const expanders = replay.expanders;
const host_program = @import("host_program.zig");
const library = @import("library.zig");
const pool = @import("../fast/work_pool.zig");
const Prober = @import("prober.zig").Prober;
const Options = package.Options;
const machine = package.machine;
const now = @import("../accel/platform.zig").now;
const processor = @import("../accel/platform.zig").processor;
const Unit = package.Unit;
const Io = std.Io;
const S = []const u8;
const A = std.mem.Allocator;
const path = std.fs.path;

/// Why a script has no output, or a macro crate no program.
pub const Refusal = host.images.Refusal;
const package = @import("../rust/package/mod.zig");
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const crypto = std.crypto;

/// A script with an output: `unit` while its plan is at hand, and then whether a system library is missing for it, so
/// that its output is for checking only.
pub const Ran = struct { unit: ?usize, checking: bool = false };

/// The macro crates that a needed unit can call. One that is only checked needs no program, so an edit makes none.
fn calledMacros(a: A, units: []const Unit, needed: []const bool) ![]bool {
    const called = try a.alloc(bool, units.len);
    @memset(called, false);
    for (units, needed) |unit, wanted| {
        if (wanted) {
            for (unit.dependencies) |dep| {
                if (units[dep.unit].target.kind == .proc_macro) called[dep.unit] = true;
            }
        }
    }
    return called;
}

/// The tools installed beside this program, without fetching the pinned Zig toolchain yet.
fn beside(a: A, io: Io, home: S) !?host.images.Parts {
    return whole(io, try host.images.Parts.beside(a, io, home));
}

/// `parts`, or null when one of the files is not there. Zig can be fetched.
fn whole(io: Io, parts: host.images.Parts) !?host.images.Parts {
    if (!try host.images.usableFile(io, parts.worker, .execute)) return null;
    for ([_]S{ parts.library, parts.shim, parts.parents }) |file| {
        if (!try host.images.usableFile(io, file, .read)) return null;
    }
    return parts;
}

/// Ensures the pinned Zig toolchain exists for `parts`. Null where this platform has no pinned Zig.
fn provision(a: A, io: Io, parts: host.images.Parts, w: *Io.Writer) !?host.images.Parts {
    const zig = inputs.zig orelse return null;
    try inputs.need(a, io, zig, parts.zig, w);
    if (!try zigPresent(a, io, parts.zig)) return error.MissingScriptCompiler;
    return parts;
}

/// The tools of `store` with this blaze's worker. The pinned compiler takes the place of one that cannot be reached.
fn usable(a: A, io: Io, home: S, store: host.images.Store) !?host.images.Parts {
    var parts = try host.images.Parts.installed(a, store) orelse return null;
    if (!try zigPresent(a, io, parts.zig)) parts.zig = try host.images.Parts.compiler(a, home);
    return whole(io, parts);
}

fn zigPresent(a: A, io: Io, root: S) !bool {
    for ([_]struct { S, Io.File.Kind }{ .{ "zig", .file }, .{ "lib", .directory } }) |part| {
        const name, const kind = part;
        const file = try path.join(a, &.{ root, name });
        const stat = Io.Dir.cwd().statFile(io, file, .{ .follow_symlinks = false }) catch |err|
            return switch (err) {
                error.FileNotFound,
                error.NotDir,
                error.AccessDenied,
                error.PermissionDenied,
                error.SymLinkLoop,
                => false,
                else => err,
            };
        if (stat.kind != kind) return false;
        if (@import("builtin").os.tag != .windows) {
            Io.Dir.cwd().access(io, file, .{ .read = true, .execute = true }) catch |err| switch (err) {
                error.AccessDenied, error.PermissionDenied, error.FileNotFound, error.SymLinkLoop => return false,
                else => return err,
            };
        }
    }
    return true;
}

/// The tools beside this program.
pub fn tools(a: A, io: Io, home: S, w: *Io.Writer) !host.images.Parts {
    const parts = try beside(a, io, home) orelse return error.MissingScriptTools;
    return try provision(a, io, parts, w) orelse error.NoPinnedZig;
}

/// What a command makes missing outputs with.
const Making = struct {
    a: A,
    io: Io,
    w: *Io.Writer,
    workers: *pool.WorkPool,
    home: S,
    /// This machine's, with the outputs of its own scripts. Loaded when it is asked for and not there.
    library: ?*const library.Library = null,
    /// `library`, when this loaded it. Who made this writes what was learned.
    loaded: ?*library.Library = null,
    live: Live = undefined,
    cache: host.Cache = undefined,
    prober: Prober = undefined,

    fn directory(m: *const Making) !S {
        const dir = try path.join(m.a, &.{ m.home, ".blaze", "store", "host" });
        try Io.Dir.cwd().createDirPath(m.io, dir);
        return Io.Dir.cwd().realPathFileAlloc(m.io, dir, m.a);
    }

    /// What the last command for `what` read, a directory or a name of ours. Two that share a file read more, not
    /// wrong.
    fn knownOf(a: A, io: Io, home: S, what: S) !*host.known.Known {
        var name: [32]u8 = undefined;
        crypto.hash.Blake3.hash(what, &name, .{});
        const known = try a.create(host.known.Known);
        known.* = try .open(
            a,
            io,
            try fmt.allocPrint(a, "{s}/.blaze/store/hashes-1/{x:0>3}", .{
                home,
                mem.readInt(u16, name[0..2], .little) % (1 << 12),
            }),
        );
        return known;
    }

    /// The store in `dir` with `parts` as its tools.
    fn installParts(
        m: *const Making,
        dir: S,
        parts: host.images.Parts,
        known: ?*host.known.Known,
    ) !host.images.Store {
        const guard = try Io.Dir.cwd().createFile(m.io, try path.join(m.a, &.{ dir, "lock" }), .{
            .truncate = false,
            .lock = .exclusive,
        });
        defer guard.close(m.io);
        const native = try host_program.Compiler.digest(m.a);
        if (try host.images.Store.open(m.a, m.io, dir)) |found| {
            var store = found;
            store.known = known;
            if (store.native != null and mem.eql(u8, &store.native.?, &native) and try parts.same(m.a, store)) {
                return store;
            }
        }
        var store = (try host.images.Builder.install(m.a, m.io, dir, parts)).store;
        store.native = native;
        store.known = known;
        return store;
    }

    /// Lets readers use `store`, unless a populated corpus was published first.
    fn commit(m: *const Making, store: host.images.Store) !void {
        const guard = try Io.Dir.cwd().createFile(m.io, try path.join(m.a, &.{ store.home, "lock" }), .{
            .truncate = false,
            .lock = .exclusive,
        });
        defer guard.close(m.io);
        if (try host.images.Store.open(m.a, m.io, store.home)) |current| if (current.roots != 0) return;
        try store.commit(m.a);
    }

    fn open(m: *Making, published: Place, own: ?Place) !*Live {
        const base = try session.pinned(m.a);
        m.cache = try published.store.cached(m.a, false);
        m.prober = .{ .io = m.io, .source = base, .context = &m.live, .library = Live.probed };
        var h = crypto.hash.Blake3.init(.{});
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
    if (store.native) |last| {
        if (!mem.eql(u8, &last, &native)) {
            result.earlier = last;
        }
    }
    result.native = native;
    return result;
}

/// The outputs for a command, which makes what is missing.
pub const Command = struct {
    script_inputs: ?*@import("../rust/host/script_inputs.zig").Report = null,
    /// Target build configuration for non-host build scripts.
    build: host.images.Build = .{},
    /// Of published packages.
    published: Replay,
    own: ?Place = null,
    /// What scripts run with: the tools beside this program, or else what is `usable` of the published store. Their Zig
    /// can still be missing.
    wanted: ?host.images.Parts,
    making: *Making,
    /// A published macro crate without a stored program is a named fault, and not made. That can take minutes a crate.
    stored_macros: bool = false,

    /// Whether a store lacks its toolchain metadata or worker binary, so replay itself cannot succeed.
    fn brokenStore(a: A, store: host.images.Store) !bool {
        if (try host.images.Parts.installed(a, store) == null) return true;
        return !try host.images.usableFile(store.io, try store.tool(a, "worker"), .read);
    }

    /// A platform without a Zig pin can replay outputs but cannot replace the tools. With a pin, only a broken
    /// store or a script that must run needs to fetch Zig.
    fn stale(a: A, store: host.images.Store, wanted: ?host.images.Parts, has_pin: bool) !bool {
        if (!has_pin) return false;
        const parts = wanted orelse return false;
        if (try brokenStore(a, store)) return true;
        if (!try zigPresent(a, store.io, parts.zig) or try parts.same(a, store)) return false;
        // Only an upgrade needs the whole library. Installation measures it again under the store lock.
        var scratch: Arena = .init(heap.smp_allocator);
        defer scratch.deinit();
        _ = host.tool_broker.Tools.measure(scratch.allocator(), store.io, parts.zig) catch |err| switch (err) {
            error.UnsupportedHostFile,
            error.HostTreeTooLarge,
            error.AccessDenied,
            error.PermissionDenied,
            error.FileNotFound,
            error.NotDir,
            error.SymLinkLoop,
            => return false,
            else => return err,
        };
        return true;
    }

    /// An ordinary store (`roots == 0`) that is `stale` needs reinstallation; a populated corpus (`roots != 0`) keeps
    /// its `ready` file intact for readers and upgrades tools on demand in `outputs`.
    fn staleOrdinary(a: A, store: host.images.Store, wanted: ?host.images.Parts, has_pin: bool) !bool {
        return store.roots == 0 and try stale(a, store, wanted, has_pin);
    }

    /// Keep the `ready` file intact for readers. Swap the in-memory store only after its replacement opens.
    fn swapPublished(making: *const Making, target: *Replay, ready: host.images.Parts) !void {
        var store = try making.installParts(target.store.home, ready, target.store.known);
        store.roots = target.store.roots;
        const next: Replay = .{ .store = store, .cache = try store.cached(making.a, true) };
        target.close();
        target.* = next;
    }

    fn replacePublished(making: *const Making, target: *Replay, parts: host.images.Parts) !void {
        const ready = try provision(making.a, making.io, parts, making.w) orelse return;
        try swapPublished(making, target, ready);
    }

    /// Runs scripts with `parts` from now on. With `mine` the plan needs units of the workspace, so its store gets them
    /// too. The published store can still have other tools when it is a populated corpus, or when Zig was missing in
    /// `open`. Its `ready` stays, so it changes only in memory.
    fn use(self: *Command, parts: host.images.Parts, mine: bool) !void {
        const making = self.making;
        if (!try parts.same(making.a, self.published.store)) try swapPublished(making, &self.published, parts);
        if (!mine) return;
        const known = self.published.store.known;
        const next = try Place.open(making.a, try making.installParts(try making.directory(), parts, known));
        if (self.own) |old| old.close();
        self.own = next;
    }

    /// Null when nothing here can confine a script.
    pub fn open(a: A, io: Io, corpus: S, home: S, workers: *pool.WorkPool, w: *Io.Writer) !?Command {
        const known = try Making.knownOf(a, io, home, "tools");
        const making = try a.create(Making);
        making.* = .{ .a = a, .io = io, .w = w, .workers = workers, .home = home };
        const dir = try path.join(a, &.{ corpus, "host" });
        var opened = try Replay.open(a, io, corpus, known);
        errdefer if (opened) |*replayed| replayed.close();
        // Fetches no Zig, which a command that only reads outputs does not need.
        const wanted = try beside(a, io, home) orelse
            if (opened) |replayed| try usable(a, io, home, replayed.store) else null;
        if (opened) |*replayed| {
            if (try staleOrdinary(a, replayed.store, wanted, inputs.zig != null)) {
                replayed.close();
                opened = null;
            } else if (wanted) |parts| {
                if (replayed.store.roots != 0 and try brokenStore(a, replayed.store)) {
                    try replacePublished(making, replayed, parts);
                }
            }
        }
        var published = opened orelse first: {
            // The library's own scripts run before anything is built on it.
            const ready = try provision(a, io, wanted orelse return null, w) orelse return null;
            try Io.Dir.cwd().createDirPath(io, dir);
            var store = try making.installParts(dir, ready, known);
            if (store.roots != 0) break :first Replay{ .store = store, .cache = try store.cached(a, true) };
            const place = try Place.open(a, store);
            defer place.close();
            const live = try making.open(place, null);
            defer making.cache.store.?.close(io);
            defer live.of_library.deinit();
            try live.libraryScripts();
            for (live.met.items) |r| try w.print("refused {s}: {s}: {s}\n", .{ r.script, r.err, r.detail });
            store.count = live.ran.count();
            try making.commit(store);
            break :first Replay{ .store = store, .cache = try store.cached(a, true) };
        };
        // Ownership transferred from `opened` to `published`.
        opened = null;
        errdefer published.close();
        // Programs of another version of our back end are not used, also when the store was filled with them.
        const native = try host_program.Compiler.digest(a);
        published.store = madeBy(published.store, native);
        var self: Command = .{ .published = published, .wanted = wanted, .making = making };
        errdefer if (self.own) |own| own.close();
        if (try host.images.Store.open(a, io, try making.directory())) |found| {
            var store = madeBy(found, native);
            store.known = known;
            if (store.macro_files == null) try store.bring(a, try self.published.store.macroFiles());
            self.own = try .open(a, store);
        }
        try known.keep();
        return self;
    }

    pub fn close(self: *Command) void {
        self.published.close();
        if (self.own) |own| own.close();
    }

    /// Directories that generated sources lie in.
    pub fn roots(self: *const Command, a: A) ![]const S {
        return homes(a, self.published.place(), self.own);
    }

    /// Gives `plan` its outputs, after making those that no store has.
    /// `anyerror`, as making an output can load the library, which reads outputs itself.
    pub fn outputs(self: *Command, a: A, plan: *session.Plan) anyerror!void {
        return self.outputsWith(a, plan, provision);
    }

    const Workspace = enum { none, answers, tools };

    fn workspace(
        store: host.images.Store,
        base: S,
        plan: *const session.Plan,
        required: []const bool,
        called: []const bool,
    ) Workspace {
        var local = false;
        var macros = false;
        for (plan.units, plan.needed, required, called) |unit, target, needed, macro| {
            if (!target and !needed) continue;
            const here = !isPublished(store, base, unit);
            local = local or here;
            if (!needed) continue;
            if ((unit.target.kind == .build or macro) and here) return .tools;
            macros = macros or macro;
            // A script can call a macro that no target names.
            for (unit.dependencies) |dep| {
                const other = plan.units[dep.unit];
                if (other.target.kind != .proc_macro) continue;
                if (!isPublished(store, base, other)) return .tools;
                macros = true;
            }
        }
        // Macro answers contain source from the caller, even across a re-export.
        return if (local and macros) .answers else .none;
    }

    fn outputsWith(self: *Command, a: A, plan: *session.Plan, comptime ensure: anytype) anyerror!void {
        const Supply = struct {
            a: A,
            store: host.images.Store,
            own: ?Place,
            base: S,
            units: []const Unit,
            build: host.images.Build,
            w: *Io.Writer,

            pub fn image(s: @This(), units: []const Unit, index: usize, before: host.Cache.Before) !?host.Image {
                const id = before.keys[index];
                if (isPublished(s.store, s.base, units[index])) {
                    return s.store.image(s.a, units, index, id, before.outputs, s.build);
                }
                const own = s.own orelse return null;
                var result = try own.store.image(s.a, units, index, id, before.outputs, s.build) orelse return null;
                result.place = try own.ofImage(s.a);
                return result;
            }

            pub fn answers(s: @This(), units: []const Unit, index: usize, asks: [32]u8, _: host.Cache.Before) !?[32]u8 {
                const store = if (isPublished(s.store, s.base, units[index]))
                    s.store
                else
                    (s.own orelse return null).store;
                return store.answers(s.a, asks);
            }

            pub fn refused(s: @This(), index: usize, err: anyerror) !void {
                // `Live` runs either again.
                if (err == error.MissingHostTranscript or err == error.ChangedHostOutput) return;
                try s.w.print("the stored output of {s} is refused\n", .{s.units[index].root});
                return err;
            }
        };
        const known = try Making.knownOf(
            self.making.a,
            self.making.io,
            self.making.home,
            if (plan.printed) |p| p.dir else "",
        );
        if (path.dirname(self.published.store.home)) |corpus| {
            known.published = try path.join(self.making.a, &.{ corpus, "src" });
        }
        self.published.store.known = known;
        self.published.cache.known = known;
        self.published.cache.script_inputs = self.script_inputs;
        const base = try session.pinned(a);
        const called = try calledMacros(a, plan.units, plan.needed);
        const required = try host.Cache.required(a, plan.units, plan.needed);
        const usage = workspace(self.published.store, base, plan, required, called);
        const mine = usage != .none;
        if (self.own) |*own| {
            own.store.known = known;
            if (usage == .tools and try stale(a, own.store, self.wanted, inputs.zig != null)) {
                own.close();
                self.own = null;
            }
        }
        var effective_build = self.build;
        var rerun_scopes: ?[]const ?[32]u8 = null;
        if (effective_build.goal != .build) {
            const reached = try host.images.targetReachable(a, plan.units, plan.needed);
            effective_build.target_units = reached;
            rerun_scopes = try host.images.targetScriptScopes(a, plan.units, reached, effective_build);
        }
        var found = collect: {
            const reruns = if (self.own) |own| try own.reruns(a, self.published.store, base) else null;
            defer if (reruns) |r| r.dir.close(r.io);
            if (reruns) |r| r.scopes = rerun_scopes;
            self.published.cache.reruns = reruns;
            defer self.published.cache.reruns = null;
            break :collect try self.published.cache.collectRequired(a, plan.units, required, Supply{
                .a = a,
                .store = self.published.store,
                .own = self.own,
                .base = base,
                .units = plan.units,
                .build = effective_build,
                .w = self.making.w,
            });
        };
        const making = self.making;
        var why: []const S = &.{};
        if (self.stored_macros) {
            for (called, plan.units) |*yes, unit| {
                yes.* = yes.* and !isPublished(self.published.store, base, unit);
            }
        }
        if (try self.lacks(a, plan, called, found, base)) {
            const hashes = self.published.cache.hashes;
            // A store without all of its tools can have the worker of another blaze, which reads other limits.
            const wanted = self.wanted orelse return error.MissingScriptTools;
            const parts = try ensure(making.a, making.io, wanted, making.w) orelse return error.NoPinnedZig;
            try self.use(parts, mine);
            const probes: Place = try .open(a, self.published.store);
            defer probes.close();
            const live = try making.open(probes, if (mine) self.own else null);
            defer making.cache.store.?.close(making.io);
            live.library = making.library orelse blk: {
                const lib = try making.a.create(library.Library);
                lib.* = try .load(making.a, heap.smp_allocator, making.io, .own, making.workers);
                making.library = lib;
                making.loaded = lib;
                break :blk lib;
            };
            if (mine) {
                const live_reruns = try self.own.?.reruns(a, self.published.store, base);
                live_reruns.scopes = rerun_scopes;
                making.cache.reruns = live_reruns;
            }
            defer if (making.cache.reruns) |r| r.dir.close(r.io);
            live.probes = true;
            live.build = effective_build;
            // Trees that the first look hashed.
            making.cache.hashes = hashes;
            making.cache.script_inputs = self.script_inputs;
            found = try live.replay(a, plan.units, plan.needed, called);
            if (making.cache.executions != 0) {
                try making.w.print("  ran {d} build script{s}\n", .{
                    making.cache.executions,
                    if (making.cache.executions == 1) "" else "s",
                });
            }
            why = live.why;
            if (mine) try making.commit(self.own.?.store);
        } else if (usage == .answers and self.own == null) {
            // With the program already published, only the caller's records need a home. No Zig or ready file.
            self.own = try Place.open(making.a, .{
                .io = making.io,
                .home = try making.directory(),
                .tools = self.published.store.tools,
                .macro_files = try self.published.store.macroFiles(),
            });
        }
        plan.scripts = found.outputs;
        plan.why = why;
        plan.macros = try expanders(a, self.published.place(), self.own, base, plan.units, found.macros, why, null);
        try known.keep();
    }

    fn lacks(
        self: *const Command,
        a: A,
        plan: *const session.Plan,
        called: []const bool,
        found: host.Cache.Collected,
        base: S,
    ) !bool {
        for (plan.units, plan.needed, 0..) |unit, needed, i| {
            if (!needed) continue;
            if (unit.build_script) |script| if (found.outputs[script] == null) return true;
            if (!called[i]) continue;
            const id = found.macros[i] orelse return true;
            const store = if (isPublished(self.published.store, base, unit))
                self.published.store
            else
                (self.own orelse return true).store;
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
    /// Nanoseconds that compiling took, and of processor time.
    compiling: [2]u64 = @splat(0),
    /// `now` when the program at hand began to compile, for a thread that ends one that takes for ever. Else 0.
    since: std.atomic.Value(u64) = .init(0),
    /// The pinned library's directory.
    base: S,
    workers: ?*pool.WorkPool,
    library: ?*const library.Library = null,
    of_library: Arena = .init(heap.smp_allocator),
    /// Of the library's own scripts. None while those run.
    outputs: []const ?host.Output = &.{},
    /// Target build configuration for non-host build scripts.
    build: host.images.Build = .{},
    /// Whether the library has `outputs`, so that a source can be checked.
    probes: bool = false,
    /// By the other systems that `prepare` met.
    others: std.StringArrayHashMapUnmanaged(struct {
        outputs: []const ?host.Output,
        library: ?*const library.Library = null,
    }) = .empty,

    /// `cache` runs what is missing. `prober` answers what a script asks `rustc`. `by` names this program, whose
    /// refusals to compile a script are its own.
    pub fn open(
        l: *Live,
        keep: A,
        io: Io,
        published: Place,
        own: ?Place,
        cache: *host.Cache,
        prober: *const Prober,
        by: [32]u8,
        w: *Io.Writer,
        compiles_macros: bool,
        workers: ?*pool.WorkPool,
    ) !void {
        // The library and the unpacked crates never change under a finished path.
        cache.immutable = true;
        l.* = .{
            .a = keep,
            .keep = keep,
            .io = io,
            .w = w,
            .published = published,
            .own = own,
            .cache = cache,
            .base = try session.pinned(keep),
            .compiles_macros = compiles_macros,
            .workers = workers,
            .by = by,
        };
        cache.runner.probes = prober.records(published.probes);
        for ([_]?Place{ published, own }) |place| {
            if (place) |p| {
                for ([_]S{ "locks", "refused" }) |name| {
                    try Io.Dir.cwd().createDirPath(io, try path.join(keep, &.{ p.store.home, name }));
                }
            }
        }
    }

    pub fn at(l: *const Live, unit: Unit) Place {
        return if (l.own) |own| (if (l.mine(unit)) own else l.published) else l.published;
    }

    fn mine(l: *const Live, unit: Unit) bool {
        return l.own != null and !isPublished(l.published.store, l.base, unit);
    }

    fn refusedBefore(l: *Live, index: usize, id: [32]u8) !bool {
        const r = l.refusals.get(id) orelse blk: {
            const text = Io.Dir.cwd().readFileAlloc(
                l.io,
                try l.refusalFile(index, id),
                l.keep,
                .limited(1 << 20),
            ) catch |err| switch (err) {
                error.FileNotFound => return false,
                else => return err,
            };
            const kept = std.json.parseFromSliceLeaky(Refusal, l.keep, text, .{}) catch return error.CorruptHostStore;
            try l.refusals.put(l.keep, id, kept);
            break :blk kept;
        };
        try l.meet(index, id, r);
        return true;
    }

    /// This compiler refuses the same program again, so it is not asked again.
    fn refusalFile(l: *const Live, index: usize, id: [32]u8) !S {
        const name = try fmt.allocPrint(l.a, "{x}-{x}", .{ &id, l.by[0..8] });
        return path.join(l.a, &.{ l.at(l.units[index]).store.home, "refused", name });
    }

    fn meet(l: *Live, index: usize, id: [32]u8, r: Refusal) !void {
        try l.met.append(l.keep, r);
        try l.at(l.units[index]).store.refuse(l.a, id, r);
        l.why[index] = try host.causes.describe(l.a, r.script, r.err, r.detail);
    }

    fn lock(l: *Live, unit: Unit, id: [32]u8) !Io.File {
        const file = try path.join(l.a, &.{ l.at(unit).store.home, "locks", &fmt.bytesToHex(id, .lower) });
        return Io.Dir.cwd().createFile(l.io, file, .{ .truncate = false, .lock = .exclusive });
    }

    fn release(l: *Live) void {
        if (l.held) |file| file.close(l.io);
        l.held = null;
    }

    pub fn probed(context: *anyopaque, target: S) !?*const library.Library {
        const l: *Live = @ptrCast(@alignCast(context));
        if (!l.probes) return null;
        if (mem.eql(u8, target, machine)) {
            if (l.library == null) l.library = try l.load(.own, l.outputs);
            return l.library;
        }
        const other = l.others.getPtr(target) orelse return error.UnsupportedProbeTarget;
        if (other.library == null) other.library = try l.load(.to(target), other.outputs);
        return other.library;
    }

    pub fn image(l: *Live, units: []const Unit, index: usize, before: host.Cache.Before) !?host.Image {
        const id = before.keys[index];
        if (!try l.begin(units, index, id)) return null;
        const place = l.at(units[index]);
        const builder: host.images.Builder = .{ .store = place.store };
        var result = try builder.image(l.a, units, index, id, before.outputs, l.build) orelse made: {
            // One that calls macros was made to know its answers.
            _ = try l.compile(units, index, id, null, before.macros, before.outputs, try l.script(units[index]));
            break :made try builder.image(l.a, units, index, id, before.outputs, l.build) orelse
                return error.MissingHostProgram;
        };
        result.place = try place.ofImage(l.a);
        l.out_dir = result.runtime.out_dir;
        try l.ran.put(l.keep, id, .{ .unit = index });
        return result;
    }

    /// Takes up script `id`, which no other process works at from here on. False when it was refused before.
    fn begin(l: *Live, units: []const Unit, index: usize, id: [32]u8) !bool {
        if (try l.refusedBefore(index, id)) return false;
        l.release();
        l.held = try l.lock(units[index], id);
        l.units = units;
        l.id = id;
        l.out_dir = null;
        l.diagnostic = "";
        return true;
    }

    /// What the macros of a script give. It is compiled to know that, unless its text is one that has a program.
    pub fn answers(l: *Live, units: []const Unit, index: usize, asks: [32]u8, before: host.Cache.Before) !?[32]u8 {
        if (!try l.begin(units, index, asks)) return null;
        const store = l.at(units[index]).store;
        const seed = before.keys[index];
        if (try store.answers(l.a, asks)) |given| {
            if (try store.compiled(l.a, host.Cache.with(seed, given)) != null) return given;
        }
        const given = (try l.compile(
            units,
            index,
            asks,
            seed,
            before.macros,
            before.outputs,
            try l.script(units[index]),
        )).?;
        try store.answered(l.a, asks, given);
        return given;
    }

    /// Compiles unit `index` as program `id`: a script, or the program that runs the macros of a macro crate. What this
    /// compiler cannot build is refused by its causes. `crates` are the keys of the macro crates. With `seed`, `id` is
    /// what a script asks its macros: the program gets the key that has their answers, which are returned.
    fn compile(
        l: *Live,
        units: []const Unit,
        index: usize,
        id: [32]u8,
        seed: ?[32]u8,
        crates: []const ?[32]u8,
        outputs: []const ?host.Output,
        name: S,
    ) !?[32]u8 {
        const place = l.at(units[index]);
        const store = place.store;
        const plan = try session.Plan.init(l.a, units, &.{index});
        const needed_crates = try l.a.alloc(?[32]u8, index + 1);
        for (needed_crates, plan.needed, 0..) |*to, needed, i| {
            to.* = if (needed and i < crates.len) crates[i] else null;
            // A macro crate that has no program is a named gap of the crate that calls it.
            if (i != index and to.* != null and (units[index].target.kind != .proc_macro or l.compiles_macros)) {
                try l.macros(units, i, crates, outputs);
            }
        }
        var arena: Arena = .init(heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        if (l.library == null) l.library = try l.load(.own, l.outputs);
        const start = now();
        const used = processor(.own) orelse 0;
        l.since.store(@intCast(start), .release);
        defer {
            l.since.store(0, .release);
            l.compiling[0] += @intCast(now() - start);
            l.compiling[1] += (processor(.own) orelse 0) - used;
        }
        const dir = try store.of(a, id);
        try Io.Dir.cwd().createDirPath(l.io, dir);
        var given: host.expander.Macros.Given = .{ .a = l.a, .io = l.io, .collect_keys = seed != null };
        errdefer if (given.gap) |gap| {
            l.diagnostic = gap.why;
        };
        const stored = try expanders(a, l.published, l.own, l.base, units, needed_crates, &.{}, &given);
        const to = try path.join(a, &.{ dir, "new" });
        const compiler: host_program.Compiler = .{
            .io = l.io,
            .library = l.library.?,
            .code = store.home,
            .stored = try homes(a, l.published, l.own),
            .workers = l.workers,
        };
        // The compiler reads real paths.
        var seen: files.Reader.Seen = .{
            .a = a,
            .dir = try Io.Dir.cwd().realPathFileAlloc(l.io, units[index].package.dir, a),
        };
        var made = id;
        const why = if (seed) |key| script: {
            const front = try compiler.resolved(a, units, index, outputs, stored, &seen);
            made = host.Cache.with(key, given.digest());
            if (try store.compiled(a, made) != null) return given.digest();
            const count = given.list.items.len;
            const why = try compiler.linked(a, front, index, to);
            if (given.list.items.len != count) return error.LateMacroAnswer;
            break :script why;
        } else try compiler.compile(a, units, index, outputs, stored, &seen, to);
        if (why) |text| {
            var line = Io.Writer.Allocating.init(l.a);
            for (try host_program.causes(a, text), 0..) |cause, i| {
                try line.writer.print("{s}{f}", .{ if (i == 0) "" else "; ", cause });
            }
            l.diagnostic = line.written();
            return error.HostProgramDoesNotCompile;
        }
        if (units[index].target.kind == .build and seed == null) {
            try Io.Dir.cwd().writeFile(l.io, .{
                .sub_path = try path.join(a, &.{ dir, "sources" }),
                .data = try mem.join(a, "\n", seen.files.keys()),
            });
        }
        try (host.images.Builder{ .store = store }).adopt(a, made, store.native.?, to);
        l.compiled += 1;
        try l.w.print("  {s} in {d:.1} s\n", .{ name, @as(f64, @floatFromInt(now() - start)) / 1e9 });
        try l.w.flush();
        return if (seed != null) given.digest() else null;
    }

    /// Makes the program that runs the macros of unit `index`, unless this run refused it before.
    fn macros(
        l: *Live,
        units: []const Unit,
        index: usize,
        crates: []const ?[32]u8,
        outputs: []const ?host.Output,
    ) anyerror!void {
        const store = l.at(units[index]).store;
        const id = host.images.macroProgram(crates[index].?);
        const guard = try l.lock(units[index], id);
        defer guard.close(l.io);
        if (try store.ours(l.a, id, store.native.?) != null) return;
        if (try l.refusedBefore(index, id)) return;
        const unit = units[index];
        const name = try fmt.allocPrint(l.keep, "the macros of {s}-{s}", .{ unit.package.name, unit.package.version });
        l.diagnostic = "";
        _ = l.compile(units, index, id, null, crates, outputs, name) catch |err| return l.stopped(index, id, name, err);
    }

    fn stopped(l: *Live, index: usize, id: [32]u8, name: S, err: anyerror) !void {
        if (err == error.OutOfMemory) return err;
        try l.refuse(index, id, name, err, l.diagnostic);
    }

    /// The library for the scripts to come, with the outputs of its own scripts once those ran.
    fn load(l: *Live, options: Options, outputs: []const ?host.Output) !*const library.Library {
        // Not `keep`: a probe can ask for the library while the script runs.
        const a = l.of_library.allocator();
        var plan = try library.plan(a, l.io, l.base, options);
        plan.scripts = outputs;
        const lib = try a.create(library.Library);
        lib.* = try .build(a, heap.smp_allocator, l.io, plan, &.{ l.base, l.published.store.home }, l.workers);
        _ = try lib.index(a, heap.smp_allocator, if (l.workers) |p| @intCast(p.threadCount()) else 1);
        return lib;
    }

    fn script(l: *Live, unit: Unit) !S {
        return fmt.allocPrint(l.keep, "{s}-{s}", .{ unit.package.name, unit.package.version });
    }

    /// Runs the scripts that `targets` need and makes the programs of the macro crates in `programs`.
    pub fn replay(
        l: *Live,
        a: A,
        units: []const Unit,
        targets: []const bool,
        programs: []const bool,
    ) !host.Cache.Collected {
        l.a = a;
        l.units = units;
        l.why = try a.alloc(S, units.len);
        @memset(l.why, "");
        defer l.release();
        const required = try host.Cache.required(a, units, targets);
        const found = try l.cache.collectRequired(a, units, required, l);
        l.release();
        for (l.ran.keys(), l.ran.values()) |id, *r| {
            if (r.unit) |i| {
                if (l.cache.reruns) |reruns| {
                    if (found.outputs[i]) |output| {
                        const name = try path.join(a, &.{ try l.at(units[i]).store.of(a, id), "sources" });
                        // Without it nobody knows what the program is made of.
                        if (Io.Dir.cwd().readFileAlloc(l.io, name, a, .limited(16 << 20))) |text| {
                            var list: std.ArrayList(S) = .empty;
                            var lines = mem.tokenizeScalar(u8, text, '\n');
                            while (lines.next()) |line| try list.append(a, line);
                            try reruns.keep(a, i, units[i], list.items, output.ordered);
                        } else |err| if (err != error.FileNotFound) return err;
                    }
                }
                r.* = .{ .unit = null, .checking = if (found.outputs[i]) |o| o.without.len != 0 else false };
            }
        }
        for (found.macros, programs, 0..) |key, wanted, i| {
            if (wanted and key != null) try l.macros(units, i, found.macros, found.outputs);
        }
        for (required, units, found.outputs, l.why) |need, unit, output, *why| {
            if (need and unit.target.kind == .build and output == null and why.len == 0) {
                why.* = "a script or a macro crate that it needs was refused";
            }
        }
        return found;
    }

    fn refuse(l: *Live, index: usize, id: [32]u8, name: S, err: anyerror, detail: S) !void {
        const r: Refusal = .{
            .id = try fmt.allocPrint(l.keep, "{x}", .{&id}),
            .script = name,
            .err = @errorName(err),
            .detail = try host.causes.gist(l.keep, detail),
        };
        try l.refusals.put(l.keep, id, r);
        // For readers, who do not run anything.
        try l.meet(index, id, r);
        // The cache remembers how a run ended.
        if (host.Final.of(err) != null) return;
        // Anything else can go another way next time, and so can what was compiled without it.
        if (err != error.HostProgramDoesNotCompile) l.passing = true;
        if (l.passing) return;
        var file = try Io.Dir.cwd().createFileAtomic(l.io, try l.refusalFile(index, id), .{ .replace = true });
        defer file.deinit(l.io);
        try file.file.writeStreamingAll(l.io, try std.json.Stringify.valueAlloc(l.a, r, .{}));
        try file.replace(l.io);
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
        l.outputs = try l.libraryScriptsFor(.own);
        l.probes = true;
        l.library = null;
        l.of_library.reset(0);
    }

    /// Runs those that a crate for `target` reads, so that its scripts can probe that library. They are programs of
    /// this machine all the same.
    pub fn prepare(l: *Live, target: S) !void {
        if (mem.eql(u8, target, machine) or l.others.contains(target)) return;
        const name = try l.keep.dupe(u8, target);
        const outputs = try l.libraryScriptsFor(.to(name));
        try l.others.put(l.keep, name, .{ .outputs = outputs });
    }

    fn libraryScriptsFor(l: *Live, options: Options) ![]const ?host.Output {
        std.debug.assert(l.build.goal == .build);
        const plan = try library.plan(l.keep, l.io, l.base, options);
        return (try l.replay(
            l.keep,
            plan.units,
            plan.needed,
            try calledMacros(l.keep, plan.units, plan.needed),
        )).outputs;
    }
};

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
    var arena = heap.ArenaAllocator.init(t.allocator);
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
    const fresh: Live = .{
        .a = a,
        .keep = a,
        .io = t.io,
        .w = undefined,
        .published = .{ .store = store, .records = undefined, .probes = undefined },
        .own = null,
        .cache = &cache,
        .by = @splat(1),
        .units = &.{unit},
        .why = &why,
        .compiles_macros = true,
        .base = "/library",
        .workers = null,
    };
    var live = fresh;
    try live.refuse(0, @splat(7), "app-1.0.0", error.HostProgramDoesNotCompile, "a cause");
    try live.refuse(0, @splat(8), "app-1.0.0", error.HostScriptTimeout, "");
    // It was compiled without what the last one would have made.
    try live.refuse(0, @splat(9), "app-1.0.0", error.HostProgramDoesNotCompile, "a cause");
    live = fresh;
    why[0] = "";
    try t.expect(try live.refusedBefore(0, @splat(7)));
    try t.expectEqualStrings("app-1.0.0: HostProgramDoesNotCompile: a cause", why[0]);
    try t.expect(!try live.refusedBefore(0, @splat(8)));
    try t.expect(!try live.refusedBefore(0, @splat(9)));
    try live.refuse(0, @splat(10), "app-1.0.0", error.MissingHostMacroAnswer, "HostGuestFailed");
    try live.refuse(0, @splat(11), "app-1.0.0", error.HostProgramDoesNotCompile, "missing derived impl");
    live = fresh;
    try t.expect(!try live.refusedBefore(0, @splat(10)));
    try t.expect(!try live.refusedBefore(0, @splat(11)));
    live = fresh;
    live.by = @splat(2);
    try t.expect(!try live.refusedBefore(0, @splat(7)));
}

/// Tools for a test, as small files in `dir`: an older blaze's and this one's, which differ in the worker.
fn sampleParts(a: A, dir: Io.Dir) ![2]host.images.Parts {
    const io = std.testing.io;
    const protocol = @import("../rust/host/bounds.zig").protocol;
    try dir.createDirPath(io, "zig/lib");
    for ([_][2]S{
        .{ "worker1", protocol ++ "1" },
        .{ "worker2", protocol ++ "2" },
        .{ "shim", "s1" },
        .{ "parents", "p1" },
        .{ "lib", host.bridge.text ++ "1" },
        .{ "zig/zig", "z1" },
    }) |file| try dir.writeFile(io, .{ .sub_path = file[0], .data = file[1] });
    if (@import("builtin").os.tag != .windows) {
        for ([_]S{ "zig/zig", "worker1", "worker2" }) |file| {
            try dir.setFilePermissions(io, file, .fromMode(0o755), .{});
        }
    }
    const base = try dir.realPathFileAlloc(io, ".", a);
    var parts: [2]host.images.Parts = undefined;
    for (&parts, [_]S{ "worker1", "worker2" }) |*p, worker| p.* = .{
        .worker = try path.join(a, &.{ base, worker }),
        .library = try path.join(a, &.{ base, "lib" }),
        .shim = try path.join(a, &.{ base, "shim" }),
        .parents = try path.join(a, &.{ base, "parents" }),
        .zig = try path.join(a, &.{ base, "zig" }),
    };
    return parts;
}

test "rust.check scripts run with this blaze's worker, also when only the files for macros came with it" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const older, const newer = try sampleParts(a, tmp.dir);
    var out: Io.Writer.Allocating = .init(a);
    var making: Making = .{ .a = a, .io = t.io, .w = &out.writer, .workers = undefined, .home = base };
    try tmp.dir.createDirPath(t.io, "corpus");
    const home = try path.join(a, &.{ base, "corpus" });
    var filled = try making.installParts(home, older, null);
    filled.count, filled.roots = .{ 250, 300 };
    try filled.commit(a);
    const corpus = (try host.images.Store.open(a, t.io, home)).?;
    const ready = try corpus.readyText(a);
    // Another checkout brings its library and worker for macros, and its tools without touching `ready`.
    const upgraded = try making.installParts(home, newer, null);
    try t.expect(!mem.eql(u8, corpus.tools, upgraded.tools));
    const brought = (try host.images.Store.open(a, t.io, home)).?;
    try t.expectEqualStrings(corpus.tools, brought.tools);
    if (@import("builtin").os.tag != .windows) {
        var linked = newer;
        linked.worker = try path.join(a, &.{ base, "linked-worker" });
        try tmp.dir.symLink(t.io, newer.worker, "linked-worker", .{});
        try t.expect(try whole(t.io, linked) == null);
        try t.expect(try usable(a, t.io, base, brought) != null);
    }
    // What this blaze wants of a store that has another's worker. An ordinary one is installed again with it, once.
    const wanted = (try usable(a, t.io, base, brought)).?;
    try t.expect(!try wanted.same(a, brought));
    var ordinary = brought;
    ordinary.roots = 0;
    const away = try path.join(a, &.{ base, "away" });
    const pinned = try host.images.Parts.compiler(a, base);
    for ([_]S{ "zig/zig", "zig/lib" }) |component| {
        try tmp.dir.rename(component, tmp.dir, "away", t.io);
        try t.expectEqualStrings(pinned, (try usable(a, t.io, base, ordinary)).?.zig);
        try t.expect(!try Command.staleOrdinary(a, ordinary, wanted, true));
        if (@import("builtin").os.tag != .windows) {
            try tmp.dir.symLink(t.io, away, component, .{ .is_directory = mem.eql(u8, component, "zig/lib") });
            try t.expectEqualStrings(pinned, (try usable(a, t.io, base, ordinary)).?.zig);
            try t.expect(!try Command.staleOrdinary(a, ordinary, wanted, true));
            try tmp.dir.deleteFile(t.io, component);
        }
        try tmp.dir.rename("away", tmp.dir, component, t.io);
    }
    if (@import("builtin").os.tag != .windows) {
        try tmp.dir.setFilePermissions(t.io, "zig/zig", .fromMode(0o644), .{});
        try t.expectEqualStrings(pinned, (try usable(a, t.io, base, ordinary)).?.zig);
        try t.expect(!try Command.staleOrdinary(a, ordinary, wanted, true));
        if (inputs.zig != null) try t.expectError(error.MissingScriptCompiler, provision(a, t.io, wanted, &out.writer));
        try tmp.dir.setFilePermissions(t.io, "zig/zig", .fromMode(0o755), .{});
    }
    try t.expect(try Command.staleOrdinary(a, ordinary, wanted, true));
    ordinary = try making.installParts(home, wanted, null);
    try t.expect(!try Command.staleOrdinary(a, ordinary, try usable(a, t.io, base, ordinary), true));

    // With all tools beside this program, and with only the two files.
    for ([_]host.images.Parts{ newer, wanted }) |parts| {
        try t.expect(try parts.same(a, upgraded));
        var command: Command = .{
            .published = .{ .store = brought, .cache = try brought.cached(a, true) },
            .wanted = parts,
            .making = &making,
        };
        defer command.close();
        try command.use(parts, false);
        try t.expect(command.own == null);
        try command.use(parts, true);
        try t.expectEqualStrings(upgraded.tools, command.own.?.store.tools);
        try t.expectEqualStrings(upgraded.tools, command.published.store.tools);
        try t.expectEqual(300, command.published.store.roots);
        try t.expectEqualStrings(ready, try (try host.images.Store.open(a, t.io, home)).?.readyText(a));
    }
    try tmp.dir.rename("zig", tmp.dir, "away", t.io);
    const fetched = (try usable(a, t.io, base, brought)).?;
    try t.expectEqualStrings(pinned, fetched.zig);
    // Until it is there, the outputs are read as they are.
    try t.expect(!try fetched.same(a, brought));
    try t.expect(!try Command.stale(a, brought, fetched, true));
}

test "rust.check stale host tools keep replay when the new Zig cannot be measured" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const older, const newer = try sampleParts(a, tmp.dir);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "zig/lib/std.zig", .data = "pub const x = 1;" });
    try tmp.dir.createDirPath(t.io, "host");
    const home = try tmp.dir.realPathFileAlloc(t.io, "host", a);
    const store = (try host.images.Builder.install(a, t.io, home, older)).store;
    try t.expect(try Command.staleOrdinary(a, store, newer, true));
    try tmp.dir.symLink(t.io, "missing", "zig/lib/dangling", .{});
    try t.expect(!try Command.staleOrdinary(a, store, newer, true));
    try tmp.dir.deleteFile(t.io, "zig/lib/dangling");
    for ([_]S{ "zig/zig", "zig/lib", "zig/lib/std.zig" }) |component| {
        const permissions = (try tmp.dir.statFile(t.io, component, .{})).permissions;
        try tmp.dir.setFilePermissions(t.io, component, .fromMode(0), .{});
        const measured = host.tool_broker.Tools.measure(a, t.io, newer.zig);
        const stale = Command.staleOrdinary(a, store, newer, true);
        try tmp.dir.setFilePermissions(t.io, component, permissions, .{});
        if (measured) |_| {
            return error.SkipZigTest;
        } else |err| switch (err) {
            error.AccessDenied, error.PermissionDenied => {},
            else => return err,
        }
        try t.expect(!try stale);
    }
}

test "rust.check stale host tools upgrade ordinary stores, preserve populated corpora, and detect broken stores" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "ordinary/host", "ordinary/src/demo", "corpus", "own" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    const at = struct {
        fn f(b: A, root: S, name: S) !S {
            return path.join(b, &.{ root, name });
        }
    }.f;
    const old_parts, const new_parts = try sampleParts(a, tmp.dir);
    var out_buf: Io.Writer.Allocating = .init(a);
    var making: Making = .{ .a = a, .io = t.io, .w = &out_buf.writer, .workers = undefined, .home = base };

    // 1. Committed ordinary store (`roots == 0`): upgrades in place and commits the new `ready` record.
    const ordinary_dir = try at(a, base, "ordinary");
    var ordinary = try making.installParts(try at(a, ordinary_dir, "host"), old_parts, null);
    ordinary.count = 4;
    try making.commit(ordinary);
    const opened_ordinary = (try host.images.Store.open(a, t.io, ordinary.home)).?;
    try t.expect(!try Command.brokenStore(a, opened_ordinary));
    try t.expect(!try Command.staleOrdinary(a, opened_ordinary, old_parts, true));
    try t.expect(!try Command.staleOrdinary(a, opened_ordinary, null, true));
    try t.expect(!try Command.staleOrdinary(a, opened_ordinary, new_parts, false));
    try t.expect(try Command.staleOrdinary(a, opened_ordinary, new_parts, true));
    var upgraded_ordinary = try making.installParts(ordinary.home, new_parts, null);
    upgraded_ordinary.count = 4;
    try making.commit(upgraded_ordinary);
    const reopened_ordinary = (try host.images.Store.open(a, t.io, ordinary.home)).?;
    try t.expectEqualStrings(upgraded_ordinary.tools, reopened_ordinary.tools);
    try t.expect(!try Command.staleOrdinary(a, reopened_ordinary, new_parts, true));

    // 2. Committed populated corpus (`roots == 300`): stays intact under `staleOrdinary` and concurrent `commit`.
    var corpus = try making.installParts(try at(a, base, "corpus"), old_parts, null);
    corpus.count = 250;
    corpus.roots = 300;
    try corpus.commit(a);
    const opened_corpus = (try host.images.Store.open(a, t.io, corpus.home)).?;
    try t.expect(!try Command.staleOrdinary(a, opened_corpus, new_parts, true));
    const ready_before = try opened_corpus.readyText(a);
    // Installing upgraded tools puts them beside the old ones, and `Making.commit` refuses to overwrite `roots != 0`
    // whether the incoming store carries `roots == 0` or a racing populated handle with a smaller `count`.
    const upgraded_corpus = try making.installParts(corpus.home, new_parts, null);
    try t.expect(!mem.eql(u8, opened_corpus.tools, upgraded_corpus.tools));
    try t.expect(try new_parts.same(a, upgraded_corpus));
    try making.commit(upgraded_corpus);
    var racing_populated = opened_corpus;
    racing_populated.count = 4;
    try making.commit(racing_populated);
    const after_corpus = (try host.images.Store.open(a, t.io, corpus.home)).?;
    try t.expectEqualStrings(ready_before, try after_corpus.readyText(a));

    // 3. Committed workspace store (`own`): rejects stale tools and accepts matching tools.
    const own_store = try making.installParts(try at(a, base, "own"), old_parts, null);
    try making.commit(own_store);
    const opened_own = (try host.images.Store.open(a, t.io, own_store.home)).?;
    try t.expect(!try Command.stale(a, opened_own, old_parts, true));
    try t.expect(!try Command.stale(a, opened_own, new_parts, false));
    try t.expect(try Command.stale(a, opened_own, new_parts, true));

    // 4. Broken store (missing installed worker binary): detected before replay fails.
    // It gives way also while Zig is missing, unlike a whole one.
    var without_zig = new_parts;
    without_zig.zig = try at(a, base, "no-zig");
    try t.expect(!try Command.stale(a, opened_own, without_zig, true));
    if (@import("builtin").os.tag != .windows) {
        try Io.Dir.cwd().setFilePermissions(t.io, try opened_own.tool(a, "worker"), .fromMode(0o644), .{});
        try t.expect(!try Command.stale(a, opened_own, without_zig, true));
        try t.expect(try Command.stale(a, opened_own, old_parts, true));
    }
    try Io.Dir.cwd().deleteFile(t.io, try opened_own.tool(a, "worker"));
    try t.expect(try Command.brokenStore(a, opened_own));
    try t.expect(try Command.stale(a, opened_own, without_zig, true));
    try t.expect(!try Command.brokenStore(a, try making.installParts(own_store.home, old_parts, null)));

    // 5. Offline replay vs live execution through `Command.outputs` when the local Zig directory is absent:
    // a real cached build script replays with zero provisioning calls, while a cache miss triggers provisioning before
    // live execution.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "ordinary/src/demo/build.rs", .data = "fn main() {}\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "ordinary/src/demo/lib.rs", .data = "" });
    const demo_dir = try path.join(a, &.{ ordinary_dir, "src", "demo" });
    const script_unit = Unit{
        .package = .{ .dir = demo_dir, .name = "demo", .version = "1.0.0" },
        .target = .{ .kind = .build, .name = "build", .path = "build.rs" },
        .root = try at(a, demo_dir, "build.rs"),
        .crate_name = "build",
        .edition = .rust2021,
        .features = &.{},
        .cfgs = &.{},
        .env = &.{},
        .run_env = &.{
            .{ .name = "HOST", .value = machine },
            .{ .name = "TARGET", .value = machine },
        },
        .dependencies = &.{},
        .build_script = null,
        .host = true,
        .harness = false,
    };
    var lib_unit = script_unit;
    lib_unit.target = .{ .kind = .lib, .name = "demo", .path = "lib.rs" };
    lib_unit.root = try at(a, demo_dir, "lib.rs");
    lib_unit.crate_name = "demo";
    lib_unit.cfgs = try @import("../rust/package/cfg.zig").flags(machine, .target);
    lib_unit.run_env = &.{};
    lib_unit.build_script = 0;
    lib_unit.host = false;

    var units = [_]Unit{ script_unit, lib_unit };
    var plan = try session.Plan.init(a, &units, &.{1});
    const called = try calledMacros(a, plan.units, plan.needed);
    const library_root = try session.pinned(a);
    const required = try host.Cache.required(a, plan.units, plan.needed);
    try t.expectEqual(.none, Command.workspace(reopened_ordinary, library_root, &plan, required, called));
    units[1].package.dir = base;
    units[1].build_script = null;
    const plain = try host.Cache.required(a, plan.units, plan.needed);
    try t.expectEqual(.none, Command.workspace(reopened_ordinary, library_root, &plan, plain, called));
    units[1] = lib_unit;

    try tmp.dir.createDirPath(t.io, "local");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "local/build.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "local/lib.rs", .data = "" });
    var nested = [_]Unit{ script_unit, lib_unit, script_unit, lib_unit };
    for (nested[0..2]) |*unit| {
        unit.package.dir = try at(a, base, "local");
        unit.package.name = "local";
        unit.root = try at(a, unit.package.dir, unit.target.path);
        unit.host = true;
    }
    nested[1].crate_name = "local";
    nested[2].dependencies = &.{.{ .extern_name = "local", .unit = 1 }};
    nested[3].build_script = 2;
    var consumers = [_]Unit{ lib_unit, nested[1] };
    consumers[0].target.kind = .proc_macro;
    consumers[0].build_script = null;
    consumers[0].host = true;
    consumers[1].host = false;
    consumers[1].build_script = null;
    consumers[1].dependencies = &.{.{ .extern_name = "demo", .unit = 0 }};
    var local = try session.Plan.init(a, &consumers, &.{1});
    var cold: Command = .{
        .published = .{ .store = reopened_ordinary, .cache = try reopened_ordinary.cached(a, true) },
        .making = &making,
        .stored_macros = true,
        .wanted = null,
    };
    defer cold.close();
    try cold.outputs(a, &local);
    const answers = local.macros.?.own orelse return error.MissingWorkspaceAnswers;
    try t.expectEqualSlices(bool, &.{ false, true }, answers.units);
    try t.expectEqualStrings(try making.directory(), answers.macros.home);
    try t.expect(try host.images.Store.open(a, t.io, answers.macros.home) == null);
    try checkBuildDependency(a, &making, reopened_ordinary, new_parts, &nested);

    var planner: host.modules.Planner = .{ .a = a, .io = t.io };
    const script_id = try planner.next(units[0], &.{}, null);
    const transcript_key = try seedScript(a, reopened_ordinary, &units, 0, script_id, &.{ null, null });
    const records_dir = try Io.Dir.cwd().openDir(t.io, try at(a, reopened_ordinary.home, "records"), .{});
    defer records_dir.close(t.io);

    var populated = reopened_ordinary;
    populated.roots = 300;
    try populated.commit(a);
    try tmp.dir.rename("zig", tmp.dir, "moved", t.io);
    var moved = new_parts;
    moved.zig = try at(a, base, "moved");
    const live = try making.installParts(populated.home, moved, null);
    try making.commit(live);
    const after_move = (try host.images.Store.open(a, t.io, populated.home)).?;
    try t.expectEqualStrings(try populated.readyText(a), try after_move.readyText(a));
    try t.expect(!try Command.staleOrdinary(a, reopened_ordinary, new_parts, true));
    if (@import("builtin").os.tag != .windows) {
        try Io.Dir.cwd().setFilePermissions(t.io, try after_move.tool(a, "worker"), .fromMode(0o644), .{});
        try t.expect(!try Command.staleOrdinary(a, reopened_ordinary, new_parts, true));
        try t.expect(!try new_parts.same(a, after_move));
    }
    var command: Command = .{
        .published = .{ .store = after_move, .cache = try after_move.cached(a, true) },
        .wanted = new_parts,
        .making = &making,
    };
    defer command.close();

    const Spy = struct {
        var ensure_calls: usize = 0;

        fn ensure(_: A, _: Io, _: host.images.Parts, _: *Io.Writer) error{ProvisionTriggered}!?host.images.Parts {
            ensure_calls += 1;
            return error.ProvisionTriggered;
        }

        fn unpinned(_: A, _: Io, _: host.images.Parts, _: *Io.Writer) !?host.images.Parts {
            return null;
        }
    };
    Spy.ensure_calls = 0;

    // Cache hit (`build_script == 0` with valid transcript): `outputs` replays offline with zero provisioning calls.
    try command.outputsWith(a, &plan, Spy.ensure);
    try t.expectEqual(@as(usize, 0), Spy.ensure_calls);
    try t.expectEqualStrings("cargo:rustc-cfg=cached_demo\n", plan.scripts[0].?.stdout);

    // A speed build must not reuse the `.build` transcript: distinct run key triggers live execution.
    command.build = .{ .goal = .speed, .profile = .optimized };
    command.published.cache.records.clearRetainingCapacity();
    try t.expectError(error.ProvisionTriggered, command.outputsWith(a, &plan, Spy.ensure));
    try t.expectEqual(@as(usize, 1), Spy.ensure_calls);

    // Switching back to `.build` still replays offline from the intact `.build` transcript.
    command.build = .{};
    Spy.ensure_calls = 0;
    command.published.cache.records.clearRetainingCapacity();
    try command.outputsWith(a, &plan, Spy.ensure);
    try t.expectEqual(@as(usize, 0), Spy.ensure_calls);
    try t.expectEqualStrings("cargo:rustc-cfg=cached_demo\n", plan.scripts[0].?.stdout);

    // Cache miss (transcript invalidated): `outputs` invokes provisioning before live execution.
    try records_dir.deleteFile(t.io, &fmt.bytesToHex(transcript_key, .lower));
    command.published.cache.records.clearRetainingCapacity();
    try t.expectError(error.ProvisionTriggered, command.outputsWith(a, &plan, Spy.ensure));
    try t.expectEqual(@as(usize, 1), Spy.ensure_calls);

    // Without a pinned Zig or all tools no script runs, as the worker in the store can be another blaze's.
    command.published.cache.records.clearRetainingCapacity();
    try t.expectError(error.NoPinnedZig, command.outputsWith(a, &plan, Spy.unpinned));
    command.wanted = null;
    command.published.cache.records.clearRetainingCapacity();
    try t.expectError(error.MissingScriptTools, command.outputsWith(a, &plan, Spy.ensure));
}

fn seedScript(
    a: A,
    store: host.images.Store,
    units: []const Unit,
    index: usize,
    id: [32]u8,
    outputs: []const ?host.Output,
) ![32]u8 {
    const io = store.io;
    const dummy = try path.join(a, &.{ store.home, "dummy-script-bin" });
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = dummy, .data = "script-bin" });
    const builder: host.images.Builder = .{ .store = store };
    try builder.adopt(a, id, store.native.?, dummy);
    const image = (try builder.image(a, units, index, id, outputs, .{})).?;
    var cache = try store.cached(a, true);
    defer cache.store.?.close(io);
    return cache.seedTranscript(a, image, "cargo:rustc-cfg=cached_demo\n");
}

fn checkBuildDependency(
    a: A,
    making: *Making,
    store: host.images.Store,
    parts: host.images.Parts,
    units: []const Unit,
) !void {
    const t = std.testing;
    var plan = try session.Plan.init(a, units, &.{3});
    const required = try host.Cache.required(a, units, plan.needed);
    const called = try calledMacros(a, units, plan.needed);
    const usage = Command.workspace(store, try session.pinned(a), &plan, required, called);
    try t.expect(!plan.needed[1]);
    try t.expectEqual(.tools, usage);
    {
        var first: Command = .{
            .published = .{ .store = store, .cache = try store.cached(a, true) },
            .wanted = parts,
            .making = making,
        };
        defer first.close();
        try first.use(parts, usage != .none);
        const own = first.own.?.store;
        var planner: host.modules.Planner = .{ .a = a, .io = t.io };
        const local_id = try planner.next(units[0], &.{}, null);
        _ = try seedScript(a, own, units, 0, local_id, &.{ null, null, null, null });
        var local = try session.Plan.init(a, units, &.{1});
        first.wanted = null;
        try first.outputs(a, &local);
        const lib_id = try planner.next(units[1], &.{local_id}, local.scripts[0].?.digest);
        const outer_id = try planner.next(units[2], &.{ local_id, lib_id }, null);
        _ = try seedScript(a, store, units, 2, outer_id, &.{ local.scripts[0], null, null, null });
        try making.commit(own);
    }
    const reopened = (try host.images.Store.open(a, t.io, try making.directory())).?;
    var second: Command = .{
        .published = .{ .store = store, .cache = try store.cached(a, true) },
        .own = try Place.open(a, reopened),
        .wanted = null,
        .making = making,
    };
    defer second.close();
    try second.outputs(a, &plan);
    for ([_]usize{ 0, 2 }) |index| {
        try t.expectEqualStrings("cargo:rustc-cfg=cached_demo\n", plan.scripts[index].?.stdout);
    }
}
