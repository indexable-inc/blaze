//! Answers the macro calls of ordinary crates: `names/proc.zig` collects them,
//! a confined program of the macro crate runs them, and each answer is stored
//! under what it was made from. So an edit runs again only the calls whose
//! tokens changed. The compiler never loads a macro.
//!
//! A call first runs knowing its tokens, its environment and Cargo.toml. Two
//! things would tie its answer to every edit, so it gets them only on demand:
//! where its tokens stand, when it asks, and the files of the package, when it
//! did not succeed without them. Each then belongs to the key.
const std = @import("std");
const dense = @import("../../store/dense.zig");
const builtin = @import("builtin");
const host = @import("mod.zig");
const images = @import("images.zig");
const macros = @import("macros.zig");
const cache = @import("cache.zig");
const batch = @import("batch.zig");
const expansion = @import("expansion.zig");
const b = @import("bridge.zig");
const proc = @import("../names/proc.zig");
const tt = @import("../names/tt.zig");
const lineStarts = @import("../names/builtin/input.zig").lineStarts;
const ids = @import("../ids.zig");
const Crate = @import("../names/crate.zig").Crate;
const Env = @import("../package/model.zig").Env;
const Unit = @import("../package/units.zig").Unit;
const Tokens = @import("../syntax/tokens.zig").Tokens;
const Transcript = @import("records.zig").Transcript;
const Location = host.server.Location;
const S = []const u8;
const A = std.mem.Allocator;
const Dir = std.Io.Dir;
const Digest = [32]u8;
const Hash = std.crypto.hash.Blake3;
const join = std.fs.path.join;

/// One run may use 5 s and answer 4 MiB. A batch that fails is halved.
const most_calls = 256;
const most_input = 4 << 20;

/// For one plan. Every crate of it may ask at the same time.
pub const Macros = struct {
    io: std.Io,
    home: S,
    worker: S,
    library: S,
    /// Names the worker and the library that run a macro.
    tools: S,
    /// Holds one record per answer. The owner closes it.
    records: Dir,
    /// Null while nothing compiled it.
    program: *const fn (*const Macros, A, Digest, []const macros.Macro) anyerror!?S,
    /// By unit: the identity of each macro crate. Null where it waits for a build script.
    ids: []const ?Digest,
    /// For `ofStore`.
    store: ?images.Store = null,
    /// Also has programs.
    published: ?images.Store = null,
    /// For the units that it marks, in place of this. The program that runs a macro crate comes after them, and calls none.
    own: ?struct { macros: *const Macros, units: []const bool } = null,
    /// By unit: why a macro crate has no program. Empty where nobody tried.
    why: []const S = &.{},
    /// Set when a macro was given every file of the package that calls it.
    wide: *std.atomic.Value(bool),
    twin: ?Twin = null,
    /// Collects the answers of the plan.
    given: ?*Given = null,

    /// What macros gave to the crates of a plan, whoever gave it and in whatever order.
    pub const Given = struct {
        a: A,
        io: std.Io,
        lock: std.Io.Mutex = .init,
        list: std.ArrayList(Digest) = .empty,

        fn add(g: *Given, one: Digest) !void {
            try g.lock.lock(g.io);
            defer g.lock.unlock(g.io);
            try g.list.append(g.a, one);
        }

        pub fn digest(g: *Given) Digest {
            std.mem.sort(Digest, g.list.items, {}, struct {
                fn less(_: void, x: Digest, y: Digest) bool {
                    return std.mem.order(u8, &x, &y) == .lt;
                }
            }.less);
            var h = Hash.init(.{});
            for (g.list.items) |one| h.update(&one);
            return cache.finish(&h);
        }
    };

    /// Runs a second program of the same macro crate on every packet, to compare what two compilers made.
    pub const Twin = struct {
        context: *anyopaque,
        /// Null when there is no second program.
        program: *const fn (*anyopaque, A, Digest) anyerror!?S,
        /// `other` is null when the second program failed, and `why` says how.
        compared: *const fn (*anyopaque, Digest, usize, S, ?S, S) anyerror!void,
    };

    pub fn stored(a: A, store: images.Store, records: Dir, keys: []const ?Digest) !Macros {
        const wide = try a.create(std.atomic.Value(bool));
        wide.* = .init(false);
        return .{ .wide = wide, .io = store.io, .home = store.home, .worker = try store.tool(a, "worker"), .library = try store.macroLibrary(a), .tools = try store.expanding(a), .records = records, .program = ofStore, .ids = keys, .store = store };
    }

    fn ofStore(m: *const Macros, a: A, id: Digest, list: []const macros.Macro) anyerror!?S {
        const file = try m.store.?.macrosOf(a, id) orelse try (m.published orelse return null).macrosOf(a, id) orelse return null;
        // A macro is asked for by its number, so with another list it would be another macro.
        const text = Dir.cwd().readFileAlloc(m.io, try join(a, &.{ std.fs.path.dirname(file).?, "main.rs" }), a, .limited(16 << 20)) catch |err| return if (err == error.FileNotFound) error.MacroProgramWithoutSource else err;
        return if (std.mem.eql(u8, text, try macros.source(a, list))) file else error.MacroProgramOutOfDate;
    }

    /// Whether an answer can follow from any file of a package.
    pub fn sawAll(m: *const Macros) bool {
        return m.wide.load(.monotonic) or if (m.own) |own| own.macros.sawAll() else false;
    }

    /// For unit `index`, with `env` as its build script left it. What `index`
    /// depends on is built by the time this expander runs.
    pub fn expander(m: *const Macros, a: A, units: []const Unit, built: []const ?*const Crate, index: usize, env: []const Env, output: ?host.Output) !proc.Expander {
        const caller = try a.create(Caller);
        caller.* = .{ .macros = if (m.own) |own| (if (index < own.units.len and own.units[index]) own.macros else m) else m, .units = units, .built = built, .index = index, .env = env, .output = output };
        return .{ .context = caller, .run = Caller.run };
    }
};

const Home = struct { id: Digest, program: S, list: []const macros.Registered };

const Caller = struct {
    macros: *const Macros,
    units: []const Unit,
    built: []const ?*const Crate,
    index: usize,
    env: []const Env,
    output: ?host.Output,
    homes: std.AutoHashMapUnmanaged(ids.Crate, Home) = .empty,
    /// More about the last macro crate that `home` refused.
    why: S = "",

    fn run(context: *anyopaque, c: *Crate, calls: []const proc.Call, answers: []proc.Answer) anyerror!void {
        const self: *Caller = @ptrCast(@alignCast(context));
        if (builtin.os.tag != .macos) {
            @memset(answers, .{ .gap = "macros only run on macOS" });
            return;
        }
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var r: Run = .{ .a = a, .c = c, .caller = self, .calls = calls, .answers = answers, .env = try self.environment(a) };
        for (calls, 0..) |*call, i| {
            const work = r.prepare(call, i) catch |err| {
                try r.failed(i, err, self.why);
                continue;
            };
            try r.pending.append(a, work);
        }
        while (r.pending.items.len != 0) try r.round();
    }

    /// Where the crate of a macro is in the plan. A crate can get it from a dependency's dependency.
    fn home(self: *Caller, a: A, c: *const Crate, macro: ids.Def) !Home {
        if (self.homes.get(macro.owner())) |found| return found;
        const seen = try a.alloc(bool, self.index + 1);
        @memset(seen, false);
        seen[self.index] = true;
        var i = seen.len;
        const unit = while (i != 0) {
            i -= 1;
            if (!seen[i]) continue;
            if (i != self.index) if (self.built[i]) |crate| if (crate.options.id == macro.owner()) break i;
            for (self.units[i].dependencies) |dep| seen[dep.unit] = true;
        } else return error.MacroCrateNotPlanned;
        self.why = if (unit < self.macros.why.len) self.macros.why[unit] else "";
        const id = self.macros.ids[unit] orelse return error.MacroCrateWaitsForBuildScript;
        const program = try self.macros.program(self.macros, c.a, id, try macros.listed(a, c.home(macro))) orelse return error.MacroProgramNotCompiled;
        const found: Home = .{ .id = id, .program = program, .list = try macros.registered(c.a, c.home(macro)) };
        self.why = "";
        try self.homes.put(c.a, macro.owner(), found);
        return found;
    }

    /// The variables rustc would have. `Run.start` adds those that name a directory.
    fn environment(self: *const Caller, a: A) ![]const Env {
        var out: std.ArrayList(Env) = .empty;
        for (self.env) |v| {
            for ([_]S{ "CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH", "OUT_DIR" }) |name| {
                if (std.mem.eql(u8, v.name, name)) break;
            } else try out.append(a, v);
        }
        if (self.output) |o| try out.append(a, .{ .name = "BLAZE_MACRO_OUT", .value = o.out_dir });
        return out.items;
    }
};

/// The directory a run may read, and what it holds.
const Grant = struct { source: S, digest: Digest };

const Work = struct {
    call: usize,
    home: Home,
    index: u32,
    /// Of each span that was sent. `until` is the span of the token that ends it.
    origins: []const Tokens.Origin,
    until: []const u32,
    /// The span of the macro variable that a token came through. Empty if none did, else as long as `origins`.
    variables: []const u32,
    input: S,
    args: ?S,
    places: []const Location = &.{},
    wide: bool = false,
    /// Why it wants the files of the package.
    why: S = "",
    key: Digest = undefined,

    fn together(x: *const Work, y: *const Work) bool {
        return x.wide == y.wide and std.mem.eql(u8, &x.home.id, &y.home.id);
    }
    fn before(_: void, x: Work, y: Work) bool {
        return switch (std.mem.order(u8, &x.home.id, &y.home.id)) {
            .lt => true,
            .gt => false,
            .eq => !x.wide and y.wide,
        };
    }
};

const def_site: b.Span = @fromBackingInt(1);
const call_site: b.Span = @fromBackingInt(2);
const mixed_site: b.Span = @fromBackingInt(3);
/// Names has no mark for `Span::def_site()`, so no token may keep this one.
const unnamed: ids.Context = @fromBackingInt(std.math.maxInt(u32));

const Run = struct {
    a: A,
    c: *Crate,
    caller: *Caller,
    calls: []const proc.Call,
    answers: []proc.Answer,
    env: []const Env,
    pending: std.ArrayList(Work) = .empty,
    grants: [2]?Grant = @splat(null),
    cursor: Cursor = .{},

    fn failed(r: *Run, call: usize, err: anyerror, detail: S) !void {
        if (err == error.OutOfMemory or err == error.Canceled) return err;
        const text = std.mem.trim(u8, detail, " \r\n");
        r.answers[call] = .{ .gap = try std.mem.concat(r.c.a, u8, &.{ @errorName(err), if (text.len == 0) "" else ": ", text[0..@min(text.len, 300)] }) };
    }

    fn prepare(r: *Run, call: *const proc.Call, at: usize) !Work {
        const home = try r.caller.home(r.a, r.c, call.macro);
        const index = for (home.list, 0..) |m, i| {
            if (m.def == call.macro) break i;
        } else return error.UnknownMacro;
        var spans: Spans = .{ .a = r.a };
        // A macro crate decides the edition of what its macros make.
        var site = call.site;
        site.joint = false;
        site.edition = r.c.home(call.macro).options.edition;
        for ([_]ids.Context{ unnamed, site.context, call.context }) |context| {
            site.context = context;
            _ = try spans.add(site);
        }
        const input = try spans.encode(call.input);
        const args = if (call.args) |x| try spans.encode(x) else null;
        const empty = if (call.kind == .attribute and args == null) try spans.nothing() else null;
        const variables = try spans.through(&r.c.macros.variables);
        return .{ .variables = variables, .call = at, .home = home, .index = @intCast(index), .origins = spans.origins.items, .until = spans.until.items, .input = input, .args = if (call.kind == .attribute) args orelse empty else null };
    }

    fn grant(r: *Run, wide: bool) !Grant {
        const slot = &r.grants[@intFromBool(wide)];
        if (slot.*) |g| return g;
        const io = r.caller.macros.io;
        const package = r.caller.units[r.caller.index].package.dir;
        if (wide) r.caller.macros.wide.store(true, .monotonic);
        slot.* = if (wide) .{ .source = package, .digest = try cache.snapshot(r.a, io, package, .package) } else narrow: {
            const text = Dir.cwd().readFileAlloc(io, try join(r.a, &.{ package, "Cargo.toml" }), r.a, .limited(4 << 20)) catch |err| switch (err) {
                error.FileNotFound => null,
                else => return err,
            };
            var h = Hash.init(.{});
            cache.add(&h, if (text == null) "none" else "Cargo.toml");
            cache.add(&h, text orelse "");
            const digest = cache.finish(&h);
            const dir = try join(r.a, &.{ r.caller.macros.home, "manifests", &std.fmt.bytesToHex(digest, .lower) });
            try Dir.cwd().createDirPath(io, dir);
            if (text) |bytes| {
                const path = try join(r.a, &.{ dir, "Cargo.toml" });
                if (Dir.cwd().access(io, path, .{})) |_| {} else |err| switch (err) {
                    error.FileNotFound => {
                        var tmp = try Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
                        defer tmp.deinit(io);
                        try tmp.file.writeStreamingAll(io, bytes);
                        try tmp.replace(io);
                    },
                    else => return err,
                }
            }
            break :narrow .{ .source = dir, .digest = digest };
        };
        return slot.*.?;
    }

    /// Without `tools` it is the call alone, whoever answers it.
    fn identify(r: *Run, w: *const Work, tools: ?S) !Digest {
        const g = try r.grant(w.wide);
        var h = Hash.init(.{});
        if (tools) |by| for ([_]S{ "expansion-v2", by, macros.program, &w.home.id, std.fs.path.basename(w.home.program) }) |part| cache.add(&h, part);
        for ([_]S{ dense.one(&w.index), w.input, if (w.args == null) "" else "attribute", w.args orelse "", if (w.wide) "package" else "manifest", g.source, &g.digest }) |part| cache.add(&h, part);
        for (r.env) |v| {
            cache.add(&h, v.name);
            cache.add(&h, v.value);
        }
        cache.add(&h, if (r.caller.output) |o| &o.digest else "");
        for (w.places) |p| {
            cache.add(&h, p.file);
            for ([_]u64{ p.start, p.end, p.line, p.column }) |n| cache.add(&h, dense.one(&n));
            cache.add(&h, p.text orelse "");
            cache.add(&h, dense.one(&p.context));
            cache.add(&h, dense.one(&p.call));
        }
        // They have numbers too, which the ones that the macro makes come after.
        if (w.variables.len != 0) {
            cache.add(&h, "variables");
            cache.add(&h, std.mem.sliceAsBytes(w.variables));
        }
        return cache.finish(&h);
    }

    /// The macro crate is not in it, but in the key of what is compiled.
    fn answered(r: *Run, w: *const Work, bytes: S) !void {
        const given = r.caller.macros.given orelse return;
        var h = Hash.init(.{});
        cache.add(&h, dense.one(&@as(u64, r.caller.index)));
        cache.add(&h, &try r.identify(w, null));
        cache.add(&h, bytes);
        try given.add(cache.finish(&h));
    }

    /// Takes what is stored and runs the rest. A call that needs more joins the next round.
    fn round(r: *Run) !void {
        const m = r.caller.macros;
        const now = r.pending.items;
        r.pending = .empty;
        var missing: std.ArrayList(Work) = .empty;
        for (now) |*w| {
            w.key = r.identify(w, r.caller.macros.tools) catch |err| {
                try r.failed(w.call, err, w.why);
                continue;
            };
            if (try Transcript.load(r.a, m.records, m.io, w.key)) |record| {
                var reading: batch.Reading = .{ .bytes = .{ .rest = record.stdout } };
                const answer = try reading.next(r.a, request(w));
                try reading.end();
                try r.answered(w, record.stdout);
                try r.settle(w, answer.answer);
            } else try missing.append(r.a, w.*);
        }
        std.mem.sort(Work, missing.items, {}, Work.before);
        var first: usize = 0;
        while (first < missing.items.len) {
            var last = first + 1;
            var bytes = missing.items[first].input.len;
            while (last < missing.items.len and last - first < most_calls and missing.items[first].together(&missing.items[last])) : (last += 1) {
                bytes += missing.items[last].input.len;
                if (bytes > most_input) break;
            }
            try r.launch(missing.items[first..last]);
            first = last;
        }
    }

    fn request(w: *const Work) batch.Request {
        return .{ .index = w.index, .globals = .{ def_site, call_site, mixed_site }, .spans = w.places, .unplaced = @intCast(w.origins.len), .input = w.input, .attribute = w.args };
    }

    fn launch(r: *Run, works: []const Work) !void {
        const m = r.caller.macros;
        var detail: S = "";
        const done = r.start(works, &detail) catch |err| {
            // A crash, a limit or a broken answer says nothing about the other calls.
            if (works.len == 1 or err == error.OutOfMemory or err == error.Canceled) return r.failed(works[0].call, err, detail);
            try r.launch(works[0 .. works.len / 2]);
            return r.launch(works[works.len / 2 ..]);
        };
        for (works, done) |*w, one| {
            try (Transcript{ .generated = @splat(0), .stdout = one.bytes, .stderr = "" }).publish(m.records, m.io, w.key);
            try r.answered(w, one.bytes);
            try r.settle(w, one.answer);
        }
    }

    fn start(r: *Run, works: []const Work, detail: *S) ![]const batch.Reading.One {
        const a = r.a;
        const m = r.caller.macros;
        const g = try r.grant(works[0].wide);
        const requests = try a.alloc(batch.Request, works.len);
        for (requests, works) |*q, *w| q.* = request(w);
        var name: [16]u8 = undefined;
        m.io.random(&name);
        const out = try join(a, &.{ m.home, "running", &std.fmt.bytesToHex(name, .lower) });
        try Dir.cwd().createDirPath(m.io, out);
        defer Dir.cwd().deleteTree(m.io, out) catch |err| std.debug.print("{s}: {t}\n", .{ out, err });
        const manifest: []const Env = &.{.{ .name = "CARGO_MANIFEST_PATH", .value = try join(a, &.{ g.source, "Cargo.toml" }) }};
        const seen = try std.mem.concat(a, Env, &.{ r.env, manifest });
        var reads: []const S = &.{};
        if (r.caller.output) |o| reads = try a.dupe(S, &.{o.out_dir});
        const packet = try batch.encode(a, requests, g.source, if (r.caller.output) |o| o.out_dir else null, reads, seen);
        var runner: host.Runner = .{ .io = m.io, .worker = m.worker, .reads = reads, .program = .{ .library = m.library } };
        defer detail.* = runner.diagnostic;
        const ran = try runner.expand(a, works[0].home.program, g.source, out, try r.within(seen, works[0].wide, out), packet);
        if (m.twin) |twin| if (try twin.program(twin.context, a, works[0].home.id)) |second| {
            const beside = try join(a, &.{ out, "twin" });
            try Dir.cwd().createDirPath(m.io, beside);
            var again = runner;
            again.diagnostic = "";
            const other: ?S = if (again.expand(a, second, g.source, beside, try r.within(seen, works[0].wide, beside), packet)) |x| x.stdout else |err| blk: {
                again.diagnostic = try std.fmt.allocPrint(a, "{t}: {s}", .{ err, again.diagnostic });
                break :blk null;
            };
            try twin.compared(twin.context, works[0].home.id, works.len, ran.stdout, other, again.diagnostic);
        };
        var reading: batch.Reading = .{ .bytes = .{ .rest = ran.stdout } };
        const done = try a.alloc(batch.Reading.One, works.len);
        for (done, requests) |*one, q| one.* = try reading.next(a, q);
        try reading.end();
        return done;
    }

    /// Only a run over the whole package can ask for the real path of a file, which macro_parents.c starts it again for.
    fn within(r: *Run, seen: []const Env, wide: bool, out: S) ![]const Env {
        const own = [_]Env{ .{ .name = "BLAZE_MACRO_HOST", .value = r.caller.macros.library }, .{ .name = "BLAZE_MACRO_AGAIN", .value = out } };
        return std.mem.concat(r.a, Env, &.{ seen, own[0..if (wide) 2 else 1] });
    }

    fn settle(r: *Run, w: *const Work, answer: batch.Answer) !void {
        const c = r.c;
        const out = &r.answers[w.call];
        var more = w.*;
        switch (answer) {
            .positions => {
                more.places = r.locate(w) catch |err| return r.failed(w.call, err, "");
                return r.pending.append(r.a, more);
            },
            .refused, .panicked => |why| if (!w.wide) {
                more.wide = true;
                more.why = why;
                return r.pending.append(r.a, more);
            },
            .expanded => {},
        }
        switch (answer) {
            .positions => unreachable,
            .refused => |why| out.* = .{ .gap = try c.a.dupe(u8, why) },
            .panicked => |why| out.* = .{ .panicked = try c.a.dupe(u8, why) },
            .expanded => |e| {
                const message = for (e.diagnostics) |d| {
                    if (d.level == .err) break d.message;
                } else null;
                // Its complaint can be about a file it was not given, and the
                // directory it was given is not the one of the package.
                if (!w.wide and (message != null or std.mem.find(u8, e.frame, "compile_error") != null or std.mem.find(u8, e.frame, (try r.grant(false)).source) != null)) {
                    more.wide = true;
                    more.why = message orelse "";
                    return r.pending.append(r.a, more);
                }
                if (message) |text| {
                    out.* = .{ .reported = try c.a.dupe(u8, text) };
                    return;
                }
                out.* = .{ .tokens = r.tokens(w, e) catch |err| return r.failed(w.call, err, "") };
            },
        }
    }

    fn tokens(r: *Run, w: *const Work, e: batch.Expansion) !Tokens {
        const site = w.origins[@backingInt(call_site) - 1];
        var out = try expansion.tokens(r.c.a, r.c.symbols, e.frame, try expansion.allOrigins(r.a, w.origins, e.derived), site);
        const from = out.origin.?;
        for (from, out.tags) |o, tag| {
            if (o.context == unnamed and (tt.ident(tag) or tag == .lifetime)) return error.UnsupportedDefinitionSite;
        }
        const origins = try r.c.a.dupe(Tokens.Origin, from);
        // Hygiene says nothing about punctuation and literals.
        for (origins) |*o| if (o.context == unnamed) {
            o.context = site.context;
        };
        out.origin = origins;
        return out;
    }

    /// The way to the call through the calls that wrote it, so that an edit in another file leaves it as it is.
    fn numbered(r: *Run, call: @import("../names/defs.zig").Place) u64 {
        var h = std.hash.Wyhash.init(0);
        var at = call;
        while (true) {
            h.update(dense.one(&@backingInt(at.node)));
            at = switch (r.c.sources()[@backingInt(at.buffer)].from) {
                .file => |file| {
                    h.update(file);
                    return @max(1, h.final());
                },
                .call => |by| by,
            };
        }
    }

    /// Where each span stands. A token that another macro wrote stands where the call does.
    fn locate(r: *Run, w: *const Work) ![]const Location {
        const at = r.calls[w.call].at;
        const call = try r.c.find(at, null) orelse return error.MacroCallWithoutPlace;
        const list = try r.a.alloc(Location, w.origins.len);
        const cursor = &r.cursor;
        const number = r.numbered(at);
        for (list, w.origins, w.until, 1..) |*loc, o, until, own| {
            const spot = (if (own > 3 and o.context == .root) try r.c.find(.{ .buffer = o.span.buffer, .node = .none }, o.span.token) else null) orelse call;
            var end = spot.offset + spot.len;
            if (until != own) {
                const last = w.origins[until - 1];
                if (last.context == .root) if (try r.c.find(.{ .buffer = last.span.buffer, .node = .none }, last.span.token)) |close| {
                    if (close.bytes.ptr == spot.bytes.ptr and close.offset >= spot.offset) end = close.offset + @max(1, close.len);
                };
            }
            end = @min(end, spot.bytes.len);
            try cursor.move(r.a, spot.bytes, spot.offset);
            const context: u32 = if (own <= host.server.mixed_context) @intCast(own) else if (o.context == .root) 0 else try std.math.add(u32, host.server.mixed_context, @backingInt(o.context));
            loc.* = .{ .context = context, .call = if (own <= host.server.mixed_context) number else 0, .file = spot.file, .local = spot.file, .start = spot.offset, .end = end, .line = cursor.line, .column = cursor.column, .parent = null, .source = @fromBackingInt(@as(u32, @intCast(own))), .text = spot.bytes[spot.offset..end], .variable = if (w.variables.len != 0) w.variables[own - 1] else 0 };
        }
        return list;
    }
};

/// Lines and columns from 1; columns count characters. Spans are nearly in order, so most columns are
/// counted on from the one before. A step to another line costs a search and that line, never the file:
/// a file can have thousands of calls.
const Cursor = struct {
    /// Where each line of a file starts, by the file's first byte.
    files: std.AutoHashMapUnmanaged([*]const u8, []const u32) = .empty,
    bytes: S = "",
    starts: []const u32 = &.{0},
    at: usize = 0,
    line: usize = 1,
    column: u64 = 1,

    fn move(self: *Cursor, a: A, bytes: S, offset: usize) !void {
        if (bytes.ptr != self.bytes.ptr or bytes.len != self.bytes.len) {
            const slot = try self.files.getOrPut(a, bytes.ptr);
            if (!slot.found_existing) {
                errdefer _ = self.files.remove(bytes.ptr);
                slot.value_ptr.* = try lineStarts(a, bytes);
            }
            self.* = .{ .files = self.files, .bytes = bytes, .starts = slot.value_ptr.* };
        }
        if (offset < self.at or (self.line < self.starts.len and offset >= self.starts[self.line])) {
            self.line = std.sort.upperBound(u32, self.starts, offset, struct {
                fn order(want: usize, start: u32) std.math.Order {
                    return std.math.order(want, start);
                }
            }.order);
            self.at = self.starts[self.line - 1];
            self.column = 1;
        }
        for (bytes[self.at..offset]) |ch| self.column += @intFromBool(ch & 0xc0 != 0x80);
        self.at = offset;
    }
};

test "rust.host a cursor gives the line and column of any offset in any order" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const files = [_]S{ "a\nb\u{e9}c\n\n\u{1f600}d", "\n\nx", "" };
    var cursor: Cursor = .{};
    // Forward, backward and from file to file.
    for (0..2) |back| for (0..16) |n| for (files) |bytes| {
        const offset = if (back == 0) n else 15 - n;
        if (offset > bytes.len) continue;
        try cursor.move(arena.allocator(), bytes, offset);
        const before = bytes[0..offset];
        const start = if (std.mem.lastIndexOfScalar(u8, before, '\n')) |i| i + 1 else 0;
        var column: u64 = 1;
        for (before[start..]) |ch| column += @intFromBool(ch & 0xc0 != 0x80);
        try t.expectEqual(1 + std.mem.count(u8, before, "\n"), cursor.line);
        try t.expectEqual(column, cursor.column);
    };
}

/// Numbers the spans of one call from 1, in the order they are added.
const Spans = struct {
    const Variables = @import("../names/transcribe.zig").Variables;
    const Written = @import("../names/transcribe.zig").Written;

    a: A,
    origins: std.ArrayList(Tokens.Origin) = .empty,
    until: std.ArrayList(u32) = .empty,

    fn add(s: *Spans, origin: Tokens.Origin) !b.Span {
        try s.origins.append(s.a, origin);
        const own = std.math.cast(u32, s.origins.items.len) orelse return error.TooManyMacroSpans;
        try s.until.append(s.a, own);
        return @fromBackingInt(own);
    }

    fn encode(s: *Spans, input: proc.Input) !S {
        const v = input.view;
        const spans = try s.a.alloc(expansion.InputSpan, input.last - input.first);
        var bytes: usize = 0;
        for (spans, input.first..) |*span, i| {
            bytes += v.word(@intCast(i)).len;
            span.* = .{ .token = try s.add(v.origin(@intCast(i))) };
            if (v.mate[i] > i) span.entire = try s.add(v.origin(@intCast(i)));
        }
        for (spans, input.first..) |span, i| if (span.entire) |entire| {
            if (v.mate[i] >= input.last) return error.InvalidMacroRange;
            s.until.items[@backingInt(entire) - 1] = @backingInt(spans[v.mate[i] - input.first].token);
        };
        return expansion.input(try s.a.alloc(u8, 64 + 128 * spans.len + 8 * bytes), v, input.first, spans);
    }

    /// Adds the variables that the tokens came through, each once.
    fn through(s: *Spans, known: *const Variables) ![]const u32 {
        if (known.count() == 0) return &.{};
        const written = s.origins.items.len;
        var out: std.ArrayList(u32) = .empty;
        var added: std.AutoHashMapUnmanaged(Written, u32) = .empty;
        for (3..written) |i| {
            const o = s.origins.items[i];
            const variable = known.get(.{ .span = o.span, .context = o.context }) orelse continue;
            if (out.items.len == 0) try out.appendNTimes(s.a, 0, written);
            const slot = try added.getOrPut(s.a, .{ .span = variable.span, .context = variable.context });
            if (!slot.found_existing) slot.value_ptr.* = @backingInt(try s.add(variable));
            out.items[i] = slot.value_ptr.*;
        }
        if (out.items.len != 0) try out.appendNTimes(s.a, 0, s.origins.items.len - written);
        return out.items;
    }

    /// The input of `#[name]`, which has no tokens.
    fn nothing(s: *Spans) !S {
        const empty = try s.a.alloc(u8, 8);
        @memset(empty, 0);
        return empty;
    }
};

const Fixture = struct {
    const names = @import("../names/crate.zig");

    fn read(a: A, path: S) anyerror!S {
        return Dir.cwd().readFileAlloc(std.testing.io, path, a, .limited(1 << 20));
    }
    fn unit(name: S, dir: S, kind: @FieldType(@FieldType(Unit, "target"), "kind"), dependencies: @FieldType(Unit, "dependencies")) Unit {
        return .{ .package = .{ .dir = dir, .name = name, .version = "1.0.0" }, .target = .{ .kind = kind, .name = name, .path = "lib.rs" }, .root = "", .crate_name = name, .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = dependencies, .build_script = null, .host = true, .harness = false };
    }
    fn program(m: *const Macros, a: A, _: Digest, _: []const macros.Macro) anyerror!?S {
        if (std.mem.eql(u8, m.library, "/none/library")) return null;
        return try join(a, &.{ std.fs.path.dirname(m.library).?, "macro_program" });
    }

    /// The faults of a crate `text` that calls the fixture's macros. `declares` are its items after.
    fn check(a: A, m: *const Macros, dir: S, text: S, declares: []const S, faults: []const S) !void {
        const t = std.testing;
        const syms = try a.create(names.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const lib = try a.create(Crate);
        lib.* = try names.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "m", .file = "src/rust/host/fixture_macros.rs", .read = read, .edition = .rust2021 });
        const path = try join(a, &.{ dir, "lib.rs" });
        try Dir.cwd().writeFile(t.io, .{ .sub_path = path, .data = text });
        const units = [_]Unit{ unit("m", dir, .proc_macro, &.{}), unit("caller", dir, .lib, &.{.{ .unit = 0, .extern_name = "m" }}) };
        const asks = try m.expander(a, &units, &.{ lib, null }, 1, &.{}, null);
        const c = try names.build(a, .{ .symbols = syms, .id = @fromBackingInt(1), .name = "caller", .file = path, .read = read, .edition = .rust2021, .deps = &.{.{ .name = "m", .crate = lib }}, .expander = asks });
        errdefer for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        try t.expectEqual(faults.len, c.faults().len);
        for (faults) |want| {
            for (c.faults()) |got| {
                if (std.mem.startsWith(u8, got.text, want)) break;
            } else return error.MissingFault;
        }
        for (declares) |name| if (c.lookup(c.table.root, .types, try syms.intern(name)) == null) {
            std.debug.print("no {s}\n", .{name});
            return error.MissingItem;
        };
    }
};

test "rust.host a macro call without a program is a gap with its reason" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var wide: std.atomic.Value(bool) = .init(false);
    var m: Macros = .{ .wide = &wide, .io = t.io, .home = dir, .worker = "/none", .library = "/none/library", .tools = "", .records = tmp.dir, .program = Fixture.program, .ids = &.{ @splat(1), null } };
    const mac = builtin.os.tag == .macos;
    try Fixture.check(a, &m, dir, "#[derive(m::Show)] pub struct A;", &.{"A"}, &.{if (mac) "Show: MacroProgramNotCompiled" else "Show: macros only run on macOS"});
    m.ids = &.{ null, null };
    try Fixture.check(a, &m, dir, "m::same!{}", &.{}, &.{if (mac) "same: MacroCrateWaitsForBuildScript" else "same: macros only run on macOS"});
}

test "rust.host confined macros answer an ordinary crate, once per input" {
    const t = std.testing;
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const dir = try join(a, &.{ home, "package" });
    const answers = try join(a, &.{ home, "answers" });
    for ([_]S{ dir, answers }) |path| try Dir.cwd().createDirPath(t.io, path);
    var records = try Dir.cwd().openDir(t.io, answers, .{});
    defer records.close(t.io);
    try Dir.cwd().writeFile(t.io, .{ .sub_path = try join(a, &.{ dir, "Cargo.toml" }), .data = "[package]\n" });
    try Dir.cwd().writeFile(t.io, .{ .sub_path = try join(a, &.{ dir, "notes" }), .data = "Noted" });
    var wide: std.atomic.Value(bool) = .init(false);
    var m: Macros = .{ .wide = &wide, .io = t.io, .home = home, .worker = try join(a, &.{ root, "worker" }), .library = try join(a, &.{ root, "macros.dylib" }), .tools = "", .records = records, .program = Fixture.program, .ids = &.{ @splat(1), null } };
    const calls = "#[derive(m::Show)] struct A { #[show] a: u8 }\nm::same!{ #[derive(m::Show)] pub struct B; }\n m::placed!{ x } m::reads!{} m::opens!{}\n#[derive(m::Show)] enum E {}\n#[m::beside(Extra)] #[derive(m::Show)] struct F; impl F { #[m::beside()] fn f(&self) {} }\nm::joined!{ x + yz }";
    const made = [_]S{ "AShown", "B", "BShown", "Line3Column14", "Noted", "Closed", "Extra", "FShown", "Line6Column13To19" };
    // One crash does not take the calls beside it along.
    try Fixture.check(a, &m, dir, calls ++ " m::crash!{}", &made, &.{ "crash: Host", "Show panicked: only structs" });
    try Fixture.check(a, &m, dir, "m::real!{} m::real!{ x }", &.{"Real"}, &.{"real panicked: no hosts: Os { code: 1, kind: PermissionDenied, message: \"Operation not permitted\" } (the sandbox refused /etc/hosts)"});
    // Another library that says the same changes nothing that follows from the answers.
    var said: [3]Digest = undefined;
    for (&said, [_]S{ "one", "two", "two" }, [_]S{ "A", "A", "Z" }) |*digest, tools, name| {
        var given: Macros.Given = .{ .a = a, .io = t.io };
        m.given = &given;
        m.tools = tools;
        try Fixture.check(a, &m, dir, try std.fmt.allocPrint(a, "#[derive(m::Show)] struct {s} {{ #[show] a: u8 }} m::same!{{ pub struct B; }}", .{name}), &.{"B"}, &.{});
        try t.expectEqual(2, given.list.items.len);
        digest.* = given.digest();
    }
    m.given = null;
    m.tools = "";
    try t.expectEqual(said[0], said[1]);
    try t.expect(!std.mem.eql(u8, &said[1], &said[2]));
    // Whose hygiene a join over two macros has. rustc accepts this text.
    try Fixture.check(a, &m, dir,
        \\macro_rules! inner { ($a:ident $b:tt $r:ident) => { m::whose!($a w | w); m::whose!(w $a | w); m::whose!($a $b | $r); m::whose!($b $a | $r); } }
        \\macro_rules! outer { ($c:ident) => { inner!(p q p); inner!($c q q); inner!(q $c q); } }
        \\macro_rules! deep { ($a:tt) => { m::whose!($a w | w); m::whose!(w $a | w); } }
        \\macro_rules! deep2 { ($a:tt $b:tt) => { m::whose!($a $b | w); m::whose!($b $a | w); m::whose!($a z | w); } }
        \\macro_rules! pass { ($($t:tt)*) => { deep2!($($t)* own); } }
        \\macro_rules! bare { ($p:ident $($t:tt)*) => { m::whose!($($t)* w | $p); m::whose!(w $($t)* | w); } }
        \\macro_rules! via { () => { bare!(p q); deep!(p); deep!((p)); } }
        \\outer!(r); deep!(r); deep!((r)); pass!(r); via!();
    , &.{}, &.{});
    // No worker: every answer is a stored one. A moved call keeps its answer unless it asked for its place.
    m.worker = "/none";
    try Fixture.check(a, &m, dir, "#[derive(m::Show)] struct A { #[show] a: u8 }", &.{"AShown"}, &.{});
    try Fixture.check(a, &m, dir, "\n\n\n#[derive(m::Show)] struct A { #[show] a: u8 }", &.{"AShown"}, &.{});
    try Fixture.check(a, &m, dir, "\n\n\n\n m::placed!{ x }", &.{}, &.{"placed: "});
    try Fixture.check(a, &m, dir, "#[derive(m::Show)] struct C;", &.{}, &.{"Show: "});
}
