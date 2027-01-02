//! Answers the macro calls of ordinary crates: `names/proc.zig` collects them,
//! a confined program of the macro crate runs them, and each answer is stored
//! under what it was made from. So an edit runs again only the calls whose
//! tokens changed. The compiler never loads a macro.
//!
//! A call first runs knowing its tokens, its environment and Cargo.toml. Two
//! things would tie its answer to every edit, so it gets them only on demand:
//! where its tokens stand, when it asks, and the files of the package, when it
//! did not succeed without them. Each then belongs to the key.
//!
//! A macro can remember earlier calls of the crate, since rustc runs them all in one process. A call that changed
//! the statics of the macro program (statics.zig) joins the key of all calls of that macro crate after it, and runs
//! again before them where they run. So the answers are those of one process that ran every call once, in the
//! order in which they were settled. Few macros do this, and for the others an edit still costs only its own call.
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
const ids = @import("../ids.zig");
const Crate = @import("../names/crate.zig").Crate;
const Env = @import("../package/model.zig").Env;
const Unit = @import("../package/units.zig").Unit;
const Tokens = @import("../syntax/tokens.zig").Tokens;
const TokenTag = @import("../syntax/tokens.zig").Tag;
const Transcript = @import("records.zig").Transcript;
const Location = host.server.Location;
const S = []const u8;
const A = std.mem.Allocator;
const Dir = std.Io.Dir;
const ArrayList = std.ArrayList;
const Io = std.Io;
const atomic = std.atomic;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;

const cargo_toml = "Cargo.toml";
const caller_name = "caller";
const Digest = [32]u8;
const Hash = std.crypto.hash.Blake3;
const join = std.fs.path.join;

/// One run may use 5 s and answer 4 MiB. A batch that fails is halved.
const most_calls = 256;
const most_input = 4 << 20;

/// For one plan. Every crate of it may ask at the same time.
pub const Macros = struct {
    io: Io,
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
    /// For the units that it marks, in place of this. The program that runs a macro crate comes after them, and calls
    /// none.
    own: ?struct { macros: *const Macros, units: []const bool } = null,
    /// By unit: why a macro crate has no program. Empty where nobody tried.
    why: []const S = &.{},
    /// Set when a macro was given every file of the package that calls it.
    wide: *atomic.Value(bool),
    /// Collects the answers of the plan.
    given: ?*Given = null,
    /// Counts the runs, for a test.
    started: ?*usize = null,

    /// What macros gave to the crates of a plan, whoever gave it and in whatever order.
    pub const Given = struct {
        a: A,
        io: Io,
        lock: Io.Mutex = .init,
        list: ArrayList(Digest) = .empty,
        collect_keys: bool = true,
        gap: ?struct { unit: usize, why: S } = null,

        /// A missing expansion can look like an ordinary type error in a dependent crate.
        /// Keep the first in plan order, independent of which worker finished first.
        fn missing(g: *Given, unit: usize, why: S) !void {
            try g.lock.lock(g.io);
            defer g.lock.unlock(g.io);
            if (g.gap) |before| if (before.unit <= unit) return;
            g.gap = .{ .unit = unit, .why = try g.a.dupe(u8, why) };
        }

        pub fn requireComplete(g: *const Given) error{MissingHostMacroAnswer}!void {
            if (g.gap != null) return error.MissingHostMacroAnswer;
        }

        fn add(g: *Given, one: Digest) !void {
            try g.lock.lock(g.io);
            defer g.lock.unlock(g.io);
            try g.list.append(g.a, one);
        }

        pub fn digest(g: *Given) Digest {
            mem.sort(Digest, g.list.items, {}, struct {
                fn less(_: void, x: Digest, y: Digest) bool {
                    return mem.order(u8, &x, &y) == .lt;
                }
            }.less);
            var h = Hash.init(.{});
            for (g.list.items) |one| h.update(&one);
            return cache.finish(&h);
        }
    };

    pub fn stored(a: A, store: images.Store, records: Dir, keys: []const ?Digest) !Macros {
        const wide = try a.create(atomic.Value(bool));
        wide.* = .init(false);
        return .{
            .wide = wide,
            .io = store.io,
            .home = store.home,
            .worker = try store.tool(a, "worker"),
            .library = try store.macroLibrary(a),
            .tools = try store.expanding(a),
            .records = records,
            .program = ofStore,
            .ids = keys,
            .store = store,
        };
    }

    fn ofStore(m: *const Macros, a: A, id: Digest, list: []const macros.Macro) anyerror!?S {
        const file = try m.store.?.macrosOf(a, id) orelse
            try (m.published orelse return null).macrosOf(a, id) orelse
            return null;
        // A macro is asked for by its number, so with another list it would be another macro.
        const text = Dir.cwd().readFileAlloc(
            m.io,
            try join(a, &.{ fs.path.dirname(file).?, "main.rs" }),
            a,
            .limited(16 << 20),
        ) catch |err| return if (err == error.FileNotFound) error.MacroProgramWithoutSource else err;
        return if (mem.eql(u8, text, try macros.source(a, list))) file else error.MacroProgramOutOfDate;
    }

    /// Whether an answer can follow from any file of a package.
    pub fn sawAll(m: *const Macros) bool {
        return m.wide.load(.monotonic) or if (m.own) |own| own.macros.sawAll() else false;
    }

    /// For unit `index`, with `env` as its build script left it. What `index`
    /// depends on is built by the time this expander runs.
    pub fn expander(
        m: *const Macros,
        a: A,
        units: []const Unit,
        built: []const ?*const Crate,
        index: usize,
        env: []const Env,
        output: ?host.Output,
    ) !proc.Expander {
        const caller = try a.create(Caller);
        caller.* = .{
            .macros = if (m.own) |own| (if (index < own.units.len and own.units[index]) own.macros else m) else m,
            .units = units,
            .built = built,
            .index = index,
            .env = env,
            .output = output,
        };
        return .{ .context = caller, .run = Caller.run };
    }
};

/// What the macros of one crate remember.
const Memory = struct {
    /// The keys of `earlier`, chained. Null when it is empty.
    chain: ?Digest = null,
    /// The calls that changed something, as they were sent.
    earlier: ArrayList(batch.Request) = .empty,

    fn add(chain: ?Digest, key: Digest) Digest {
        var h = Hash.init(.{});
        if (chain) |c| cache.add(&h, &c);
        cache.add(&h, &key);
        return cache.finish(&h);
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
    /// By `Home.id`.
    memories: std.AutoHashMapUnmanaged(Digest, Memory) = .empty,
    /// More about the last macro crate that `home` refused.
    why: S = "",

    fn run(context: *anyopaque, c: *Crate, calls: []const proc.Call, answers: []proc.Answer) anyerror!void {
        const self: *Caller = @ptrCast(@alignCast(context));
        try self.answer(c, calls, answers);
        const given = self.macros.given orelse return;
        for (answers) |answer_| if (answer_ == .gap) return given.missing(self.index, answer_.gap);
    }

    fn answer(self: *Caller, c: *Crate, calls: []const proc.Call, answers: []proc.Answer) !void {
        if (builtin.os.tag == .windows) {
            @memset(answers, .{ .gap = "macros do not run on Windows" });
            return;
        }
        var arena = heap.ArenaAllocator.init(heap.page_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var r: Run = .{
            .a = a,
            .c = c,
            .caller = self,
            .calls = calls,
            .answers = answers,
            .env = try self.environment(a),
        };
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
        const program = try self.macros.program(self.macros, c.a, id, try macros.listed(a, c.home(macro))) orelse
            return error.MacroProgramNotCompiled;
        const found: Home = .{ .id = id, .program = program, .list = try macros.registered(c.a, c.home(macro)) };
        self.why = "";
        try self.homes.put(c.a, macro.owner(), found);
        return found;
    }

    /// The variables rustc would have. `Run.start` adds those that name a directory.
    fn environment(self: *const Caller, a: A) ![]const Env {
        var out: ArrayList(Env) = .empty;
        for (self.env) |v| {
            for ([_]S{ "CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH", "OUT_DIR" }) |name| {
                if (mem.eql(u8, v.name, name)) break;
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
    regions: []const host.server.Region = &.{},
    wide: bool = false,
    /// Why it wants the files of the package.
    why: S = "",
    /// Its key while the macro crate remembers nothing.
    alone: Digest = undefined,

    /// Its key after the calls in `chain`.
    fn key(w: *const Work, chain: ?Digest) Digest {
        return if (chain) |c| Memory.add(c, w.alone) else w.alone;
    }

    fn before(_: void, x: Work, y: Work) bool {
        return switch (mem.order(u8, &x.home.id, &y.home.id)) {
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
    pending: ArrayList(Work) = .empty,
    grants: [2]?Grant = @splat(null),

    fn failed(r: *Run, call: usize, err: anyerror, detail: S) !void {
        if (err == error.OutOfMemory or err == error.Canceled) return err;
        const text = mem.trim(u8, detail, " \r\n");
        r.answers[call] = .{ .gap = try mem.concat(
            r.c.a,
            u8,
            &.{ @errorName(err), if (text.len == 0) "" else ": ", text[0..@min(text.len, 300)] },
        ) };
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
        const variables = try spans.finish(r.c, &r.c.macros.variables);
        return .{
            .variables = variables,
            .call = at,
            .home = home,
            .index = @intCast(index),
            .origins = spans.origins.items,
            .until = spans.until.items,
            .input = input,
            .args = if (call.kind == .attribute) args orelse empty else null,
        };
    }

    fn grant(r: *Run, wide: bool) !Grant {
        const slot = &r.grants[@intFromBool(wide)];
        if (slot.*) |g| return g;
        const io = r.caller.macros.io;
        const package = r.caller.units[r.caller.index].package.dir;
        if (wide) r.caller.macros.wide.store(true, .monotonic);
        slot.* = if (wide)
            .{ .source = package, .digest = try cache.snapshot(r.a, io, package, .package, null) }
        else narrow: {
            const text = Dir.cwd().readFileAlloc(
                io,
                try join(r.a, &.{ package, cargo_toml }),
                r.a,
                .limited(4 << 20),
            ) catch |err| switch (err) {
                error.FileNotFound => null,
                else => return err,
            };
            var h = Hash.init(.{});
            cache.add(&h, if (text == null) "none" else cargo_toml);
            cache.add(&h, text orelse "");
            const digest = cache.finish(&h);
            const dir = try join(r.a, &.{ r.caller.macros.home, "manifests", &std.fmt.bytesToHex(digest, .lower) });
            try Dir.cwd().createDirPath(io, dir);
            if (text) |bytes| {
                const path = try join(r.a, &.{ dir, cargo_toml });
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
        if (tools) |by| {
            for ([_]S{ "expansion-v3", by, macros.program, &w.home.id, fs.path.basename(w.home.program) }) |part| {
                cache.add(&h, part);
            }
        }
        for ([_]S{
            dense.one(&w.index),                     w.input,
            if (w.args == null) "" else "attribute", w.args orelse "",
            if (w.wide) "package" else "manifest",   g.source,
            &g.digest,
        }) |part| {
            cache.add(&h, part);
        }
        for (r.env) |v| {
            cache.add(&h, v.name);
            cache.add(&h, v.value);
        }
        cache.add(&h, if (r.caller.output) |o| &o.digest else "");
        for (w.places) |p| {
            cache.add(&h, p.file);
            for ([_]u64{ p.start, p.end, p.line, p.column }) |n| cache.add(&h, dense.one(&n));
            cache.add(&h, dense.one(&p.context));
            cache.add(&h, dense.one(&p.call));
        }
        for (w.regions) |part| {
            cache.add(&h, part.file);
            cache.add(&h, dense.one(&part.start));
            cache.add(&h, part.text);
        }
        // They have numbers too, which the ones that the macro makes come after.
        if (w.variables.len != 0) {
            cache.add(&h, "variables");
            cache.add(&h, mem.sliceAsBytes(w.variables));
        }
        return cache.finish(&h);
    }

    /// The macro crate is not in it, but in the key of what is compiled.
    fn answered(r: *Run, w: *const Work, bytes: S) !void {
        const given = r.caller.macros.given orelse return;
        if (!given.collect_keys) return;
        var h = Hash.init(.{});
        cache.add(&h, dense.one(&@as(u64, r.caller.index)));
        cache.add(&h, &try r.identify(w, null));
        cache.add(&h, bytes);
        try given.add(cache.finish(&h));
    }

    /// Settles all that is pending. A call that needs more joins the next round.
    fn round(r: *Run) !void {
        const now = r.pending.items;
        r.pending = .empty;
        var works: ArrayList(Work) = .empty;
        for (now) |*w| {
            r.identified(w) catch |err| {
                try r.failed(w.call, err, w.why);
                continue;
            };
            try works.append(r.a, w.*);
        }
        mem.sort(Work, works.items, {}, Work.before);
        var first: usize = 0;
        while (first < works.items.len) {
            var last = first + 1;
            while (last < works.items.len and mem.eql(u8, &works.items[first].home.id, &works.items[last].home.id)) {
                last += 1;
            }
            try r.group(works.items[first..last]);
            first = last;
        }
    }

    /// Sets its key. A call that asked for its positions in an earlier run gets them at once.
    fn identified(r: *Run, w: *Work) !void {
        w.alone = try r.identify(w, r.caller.macros.tools);
        if (w.places.len == 0 and
            try Transcript.load(r.a, r.caller.macros.records, r.caller.macros.io, asks(w)) != null)
        {
            try r.placed(w);
        }
    }

    fn placed(r: *Run, w: *Work) !void {
        try r.locate(w);
        w.alone = try r.identify(w, r.caller.macros.tools);
    }

    /// The key of the note that a call, sent without positions, asked for them.
    fn asks(w: *const Work) Digest {
        var h = Hash.init(.{});
        cache.add(&h, "positions");
        cache.add(&h, &w.alone);
        return cache.finish(&h);
    }

    /// What one run said about a call, and which calls the macro remembered then.
    const Ran = struct {
        after: ?Digest,
        said: union(enum) { answer: batch.Reading.One, failed: struct { err: anyerror, detail: S } },

        fn asked(x: Ran) bool {
            return x.said == .answer and x.said.answer.answer == .positions;
        }
    };

    /// The calls of one macro crate, in order. What is not stored runs together, before it is known which calls the
    /// macro remembers. So an answer counts only if it came after the same calls that are settled by then.
    /// A call that asks for its positions gets them in its turn, and so does each that asked in the same run: one by
    /// one, every one of them would make what ran after it worthless.
    fn group(r: *Run, works: []Work) !void {
        const m = r.caller.macros;
        const slot = try r.caller.memories.getOrPutValue(r.c.a, works[0].home.id, .{});
        const memory = slot.value_ptr;
        const ran = try r.a.alloc(?Ran, works.len);
        @memset(ran, null);
        // Set once answers were lost because a call before them changed something. Then each run has all that is left.
        var lost = false;
        for (works, ran, 0..) |*w, *known, i| {
            const answer: ?batch.Reading.One = while (true) {
                const key = w.key(memory.chain);
                if (known.*) |x| {
                    if (!std.meta.eql(x.after, memory.chain)) {
                        lost = true;
                    } else if (x.asked()) {
                        known.* = null;
                        r.placed(w) catch |err| {
                            try r.failed(w.call, err, "");
                            break null;
                        };
                        for (works[i + 1 ..], ran[i + 1 ..]) |*other, *its| {
                            if (its.*) |y| {
                                if (y.asked()) {
                                    its.* = null;
                                    // Its own turn reports what is wrong with it.
                                    r.placed(other) catch |err| if (err == error.OutOfMemory) return err;
                                }
                            }
                        }
                        continue;
                    } else switch (x.said) {
                        .answer => |said| {
                            try (Transcript{ .generated = @splat(0), .stdout = said.bytes, .stderr = "" }).publish(
                                m.records,
                                m.io,
                                key,
                            );
                            break said;
                        },
                        .failed => |why| {
                            try r.failed(w.call, why.err, why.detail);
                            break null;
                        },
                    }
                }
                if (try r.load(w, key)) |x| break x;
                try r.runMissing(works[i..], ran[i..], memory, lost);
            };
            const one = answer orelse continue;
            try r.answered(w, one.bytes);
            // One that is asked again was never here for the macro.
            if (!try r.settle(w, one.answer) or !one.changed) continue;
            try memory.earlier.append(r.c.a, try kept(r.c.a, request(w)));
            memory.chain = Memory.add(memory.chain, w.key(memory.chain));
            r.c.remembered = true;
        }
    }

    fn load(r: *Run, w: *const Work, key: Digest) !?batch.Reading.One {
        const record = try Transcript.load(r.a, r.caller.macros.records, r.caller.macros.io, key) orelse return null;
        var reading: batch.Reading = .{ .bytes = .{ .rest = record.stdout } };
        const one = try reading.next(r.a, request(w));
        try reading.end();
        return one;
    }

    /// Runs the first call, and with it those after it that have no answer either. `all`: also those whose answer
    /// counts only if the calls before them change nothing.
    fn runMissing(r: *Run, works: []const Work, ran: []?Ran, memory: *const Memory, all: bool) !void {
        var together: ArrayList(usize) = .empty;
        var bytes: usize = 0;
        for (works, 0..) |*w, i| {
            if (i != 0) {
                if (w.wide != works[0].wide or together.items.len == most_calls) break;
                if (!all) if (ran[i]) |x| if (std.meta.eql(x.after, memory.chain)) continue;
                if (try r.load(w, w.key(memory.chain)) != null) continue;
                if (bytes + w.input.len > most_input) break;
            }
            bytes += w.input.len;
            try together.append(r.a, i);
        }
        try r.launch(works, together.items, ran, memory);
    }

    /// A request that lives as long as the crate.
    fn kept(a: A, q: batch.Request) !batch.Request {
        var own = q;
        own.input = try a.dupe(u8, q.input);
        if (q.attribute) |x| own.attribute = try a.dupe(u8, x);
        own.spans = try a.dupe(Location, q.spans);
        const regions = try a.dupe(host.server.Region, q.regions);
        for (regions) |*region| region.text = try a.dupe(u8, region.text);
        own.regions = regions;
        return own;
    }

    fn request(w: *const Work) batch.Request {
        return .{
            .index = w.index,
            .globals = .{ def_site, call_site, mixed_site },
            .spans = w.places,
            .regions = w.regions,
            .unplaced = @intCast(w.origins.len),
            .input = w.input,
            .attribute = w.args,
        };
    }

    /// Host-level failures affect every call in the batch alike, so bisecting cannot isolate a bad macro.
    fn isHostFailure(err: anyerror) bool {
        return switch (err) {
            error.HostMachineBusy,
            error.HostConfinementUnavailable,
            error.HostSupervisorFailed,
            => true,
            else => false,
        };
    }

    fn launch(r: *Run, works: []const Work, together: []const usize, ran: []?Ran, memory: *const Memory) !void {
        var detail: S = "";
        const list = try r.a.alloc(Work, together.len);
        for (list, together) |*w, i| w.* = works[i];
        const done = r.start(list, memory.earlier.items, &detail) catch |err| {
            if (err == error.OutOfMemory or err == error.Canceled) return err;
            // Host resource/confinement failures affect the whole batch equally; bisecting only multiplies retries.
            // A single-call crash, limit, or broken answer says nothing about other calls.
            if (isHostFailure(err) or list.len == 1) {
                for (together) |i| {
                    ran[i] = .{ .after = memory.chain, .said = .{ .failed = .{ .err = err, .detail = detail } } };
                }
                return;
            }
            try r.launch(works, together[0 .. list.len / 2], ran, memory);
            return r.launch(works, together[list.len / 2 ..], ran, memory);
        };
        var chain = memory.chain;
        for (list, together, done) |*w, i, one| {
            ran[i] = .{ .after = chain, .said = .{ .answer = one } };
            if (one.answer == .positions) {
                try (Transcript{ .generated = @splat(0), .stdout = one.bytes, .stderr = "" }).publish(
                    r.caller.macros.records,
                    r.caller.macros.io,
                    asks(w),
                );
            }
            if (one.changed) chain = Memory.add(chain, w.key(chain));
        }
    }

    /// Runs `works` after `earlier`, and answers for `works`.
    fn start(r: *Run, works: []const Work, earlier: []const batch.Request, detail: *S) ![]const batch.Reading.One {
        const a = r.a;
        const m = r.caller.macros;
        if (m.started) |n| n.* += 1;
        const g = try r.grant(works[0].wide);
        const requests = try a.alloc(batch.Request, earlier.len + works.len);
        @memcpy(requests[0..earlier.len], earlier);
        for (requests[earlier.len..], works) |*q, *w| q.* = request(w);
        var name: [16]u8 = undefined;
        m.io.random(&name);
        const out = try join(a, &.{ m.home, "running", &std.fmt.bytesToHex(name, .lower) });
        try Dir.cwd().createDirPath(m.io, out);
        defer Dir.cwd().deleteTree(m.io, out) catch |err| std.debug.print("{s}: {t}\n", .{ out, err });
        const manifest: []const Env = &.{.{
            .name = "CARGO_MANIFEST_PATH",
            .value = try join(a, &.{ g.source, cargo_toml }),
        }};
        const seen = try mem.concat(a, Env, &.{ r.env, manifest });
        var reads: []const S = &.{};
        if (r.caller.output) |o| reads = try a.dupe(S, &.{o.out_dir});
        const packet = try batch.encode(
            a,
            requests,
            g.source,
            if (r.caller.output) |o| o.out_dir else null,
            reads,
            seen,
        );
        var runner: host.Runner = .{
            .io = m.io,
            .worker = m.worker,
            .reads = reads,
            .program = .{ .macro_library = m.library },
        };
        defer detail.* = runner.diagnostic;
        const ran = try runner.expand(
            a,
            works[0].home.program,
            g.source,
            out,
            try r.within(seen, works[0].wide, out),
            packet,
        );
        var reading: batch.Reading = .{ .bytes = .{ .rest = ran.stdout } };
        const done = try a.alloc(batch.Reading.One, requests.len);
        for (done, requests) |*one, q| one.* = try reading.next(a, q);
        try reading.end();
        return done[earlier.len..];
    }

    /// Only a run over the whole package can ask for the real path of a file, which macro_parents.c starts it again
    /// for.
    fn within(r: *Run, seen: []const Env, wide: bool, out: S) ![]const Env {
        const own = [_]Env{
            .{ .name = "BLAZE_MACRO_HOST", .value = r.caller.macros.library },
            .{ .name = "BLAZE_MACRO_AGAIN", .value = out },
        };
        return mem.concat(r.a, Env, &.{ seen, own[0..if (wide) 2 else 1] });
    }

    /// False when the call is pending again.
    fn settle(r: *Run, w: *const Work, answer: batch.Answer) !bool {
        const c = r.c;
        const out = &r.answers[w.call];
        var more = w.*;
        switch (answer) {
            .positions => return error.MacroAskedAgain,
            .refused, .panicked => |why| if (!w.wide) {
                more.wide = true;
                more.why = why;
                try r.pending.append(r.a, more);
                return false;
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
                if (!w.wide and
                    (message != null or
                        mem.find(u8, e.frame, "compile_error") != null or
                        mem.find(u8, e.frame, (try r.grant(false)).source) != null))
                {
                    more.wide = true;
                    more.why = message orelse "";
                    try r.pending.append(r.a, more);
                    return false;
                }
                if (message) |text| {
                    out.* = .{ .reported = try c.a.dupe(u8, text) };
                    return true;
                }
                out.* = .{ .tokens = r.tokens(w, e) catch |err| {
                    try r.failed(w.call, err, "");
                    return true;
                } };
            },
        }
        return true;
    }

    fn tokens(r: *Run, w: *const Work, e: batch.Expansion) !Tokens {
        const site = w.origins[@backingInt(call_site) - 1];
        // The longest answer that the frame allows is twice as long as the usual one.
        const top = r.c.scratch.mark();
        defer r.c.scratch.rewind(top);
        const read = try expansion.tokens(
            r.c.scratch.allocator(),
            r.c.symbols,
            e.frame,
            try expansion.allOrigins(r.a, w.origins, e.derived),
            site,
        );
        const from = read.origin.loose;
        for (from, read.tags) |o, tag| {
            if (o.context == unnamed and (tt.ident(tag) or tag == .lifetime)) return error.UnsupportedDefinitionSite;
        }
        // `Crate.source` copies them again, so they go with the crate's tables.
        const a = r.c.work;
        const origins = try a.dupe(Tokens.Origin, from);
        // Hygiene says nothing about punctuation and literals.
        for (origins) |*o| {
            if (o.context == unnamed) {
                o.context = site.context;
            }
        }
        return .{
            .tags = try a.dupe(std.meta.Child(@TypeOf(read.tags)), read.tags),
            .text = .{ .all = try a.dupe(ids.Symbol, read.text.all) },
            .origin = .{ .loose = origins },
            .edition = read.edition,
        };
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
    fn locate(r: *Run, w: *Work) !void {
        const at = r.calls[w.call].at;
        const call = try r.c.find(at, null) orelse return error.MacroCallWithoutPlace;
        const list = try r.a.alloc(Location, w.origins.len);
        const Part = struct { file: S, bytes: S, start: u64, end: u64 };
        const parts = try r.a.alloc(Part, list.len);
        const number = r.numbered(at);
        for (list, parts, w.origins, w.until, 1..) |*loc, *part, o, until, own| {
            const spot = (if (own > 3 and o.context == .root)
                try r.c.findSpan(o.span)
            else
                null) orelse call;
            var end = spot.offset + spot.len;
            if (until != own) {
                const last = w.origins[until - 1];
                if (last.context == .root) {
                    if (try r.c.findSpan(last.span)) |close| {
                        if (close.text == spot.text and close.offset >= spot.offset) {
                            end = close.offset + @max(1, close.len);
                        }
                    }
                }
            }
            end = @min(end, spot.text.len);
            const stands = spot.text.place(spot.offset);
            const context: u32 = if (own <= host.server.mixed_context)
                @intCast(own)
            else if (o.context == .root)
                0
            else
                try std.math.add(u32, host.server.mixed_context, @backingInt(o.context));
            loc.* = .{
                .context = context,
                .call = if (own <= host.server.mixed_context) number else 0,
                .file = spot.file,
                .local = spot.file,
                .start = spot.offset,
                .end = end,
                .line = stands.line,
                .column = stands.column,
                .parent = null,
                .source = @fromBackingInt(@as(u32, @intCast(own))),
                .variable = if (w.variables.len != 0) w.variables[own - 1] else 0,
            };
            part.* = .{
                .file = spot.file,
                .bytes = spot.text.bytes orelse return error.MacroSourceNotHeld,
                .start = spot.offset,
                .end = end,
            };
        }
        mem.sort(Part, parts, {}, struct {
            fn before(_: void, x: Part, y: Part) bool {
                return switch (mem.order(u8, x.file, y.file)) {
                    .lt => true,
                    .gt => false,
                    .eq => x.start < y.start,
                };
            }
        }.before);
        // Tokens of one call stand together, but what a macro wrote can be anywhere in the file.
        const most_gap = 1 << 14;
        var regions: ArrayList(host.server.Region) = .empty;
        var i: usize = 0;
        while (i < parts.len) {
            var whole = parts[i];
            i += 1;
            while (i < parts.len and
                parts[i].start <= whole.end + most_gap and
                mem.eql(u8, parts[i].file, whole.file)) : (i += 1)
            {
                whole.end = @max(whole.end, parts[i].end);
            }
            try regions.append(r.a, .{
                .file = whole.file,
                .start = whole.start,
                .text = whole.bytes[@intCast(whole.start)..@intCast(whole.end)],
            });
        }
        w.places = list;
        w.regions = regions.items;
    }
};

/// Numbers the spans of one call from 1, in the order they are added.
const Spans = struct {
    const Variables = @import("../names/transcribe.zig").Variables;
    const Written = @import("../names/transcribe.zig").Written;
    const Compound = struct { first: u32, tag: TokenTag };

    a: A,
    origins: ArrayList(Tokens.Origin) = .empty,
    until: ArrayList(u32) = .empty,
    compounds: ArrayList(Compound) = .empty,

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
            const at: u32 = @intCast(i);
            const len = v.word(at).len;
            bytes += len;
            const origin = v.origin(at);
            span.* = .{ .token = try s.add(origin) };
            const tag = v.tokens.tags[i];
            if (v.mate(at) > i) {
                span.entire = try s.add(origin);
            } else if (len > 1 and tt.punctuation(tag)) {
                span.by_char = true;
                try s.compounds.append(s.a, .{ .first = @backingInt(span.token) - 1, .tag = tag });
                for (1..len) |_| _ = try s.add(origin);
            }
        }
        for (spans, input.first..) |span, i| {
            if (span.entire) |entire| {
                if (v.mate(@intCast(i)) >= input.last) return error.InvalidMacroRange;
                s.until.items[@backingInt(entire) - 1] = @backingInt(spans[v.mate(@intCast(i)) - input.first].token);
            }
        }
        return expansion.input(try s.a.alloc(u8, 64 + 128 * spans.len + 8 * bytes), v, input.first, spans);
    }

    fn finish(s: *Spans, c: *const Crate, known: *const Variables) ![]const u32 {
        const variables = try s.through(known);
        for (s.compounds.items) |op| {
            const len = tt.spelling(op.tag).len;
            for (s.origins.items[op.first..][0..len], 0..) |*o, i| {
                o.span = tt.within(o.span, tt.punctuationPart(op.tag, i, 1));
                if (o.context == .root and o.span.part.last != 0) o.span = try character(c, o.span);
            }
        }
        return variables;
    }

    // A later macro may join this character to another token. Keep the character's source token
    // when the joined operator has the same width as its written span.
    fn character(c: *const Crate, span: ids.Span) !ids.Span {
        const written = c.writtenRange(span) catch |err| return if (err == error.InvalidOffset) span else err;
        if (written.len != 1) return span;
        const src = written.span;
        const tokens = c.view(src.buffer).tokens;
        const starts = tokens.starts.?;
        var at = src.token;
        while (at < src.part.last and starts.at(at + 1) <= written.offset) at += 1;
        const tag = tokens.tags[at];
        if (!tt.punctuation(tag)) return span;
        const offset = written.offset - starts.at(at);
        if (offset >= tt.spelling(tag).len) return span;
        return .{ .buffer = src.buffer, .token = at, .part = tt.punctuationPart(tag, offset, 1) };
    }

    /// Adds the variables that the tokens came through, each once.
    fn through(s: *Spans, known: *const Variables) ![]const u32 {
        if (known.count() == 0) return &.{};
        const written = s.origins.items.len;
        var out: ArrayList(u32) = .empty;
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

test "rust.host split captures send a source span for each punctuation character" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src =
        \\macro_rules! sink { ($($x:tt)*) => {} }
        \\macro_rules! rest { ($($n:tt : $t:ty)*) => { sink!{$($n $t)*} } }
        \\rest!(x:Vec<u8>>=:Vec<Vec<u8>>=:u8);
    ;
    const c = try Fixture.example(a, src);
    defer c.symbols.deinit();
    const suffix = mem.find(u8, src, ">>=").? + 1;
    const prefix = mem.findLast(u8, src, ">>=").?;
    var seen: usize = 0;
    for (c.sources(), 0..) |source, buffer| {
        if (source.from != .call) continue;
        const view = c.view(@fromBackingInt(@as(u32, @intCast(buffer))));
        for (source.tokens.tags, 0..) |tag, i| {
            if (tag != .gt_eq and tag != .shr) continue;
            var spans: Spans = .{ .a = a };
            const at: u32 = @intCast(i);
            const marker = view.origin(0);
            for (0..3) |_| _ = try spans.add(marker);
            const token = view.origin(at);
            var known: Spans.Variables = .empty;
            try known.put(a, .{ .span = token.span, .context = token.context }, marker);
            const frame = try spans.encode(.{ .view = view, .first = at, .last = at + 1 });
            const variables = try spans.finish(&c, &known);
            var storage: [2]b.Tree = undefined;
            const trees = try b.decode(frame, &storage);
            try t.expectEqual(2, trees.len);
            for (trees, 0..) |tree, j| {
                const punct = tree.punct;
                const index = @backingInt(punct.span) - 1;
                try t.expect(variables[index] != 0);
                try t.expectEqualDeep(marker, spans.origins.items[variables[index] - 1]);
                const origin = spans.origins.items[index];
                const spot = try c.findSpan(origin.span) orelse return error.MissingLocation;
                try t.expectEqual((if (tag == .gt_eq) suffix else prefix) + j, spot.offset);
                try t.expectEqual(1, spot.len);
                try t.expectEqual(src[spot.offset], punct.ch);
                try t.expect(punct.joint);
            }
            const out = try expansion.tokens(a, c.symbols, frame, spans.origins.items, marker);
            try t.expectEqual(tag, out.tags[0]);
            try t.expectEqualDeep(token.span, out.origin.at(0).span);
            seen += 1;
        }
    }
    try t.expectEqual(2, seen);
}

test "rust.host reassembled punctuation spans the missing middle character" {
    try checkReassembled(">=+", .fat_arrow, .{ 1, 0 }, ">=");
    try checkReassembled(">>=", .gt_eq, .{ 0, 2 }, ">>=");
    try checkReassembled(">> =", .gt_eq, .{ 0, 2 }, ">> =");
    try checkReassembled(">> ==", .gt_eq, .{ 0, 2 }, ">> =");
    try checkReassembled(">> /* a longer gap */ =", .gt_eq, .{ 0, 2 }, ">> /* a longer gap */ =");
}

test "rust.host reassembled punctuation spans two source tokens without whitespace" {
    try checkReassembled("+==", .plus_eq, .{ 0, 2 }, "+==");
    try checkReassembled("++=", .plus_eq, .{ 0, 2 }, "++=");
    try checkReassembled("+==", .eq_eq, .{ 1, 2 }, "==");
}

test "rust.host reassembled punctuation keeps the narrower span after two macros" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = "macro_rules! sink { ($($x:tt)*) => {} } sink!(+==>);";
    const c = try Fixture.example(a, src);
    defer c.symbols.deinit();
    const file = c.view(@fromBackingInt(0));
    const open: u32 = @intCast(mem.findLast(TokenTag, file.tokens.tags, &.{.l_paren}).?);
    var input: proc.Input = .{ .view = file, .first = open + 1, .last = file.mate(open) };
    for (1..3) |round| {
        var spans: Spans = .{ .a = a };
        const frame = try spans.encode(input);
        _ = try spans.finish(&c, &.empty);
        var storage: [4]b.Tree = undefined;
        const trees = try b.decode(frame, &storage);
        try t.expectEqual(5 - round, trees.len);
        var bytes: [128]u8 = undefined;
        const answer = try b.encode(&bytes, trees[1..]);
        const out = try expansion.tokens(a, c.symbols, answer, spans.origins.items, file.origin(open));
        const view = try tt.index(a, c.symbols, try out.keep(a), @fromBackingInt(@as(u32, @intCast(round))));
        input = .{ .view = view, .first = 0, .last = @intCast(out.tags.len - 1) };
    }
    try t.expectEqual(TokenTag.fat_arrow, input.view.tokens.tags[0]);
    const spot = try c.findSpan(input.view.origin(0).span) orelse return error.MissingLocation;
    try t.expectEqualStrings("=>", src[spot.offset..][0..spot.len]);
}

fn checkReassembled(comptime original: S, expected: TokenTag, keep: [2]usize, source: S) !void {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = "macro_rules! sink { ($($x:tt)*) => {} } sink!(" ++ original ++ ");";
    const c = try Fixture.example(a, src);
    defer c.symbols.deinit();
    const file = c.view(@fromBackingInt(0));
    const open: u32 = @intCast(mem.findLast(TokenTag, file.tokens.tags, &.{.l_paren}).?);
    var first: Spans = .{ .a = a };
    const frame = try first.encode(.{ .view = file, .first = open + 1, .last = file.mate(open) });
    _ = try first.finish(&c, &.empty);
    var storage: [4]b.Tree = undefined;
    const trees = try b.decode(frame, &storage);
    try t.expect(trees.len > keep[1]);
    var bytes: [128]u8 = undefined;
    const answer = try b.encode(&bytes, &.{ trees[keep[0]], trees[keep[1]] });
    const out = try expansion.tokens(a, c.symbols, answer, first.origins.items, file.origin(open));
    try t.expectEqual(expected, out.tags[0]);
    const view = try tt.index(a, c.symbols, try out.keep(a), @fromBackingInt(1));
    var second: Spans = .{ .a = a };
    const next = try second.encode(.{ .view = view, .first = 0, .last = 1 });
    _ = try second.finish(&c, &.empty);
    const puncts = try b.decode(next, &storage);
    try t.expectEqual(2, puncts.len);
    for (puncts, tt.spelling(expected), 0..) |tree, ch, i| {
        try t.expectEqual(ch, tree.punct.ch);
        const origin = second.origins.items[@backingInt(tree.punct.span) - 1];
        const spot = try c.findSpan(origin.span) orelse return error.MissingLocation;
        const want = if (source.len == puncts.len) source[i..][0..1] else source;
        try t.expectEqualStrings(want, src[spot.offset..][0..spot.len]);
        const offset = mem.findLast(u8, src, source).?;
        try t.expectEqual(if (source.len == puncts.len) offset + i else offset, spot.offset);
    }
}

const Fixture = struct {
    const names = @import("../names/crate.zig");

    fn example(a: A, src: S) !Crate {
        const t = std.testing;
        const symbols = try a.create(tt.Symbols);
        try symbols.init(a);
        errdefer symbols.deinit();
        const c = try names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "example",
            .file = src,
            .read = proc.Fake.read,
            .edition = .rust2021,
        });
        try t.expectEqual(0, c.faults().len);
        return c;
    }

    fn read(a: A, path: S) anyerror!S {
        return Dir.cwd().readFileAlloc(std.testing.io, path, a, .limited(1 << 20));
    }

    fn unit(
        name: S,
        dir: S,
        kind: @FieldType(@FieldType(Unit, "target"), "kind"),
        dependencies: @FieldType(Unit, "dependencies"),
    ) Unit {
        return .{
            .package = .{ .dir = dir, .name = name, .version = "1.0.0" },
            .target = .{ .kind = kind, .name = name, .path = "lib.rs" },
            .root = "",
            .crate_name = name,
            .edition = .rust2021,
            .features = &.{},
            .cfgs = &.{},
            .env = &.{},
            .run_env = &.{},
            .dependencies = dependencies,
            .build_script = null,
            .host = true,
            .harness = false,
        };
    }

    fn program(m: *const Macros, a: A, _: Digest, _: []const macros.Macro) anyerror!?S {
        if (mem.eql(u8, m.library, "/none/library")) return null;
        return try join(a, &.{ fs.path.dirname(m.library).?, "macro_program" });
    }

    /// The faults of a crate `text` that calls the fixture's macros. `declares` are its items after.
    fn check(a: A, m: *const Macros, dir: S, text: S, declares: []const S, faults: []const S) !void {
        const t = std.testing;
        const syms = try a.create(names.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const lib = try a.create(Crate);
        lib.* = try names.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "m",
            .file = "src/rust/host/fixture_macros.rs",
            .read = read,
            .edition = .rust2021,
        });
        const path = try join(a, &.{ dir, "lib.rs" });
        try Dir.cwd().writeFile(t.io, .{ .sub_path = path, .data = text });
        const units = [_]Unit{
            unit("m", dir, .proc_macro, &.{}),
            unit(caller_name, dir, .lib, &.{.{ .unit = 0, .extern_name = "m" }}),
        };
        const asks = try m.expander(a, &units, &.{ lib, null }, 1, &.{}, null);
        const c = try names.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = caller_name,
            .file = path,
            .read = read,
            .edition = .rust2021,
            .deps = &.{.{ .name = "m", .crate = lib }},
            .expander = asks,
        });
        errdefer for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        try t.expectEqual(faults.len, c.faults().len);
        for (faults) |want| {
            for (c.faults()) |got| {
                if (mem.startsWith(u8, got.text, want)) break;
            } else return error.MissingFault;
        }
        for (declares) |name| {
            if (c.lookup(c.table.root, .types, try syms.intern(name)) == null) {
                std.debug.print("no {s}\n", .{name});
                return error.MissingItem;
            }
        }
    }
};

/// Puts `after` in for the only function of the crate `text`.
fn putIn(a: A, m: *const Macros, dir: S, text: S, after: S) !*const Crate {
    const splice = @import("../names/splice.zig");
    const names = Fixture.names;
    const syms = try a.create(names.Symbols);
    try syms.init(a);
    const lib = try a.create(Crate);
    lib.* = try names.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "m",
        .file = "src/rust/host/fixture_macros.rs",
        .read = Fixture.read,
        .edition = .rust2021,
    });
    const path = try join(a, &.{ dir, "lib.rs" });
    try Dir.cwd().writeFile(std.testing.io, .{ .sub_path = path, .data = text });
    const units = try a.dupe(
        Unit,
        &.{
            Fixture.unit("m", dir, .proc_macro, &.{}),
            Fixture.unit(caller_name, dir, .lib, &.{.{ .unit = 0, .extern_name = "m" }}),
        },
    );
    const built = try a.dupe(?*const Crate, &.{ lib, null });
    const c = try a.create(Crate);
    c.* = try names.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(1),
        .name = caller_name,
        .file = path,
        .read = Fixture.read,
        .edition = .rust2021,
        .deps = &.{.{ .name = "m", .crate = lib }},
        .again = true,
        .expander = try m.expander(a, units, built, 1, &.{}, null),
    });
    try std.testing.expectEqual(0, c.faults().len);
    try splice.prepare(a, c, &.empty);
    var scratch: @import("../scratch.zig").Scratch = .init(a);
    _ = try splice.into(
        a,
        &scratch,
        c,
        &.{c},
        try .of(a, &.{c}),
        try m.expander(a, units, built, 1, &.{}, null),
        &.{.{ .buffer = @fromBackingInt(0), .src = after }},
    );
    return c;
}

test "rust.host a macro call without a program is a gap with its reason" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var wide: atomic.Value(bool) = .init(false);
    var m: Macros = .{
        .wide = &wide,
        .io = t.io,
        .home = dir,
        .worker = "/none",
        .library = "/none/library",
        .tools = "",
        .records = tmp.dir,
        .program = Fixture.program,
        .ids = &.{ @splat(1), null },
    };
    var given: Macros.Given = .{ .a = a, .io = t.io, .collect_keys = false };
    m.given = &given;
    try given.requireComplete();
    const here = builtin.os.tag != .windows;
    try Fixture.check(
        a,
        &m,
        dir,
        "#[derive(m::Show)] pub struct A;",
        &.{"A"},
        &.{if (here) "Show: MacroProgramNotCompiled" else "Show: macros do not run on Windows"},
    );
    try t.expectError(error.MissingHostMacroAnswer, given.requireComplete());
    try t.expectEqualStrings(if (here) "MacroProgramNotCompiled" else "macros do not run on Windows", given.gap.?.why);
    m.ids = &.{ null, null };
    try Fixture.check(
        a,
        &m,
        dir,
        "m::same!{}",
        &.{},
        &.{if (here) "same: MacroCrateWaitsForBuildScript" else "same: macros do not run on Windows"},
    );
}

test "rust.host confined macros answer an ordinary crate, once per input" {
    const t = std.testing;
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const root = t.environ.getPosix("BLAZE_HOST_FIXTURE") orelse return error.SkipZigTest;
    var arena = heap.ArenaAllocator.init(t.allocator);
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
    var wide: atomic.Value(bool) = .init(false);
    var m: Macros = .{
        .wide = &wide,
        .io = t.io,
        .home = home,
        .worker = try join(a, &.{ root, "worker" }),
        .library = try join(a, &.{ root, "macros.dylib" }),
        .tools = "",
        .records = records,
        .program = Fixture.program,
        .ids = &.{ @splat(1), null },
    };
    const calls =
        "#[derive(m::Show)] struct A { #[show] a: u8 }\nm::same!{ #[derive(m::Show)] pub struct B; }\n m::placed!{ x } m::reads!{} m::opens!{}\n#[derive(m::Show)] enum E {}\n#[m::beside(Extra)] #[derive(m::Show)] struct F; impl F { #[m::beside()] fn f(&self) {} }\nm::joined!{ x + yz }\nm::parts!{ ab /* é */ cd }";
    const made = [_]S{
        "AShown", "B",     "BShown", "Line3Column14",     "Noted",
        "Closed", "Extra", "FShown", "Line6Column13To19", "Parts",
    };
    // One crash does not take the calls beside it along.
    try Fixture.check(a, &m, dir, calls ++ " m::crash!{}", &made, &.{ "crash: Host", "Show panicked: only structs" });
    try Fixture.check(
        a,
        &m,
        dir,
        "m::real!{} m::real!{ x }",
        &.{"Real"},
        &.{"real panicked: no hosts: Os { code: 1, kind: PermissionDenied, message: \"Operation not permitted\" } (the sandbox refused /etc/hosts)"},
    );
    // Another library that says the same changes nothing that follows from the answers.
    var said: [3]Digest = undefined;
    for (&said, [_]S{ "one", "two", "two" }, [_]S{ "A", "A", "Z" }) |*digest, tools, name| {
        var given: Macros.Given = .{ .a = a, .io = t.io };
        m.given = &given;
        m.tools = tools;
        try Fixture.check(
            a,
            &m,
            dir,
            try std.fmt.allocPrint(
                a,
                "#[derive(m::Show)] struct {s} {{ #[show] a: u8 }} m::same!{{ pub struct B; }}",
                .{name},
            ),
            &.{"B"},
            &.{},
        );
        try t.expectEqual(2, given.list.items.len);
        digest.* = given.digest();
    }
    m.given = null;
    m.tools = "";
    try t.expectEqual(said[0], said[1]);
    try t.expect(!mem.eql(u8, &said[1], &said[2]));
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
    // What a macro remembers, also after an edit of what it saw first, and in another round.
    const remembered = "m::keeps!{ A } m::same!{ m::tells!{ late } } m::keeps!{ B } m::tells!{} m::keeps!{ C }";
    try Fixture.check(a, &m, dir, remembered, &.{ "ToldAB", "ToldABC" }, &.{});
    const edited = "m::keeps!{ D } m::same!{ m::tells!{ late } } m::keeps!{ B } m::tells!{} m::keeps!{ C }";
    try Fixture.check(a, &m, dir, edited, &.{ "ToldDB", "ToldDBC" }, &.{});
    // Calls that change something and ask where they stand take one more run together, not one more each.
    var runs: usize = 0;
    m.started = &runs;
    const counted = "m::counts!{}\nm::counts!{}\nm::counts!{}\nm::counts!{}\nm::counts!{}\nm::counts!{}\n";
    const lines = [_]S{
        "Counted1Line1",
        "Counted2Line2",
        "Counted3Line3",
        "Counted4Line4",
        "Counted5Line5",
        "Counted6Line6",
    };
    try Fixture.check(a, &m, dir, counted, &lines, &.{});
    try t.expectEqual(2, runs);
    m.started = null;
    // An edited body that is put in asks as one that is read. Another input runs the macro.
    const body = "fn f() { m::same!{ struct A; } }";
    const other = "fn f() { m::same!{ struct Else; } }";
    const worker = m.worker;
    try t.expectEqual(0, (try putIn(a, &m, dir, body, "fn f() { let _x = 1; m::same!{ struct A; } }")).faults().len);
    m.worker = "/none";
    try t.expectEqual(0, (try putIn(a, &m, dir, body, "fn f() { let _x = 2; m::same!{ struct A; } }")).faults().len);
    try t.expectError(error.NotSpliced, putIn(a, &m, dir, body, other));
    m.worker = worker;
    try t.expectEqual(0, (try putIn(a, &m, dir, body, other)).faults().len);
    // What a macro remembers: before the edit, and because of it.
    try t.expectError(error.NotSpliced, putIn(a, &m, dir, "fn f() { m::keeps!{ A } }", "fn f() {}"));
    try t.expectError(error.NotSpliced, putIn(a, &m, dir, body, "fn f() { m::keeps!{ A } }"));
    // No worker: every answer is a stored one. A moved call keeps its answer unless it asked for its place.
    m.worker = "/none";
    try Fixture.check(a, &m, dir, "#[derive(m::Show)] struct A { #[show] a: u8 }", &.{"AShown"}, &.{});
    try Fixture.check(a, &m, dir, "\n\n\n#[derive(m::Show)] struct A { #[show] a: u8 }", &.{"AShown"}, &.{});
    try Fixture.check(a, &m, dir, edited, &.{ "ToldDB", "ToldDBC" }, &.{});
    try Fixture.check(a, &m, dir, remembered, &.{ "ToldAB", "ToldABC" }, &.{});
    try Fixture.check(a, &m, dir, counted, &lines, &.{});
    // It ran after others then, and they changed nothing that it could see.
    try Fixture.check(a, &m, dir, "#[derive(m::Show)] pub struct B;", &.{"BShown"}, &.{});
    try Fixture.check(a, &m, dir, "\n\n\n\n m::placed!{ x }", &.{}, &.{"placed: "});
    try Fixture.check(a, &m, dir, "#[derive(m::Show)] struct C;", &.{}, &.{"Show: "});
}

test "rust.host host-level failures are not bisected" {
    const t = std.testing;
    try t.expect(Run.isHostFailure(error.HostMachineBusy));
    try t.expect(Run.isHostFailure(error.HostConfinementUnavailable));
    try t.expect(Run.isHostFailure(error.HostSupervisorFailed));
    try t.expect(!Run.isHostFailure(error.HostGuestFailed));
    try t.expect(!Run.isHostFailure(error.HostMemoryExceeded));
    try t.expect(!Run.isHostFailure(error.HostTimeExceeded));
    try t.expect(!Run.isHostFailure(error.InvalidMacroAnswer));
}
