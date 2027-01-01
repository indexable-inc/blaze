//! Scores the front end, one rung at a time, over a directory of crates. Every file is measured alone, so one missing
//! feature never hides another. zig build ladder -- DIR --rung=syntax [--all-files] [--failures] [--jobs=1] zig build
//! ladder -- DIR --rung=syntax --oracle asks rustc about each file that we refuse. See refusals.zig. zig build ladder --
//! DIR --rung=code --twice makes each shared instance in its program too: `RecordDiffers` is a bug. zig build ladder --
//! DIR.. --rung=code --stored=STORE makes each crate from nothing, from what the crates before it left in STORE, and
//! from all of it, and refuses other code. zig build ladder -- DIR.. --rung=code --corpus=COPY takes the outputs of
//! build scripts and macros from COPY/host and writes new ones there, in place of ~/.blaze/corpus: for packages of a
//! copy whose src is a link. zig build ladder -- src/rust/mono --rung=run [--only=hex,regex] [--twice] Compiles and
//! runs the programs against rustc's. With --twice it also builds them from nothing with 1 and with --jobs threads and
//! compares every byte. See steady.zig. dev round does so for a few, with FULL=1 for all. zig build ladder -- --score
//! [CORPUS] [--rung=flow] [--all | --ranks=A-B] [--jobs=4] Every function of the pinned sysroot and the first 300 roots
//! (all 5,000 with --all) on every rung: ok, gap (we say we do not support it) or wrong (we report an error, or broke
//! our own rule). --rung stops there, after the rungs before it, into ladder-300.flow.ledger: `dev fast ladder --score --rung=flow`
//! after an edit. --ranks=301-1000 scores those crates alone, so that several checkouts can share the 5,000. --crates=FILE --ledger=FILE
//! scores the crates that the file names, a NAME-VERSION on each line. src/ladder/shards.txt pins the parallel and cfg
//! regressions. commands.zig owns the tiny script and macro fixtures. --score --verify-store=NEW_DIR [--crates=FILE]
//! scores one target twice. The first pass fills an empty body store, the second reads those bodies without adding any.
//! Keep empty.ledger and seeded.ledger for --same across shards. Saved to --ledger=FILE, or ~/.blaze/ladder-{300,5000}.ledger
//! beside the one it replaces. A score starts only when the store has the outputs of 99% of the build scripts and
//! macros it asks for, or with --without-outputs. --second=FILE has the full borrow check confirm each body that its
//! shortcut accepts. --forms=FILE writes which forms of code each crate has, and `LEDGER --sample --forms=FILE` prints
//! the cheapest crates that have them all, for --crates: what to score after a change to `mono/` or `code/`. --from=LEDGER
//! takes the code rows of LEDGER over where only `body/` or `flow/` changed and gave the code rung the same. --since=LEDGER
//! scores only the crates that LEDGER has something against and a tenth of the others, in turn. The rest is skipped: it
//! keeps an age in the new ledger and counts as nothing. --limit=300: a crate that needs more G instructions is `gap
//! time`. One that crashes the scorer is `wrong crash`.
//! zig build ladder -- --compare OLD NEW   (--compare-part: NEW was asked about some of OLD's crates only)
//! What was ok in ledger OLD and is not in NEW, by cause, with places. Exit 1 when there is any. zig build ladder -- --same --ranks=A-B
//! [--corpus=DIR] WHOLE SHARD SHARD... Each shard covers the next contiguous range. Worker completion order within a
//! shard is immaterial. zig build ladder -- --same OLD NEW Whether both have the same rows and counts, cost apart: for
//! a change that must change nothing, and for --from. zig build ladder -- --plan LEDGER [--top=12] Which causes to fix
//! together, best first, for the most crates that then compile whole. See plan.zig. zig build ladder -- --blockers
//! LEDGER --rung=R [--top=3] What stops the library on one rung, by cause, each with its first places. See
//! blockers.zig. zig build ladder -- --slow LEDGER [--top=20] The crates and the functions that took the most
//! instructions. See slow.zig. zig build ladder -- RUSTC/tests/ui --rung=reject [--ledger=FILE] Programs that rustc
//! refuses: refused with the same code and line, or accepted. See reject.zig. zig build host-scripts &&
//! zig-out/bin/blaze-ladder-dev --scripts ~/.blaze/corpus [--all] [--no-macros | --only-macros] Run that first, for
//! build-script outputs. See scripts.zig. zig build ladder -- --rung=tests [--only=heck,strsim | --ranks=A-B]
//! [--since=LEDGER] [--ledger=FILE] Builds the crates' own tests with our compiler and with rustc, runs both and
//! compares test by test. See own_tests.zig.
//! zig build ladder -- --probes [WORD]   |   --probes-stored [DIR]
//! Our answers to the sources of rust/host/probes.rs, or to everything that build scripts asked, beside rustc's. Exit 1
//! when one is wrong; a gap is a refusal by name. See probes.zig.
//! --failures adds path, one-based line and zero-based byte offset per failure.
//! From --rung=items on it lists every failing item: state, rung, reason, path, place, types.
//! --all-files walks the entire tree instead of package src directories.
//! Clusters are ranked by the crates that only they block.
const std = @import("std");
const lexer = @import("../rust/syntax/lexer.zig");
const parser = @import("../rust/syntax/parse.zig");
const source = @import("../rust/syntax/source.zig");
const Symbols = @import("../rust/symbols.zig").Symbols;
const Edition = @import("../rust/ids.zig").Edition;
const manifest = @import("../rust/package/manifest.zig");
const pool = @import("../fast/work_pool.zig");
const packages = @import("../rust/package/mod.zig");
const paths = @import("../rust/paths.zig");
const now = @import("../accel/platform.zig").now;
const Allocator = std.mem.Allocator;
const Io = std.Io;
const scripts = @import("scripts.zig");
const steady = @import("steady.zig");
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;

pub const Rung = enum { lex, syntax, graph, names, items, bodies, flow, code, run, reject, tests };

/// See `--second`. The processes that score a part need it too.
pub var second_file: ?[]const u8 = null;
const File = struct { crate: u32, edition: Edition, path: []const u8 };

const Result = struct {
    bytes: u32 = 0,
    lines: u32 = 0,
    lex_ns: u64 = 0,
    parse_ns: u64 = 0,
    /// Null when every rung up to the requested one passed.
    fault: ?Fault = null,
};

const Fault = struct {
    kind: []const u8,
    line: u32 = 0,
    offset: u32 = 0,
    excerpt: []const u8 = "",
};

const Lane = struct { symbols: Symbols = undefined, scratch: heap.ArenaAllocator, keep: heap.ArenaAllocator };

const Batch = struct {
    rung: Rung,
    files: []const File,
    results: []Result,
    lanes: []Lane,

    fn work(self: *const Batch, i: usize, worker: *pool.WorkerCtx) void {
        const lane = &self.lanes[worker.worker_id];
        _ = lane.scratch.reset(.{ .retain_with_limit = 8 * 1024 * 1024 });
        self.results[i] = measure(self.rung, self.files[i], lane) catch |err|
            .{ .fault = .{ .kind = @errorName(err) } };
    }
};

fn measure(rung: Rung, input: File, lane: *Lane) !Result {
    const a = lane.scratch.allocator();
    var file = try pool.readFileMmap(input.path);
    defer file.deinit();
    const src = file.data;
    if (src.len >= std.math.maxInt(u32)) return error.SourceTooLarge;
    var out: Result = .{ .bytes = @intCast(src.len), .lines = @intCast(1 + mem.countScalar(u8, src, '\n')) };
    const start = now();
    const keep = lane.keep.allocator();
    if (rung == .lex) {
        var lexed = try lexer.lex(a, src);
        out.lex_ns = now() - start;
        if (lexed.invalid_count != 0) {
            const at = mem.indexOfScalar(lexer.TokenTag, lexed.tokens.items(.tag), .invalid) orelse
                return error.MissingInvalidToken;
            out.fault = try faultAt(keep, "invalid token", src, lexed.tokens.items(.start)[at]);
        }
        return out;
    }
    const tokens = try source.lexInto(a, a, &lane.symbols, .{
        .path = input.path,
        .bytes = src,
        .edition = input.edition,
    });
    const lexed_at = now();
    out.lex_ns = lexed_at - start;
    if (mem.indexOfScalar(@import("../rust/syntax/tokens.zig").Tag, tokens.tags, .invalid)) |invalid| {
        out.fault = try faultAt(keep, "invalid token", src, tokens.starts.?.at(invalid));
        return out;
    }
    const ast = try parser.parseFull(a, &tokens);
    out.parse_ns = now() - lexed_at;
    if (ast.tree.faults().len == 0) return out;
    const err = ast.tree.faults()[0];
    const at = @backingInt(err.token);
    const before: @import("../rust/syntax/tokens.zig").Tag = if (at == 0) .eof else tokens.tags[at - 1];
    const kind = try fmt.allocPrint(keep, "{s} after {s}: {s}", .{
        @tagName(tokens.tags[at]),
        @tagName(before),
        err.message,
    });
    out.fault = try faultAt(keep, kind, src, tokens.starts.?.at(at));
    return out;
}

fn faultAt(a: Allocator, kind: []const u8, src: []const u8, offset: u32) !Fault {
    const at = @min(offset, src.len);
    const begin = if (mem.lastIndexOfScalar(u8, src[0..at], '\n')) |n| n + 1 else 0;
    const end = mem.indexOfScalarPos(u8, src, at, '\n') orelse src.len;
    const text = mem.trim(u8, src[begin..end], " \t\r");
    return .{
        .kind = kind,
        .offset = offset,
        .line = @intCast(1 + mem.countScalar(u8, src[0..at], '\n')),
        .excerpt = try a.dupe(u8, text[0..@min(text.len, 110)]),
    };
}

const Cluster = struct {
    kind: []const u8,
    files: u32 = 0,
    crates: u32 = 0,
    sole: u32 = 0,
    last: u32 = std.math.maxInt(u32),
    path: []const u8,
    fault: Fault,
};

/// The system that crates are scored for when nothing else is said.
pub const here = @import("../rust/package/mod.zig").machine;

pub const Options = struct {
    rung: Rung = .syntax,
    top: usize = 25,
    failures: bool = false,
    all_files: bool = false,
    jobs: u32 = 0,
    oracle: bool = false,
    unlocked: bool = false,
    twice: bool = false,
    stored: ?[]const u8 = null,
    bodies: ?[]const u8 = null,
    seed_only: bool = false,
    together: ?[]const u8 = null,
    from: ?[]const u8 = null,
    forms: ?[]const u8 = null,
    corpus: ?[]const u8 = null,
    names_root: ?[]const u8 = null,
    target: []const u8 = here,
    only: ?[]const u8 = null,
};

pub fn command(a: Allocator, io: Io, args: []const []const u8, w: *Io.Writer) !u8 {
    if (args.len != 0 and mem.eql(u8, args[0], "--edit-output")) {
        return @import("commands.zig").editOutput(a, io, args[1..], w);
    }
    if (args.len != 0 and mem.eql(u8, args[0], "--reduce")) return @import("reduce.zig").command(a, io, args[1..], w);
    if (args.len != 0 and mem.eql(u8, args[0], "--probes")) {
        return @import("probes.zig").sources(a, io, if (args.len > 1) args[1] else "", w);
    }
    if (args.len != 0 and mem.eql(u8, args[0], "--probes-stored")) {
        return @import("probes.zig").stored(
            a,
            io,
            if (args.len > 1)
                args[1]
            else
                try fs.path.join(a, &.{ try @import("../project/files.zig").corpus(a), "host", "probes" }),
            w,
        );
    }
    if (args.len != 0 and mem.eql(u8, args[0], "--scripts-lane")) return scripts.lane(a, io, w);
    if (@import("code.zig").isWorker(args)) std.process.exit(try @import("code.zig").worker(a, args[1]));
    if (steady.isWorker(args)) return steady.worker(a, io, args, w);
    if (args.len > 1 and mem.eql(u8, args[0], "--steady")) return steady.main(a, io, args[1..], w);
    if (args.len != 0 and mem.eql(u8, args[0], "--edits")) return @import("edits.zig").command(a, io, args[1..], w);
    var opts: Options = .{};
    var flags: struct {
        unite: bool = false,
        fetch: bool = false,
        score: bool = false,
        all: bool = false,
        build_scripts: bool = false,
        ready: bool = false,
        without_outputs: bool = false,
        same: bool = false,
        sample: bool = false,
        plan: bool = false,
        slow: bool = false,
        blockers: bool = false,
        rows: bool = false,
        commands: bool = false,
    } = .{};
    var roots: ArrayList([]const u8) = .empty;
    var verify_store: ?[]const u8 = null;
    var explicit_rung = false;
    var systems: ?[]const u8 = null;
    var programs: scripts.Programs = .all;
    var compare = false;
    var compare_part = false;
    var top: ?usize = null;
    var since: ?[]const u8 = null;
    var limit: ?u32 = null;
    var ranks: ?@import("score.zig").Ranks = null;
    var crates: ?[]const u8 = null;
    var part: ?[]const u8 = null;
    var part_stage: @import("names.zig").Stage = .code;
    var output: ?[]const u8 = null;
    for (args) |arg| {
        if (!mem.startsWith(u8, arg, "-")) {
            try roots.append(a, arg);
            continue;
        }
        if (mem.indexOfScalar(u8, arg, '=')) |at| {
            const value = arg[at + 1 ..];
            const Option = enum {
                @"--verify-store",
                @"--rung",
                @"--ledger",
                @"--since",
                @"--forms",
                @"--from",
                @"--limit",
                @"--second",
                @"--part",
                @"--stage",
                @"--crates",
                @"--ranks",
                @"--systems",
                @"--names-root",
                @"--only",
                @"--target",
                @"--stored",
                @"--bodies",
                @"--together",
                @"--corpus",
                @"--top",
                @"--jobs",
            };
            switch (meta.stringToEnum(Option, arg[0..at]) orelse return error.UnknownFlag) {
                .@"--rung" => {
                    explicit_rung = true;
                    opts.rung = meta.stringToEnum(Rung, value) orelse return error.UnknownRung;
                },
                .@"--ledger" => output = value,
                .@"--verify-store" => verify_store = value,
                .@"--since" => since = value,
                .@"--forms" => opts.forms = value,
                .@"--from" => opts.from = value,
                .@"--limit" => limit = try fmt.parseInt(u32, value, 10),
                .@"--second" => {
                    second_file = value;
                    // Several processes add to it at once, which only `O_APPEND` keeps whole.
                    if (@import("builtin").os.tag == .windows) return error.SecondFileNeedsAppend;
                    const fd = std.c.open(
                        try a.dupeSentinel(u8, second_file.?, 0),
                        .{ .ACCMODE = .WRONLY, .CREAT = true, .APPEND = true },
                        @as(std.c.mode_t, 0o644),
                    );
                    if (fd < 0) return error.SecondFile;
                    @import("../rust/flow/check/loans.zig").second = fd;
                },
                .@"--part" => part = value,
                .@"--stage" => part_stage = meta.stringToEnum(@import("names.zig").Stage, value) orelse
                    return error.UnknownRung,
                .@"--crates" => crates = value,
                .@"--ranks" => ranks = try @import("score.zig").Ranks.parse(value),
                .@"--systems" => systems = value,
                .@"--names-root" => opts.names_root = value,
                .@"--only" => opts.only = value,
                .@"--target" => {
                    opts.target = value;
                    _ = try @import("../rust/package/cfg.zig").flags(opts.target, .target);
                },
                .@"--stored" => opts.stored = value,
                .@"--bodies" => opts.bodies = value,
                .@"--together" => opts.together = value,
                .@"--corpus" => opts.corpus = value,
                .@"--top" => top = try fmt.parseInt(usize, value, 10),
                .@"--jobs" => opts.jobs = try fmt.parseInt(u32, value, 10),
            }
        } else {
            const Flag = enum {
                @"--seed-only",
                @"--score",
                @"--compare-part",
                @"--same",
                @"--compare",
                @"--plan",
                @"--blockers",
                @"--slow",
                @"--sample",
                @"--rows",
                @"--commands",
                @"--all",
                @"--fetch",
                @"--scripts",
                @"--ready",
                @"--without-outputs",
                @"--no-macros",
                @"--only-macros",
                @"--twice",
                @"--unite",
                @"--oracle",
                @"--unlocked",
                @"--failures",
                @"--all-files",
            };
            switch (meta.stringToEnum(Flag, arg) orelse return error.UnknownFlag) {
                inline .@"--unite",
                .@"--fetch",
                .@"--score",
                .@"--all",
                .@"--ready",
                .@"--same",
                .@"--sample",
                .@"--plan",
                .@"--slow",
                .@"--blockers",
                .@"--rows",
                .@"--commands",
                => |flag| @field(flags, @tagName(flag)[2..]) = true,
                .@"--scripts" => flags.build_scripts = true,
                .@"--without-outputs" => flags.without_outputs = true,
                .@"--compare-part" => {
                    compare = true;
                    compare_part = true;
                },
                .@"--compare" => compare = true,
                .@"--no-macros" => programs = .scripts,
                .@"--only-macros" => programs = .macros,
                .@"--twice" => opts.twice = true,
                .@"--seed-only" => opts.seed_only = true,
                .@"--oracle" => opts.oracle = true,
                .@"--unlocked" => opts.unlocked = true,
                .@"--failures" => opts.failures = true,
                .@"--all-files" => opts.all_files = true,
            }
        }
    }
    opts.top = top orelse opts.top;
    if (opts.seed_only and (part == null or opts.bodies == null)) return error.SeedOnlyNeedsWorkerAndBodies;
    if (verify_store != null and
        (!flags.score or
            part != null or
            output != null or
            opts.bodies != null or
            opts.from != null or
            since != null or
            opts.forms != null))
    {
        return error.VerifyStoreNeedsIndependentScores;
    }
    if (opts.stored != null and (flags.score or opts.rung != .code)) return error.StoredNeedsRungCode;
    if (opts.bodies != null and
        (opts.stored != null or !(flags.score or part != null or @backingInt(opts.rung) >= @backingInt(Rung.bodies))))
    {
        return error.BodiesNeedRungBodies;
    }
    if (opts.twice and (flags.score or (opts.rung != .code and opts.rung != .run))) {
        return error.TwiceNeedsRungCodeOrRun;
    }
    if (opts.corpus != null and
        (part != null or
            flags.blockers or
            flags.slow or
            flags.commands or
            flags.score or
            compare or
            flags.plan or
            flags.rows or
            flags.ready or
            flags.build_scripts or
            flags.fetch))
    {
        return error.CorpusIsForPackages;
    }
    // Only score.zig passes this, to a process of its own.
    if (part) |dir| {
        return @import("names.zig").work(
            a,
            io,
            if (roots.items.len == 1) roots.items[0] else return error.ExpectedOneCorpus,
            dir,
            opts.jobs,
            part_stage,
            opts,
        );
    }
    if (flags.unite) {
        return @import("together.zig").run(
            a,
            io,
            if (roots.items.len == 1) roots.items[0] else return error.ExpectedOneCorpus,
            opts.together orelse return error.UniteNeedsTogether,
            opts.target,
            if (opts.jobs == 0) 4 else opts.jobs,
            w,
        );
    }
    if (flags.blockers) {
        if (flags.score or !explicit_rung or roots.items.len != 1) return error.ExpectedOneLedgerAndRung;
        return @import("blockers.zig").run(a, io, roots.items[0], opts.rung, top orelse 3, w);
    }
    if (flags.slow) {
        if (flags.score or compare or flags.plan or roots.items.len != 1) return error.ExpectedOneLedger;
        return @import("slow.zig").run(a, io, roots.items[0], top orelse 20, w);
    }
    if (flags.commands) {
        if (flags.score or roots.items.len != 3) return error.ExpectedBlazeLedgerAndOutput;
        return @import("commands.zig").run(
            a,
            io,
            roots.items[0],
            roots.items[1],
            roots.items[2],
            try @import("../project/files.zig").corpus(a),
            ranks orelse .{ .last = 30 },
            w,
        );
    }
    if (ranks != null and
        ((!flags.score and !flags.same and !flags.ready and !flags.build_scripts and opts.rung != .tests) or flags.all))
    {
        return error.RanksRequireScore;
    }
    // A ledger that is named after ranks says that it has all of them.
    if (crates != null and (!flags.score or (output == null and verify_store == null))) {
        return error.CratesRequireScoreAndLedger;
    }
    if (opts.from != null and (!flags.score or since != null or opts.rung != .code)) return error.FromRequiresCodeScore;
    // What is taken over is not made, and a part of the crates has a part of the forms.
    if (opts.forms != null and
        part == null and
        !flags.sample and
        (!flags.score or since != null or opts.from != null or opts.rung != .code))
    {
        return error.FormsRequireFullCodeScore;
    }
    if ((limit != null or (since != null and opts.rung != .tests)) and !flags.score) return error.PartialRequiresScore;
    if (flags.sample) {
        return @import("sample.zig").run(
            a,
            io,
            opts.forms orelse return error.SampleNeedsForms,
            if (roots.items.len == 1) roots.items[0] else return error.ExpectedOneLedger,
            w,
        );
    }
    if (flags.same) {
        if (ranks) |range| {
            if (flags.score or compare or roots.items.len < 3) return error.ExpectedLedgerAndShards;
            const corpus = opts.corpus orelse try @import("../project/files.zig").corpus(a);
            return @import("compare.zig").shards(a, io, corpus, range, roots.items[0], roots.items[1..], w);
        }
        if (flags.score or compare or roots.items.len != 2) return error.ExpectedTwoLedgers;
        return @import("compare.zig").identical(a, io, roots.items[0], roots.items[1], w);
    }
    if (compare) {
        if (flags.score or roots.items.len != 2) return error.ExpectedTwoLedgers;
        return @import("compare.zig").run(a, io, roots.items[0], roots.items[1], compare_part, w);
    }
    if (flags.plan) {
        if (flags.score or compare or roots.items.len != 1) return error.ExpectedOneLedger;
        return @import("plan.zig").run(a, io, roots.items[0], opts.top, w);
    }
    if (flags.rows) {
        if (flags.score or roots.items.len != 2) return error.ExpectedLedgerAndText;
        return @import("rows.zig").run(a, io, roots.items[0], roots.items[1], w);
    }
    if (flags.without_outputs and !flags.score) return error.WithoutOutputsRequiresScore;
    if (output != null and !flags.score and opts.rung != .reject and opts.rung != .tests) {
        return error.LedgerRequiresScore;
    }
    if (flags.score) {
        if (flags.fetch or opts.oracle or opts.names_root != null or opts.all_files) return error.ScoreUsesPinnedInputs;
        if (roots.items.len > 1) return error.ExpectedOneCorpus;
        const corpus = if (roots.items.len == 1) roots.items[0] else try @import("../project/files.zig").corpus(a);
        const stage: @import("names.zig").Stage = if (!explicit_rung) .code else switch (opts.rung) {
            .names => .names,
            .items => .items,
            .bodies => .bodies,
            .flow => .flow,
            .code => .code,
            .lex, .syntax, .graph, .run, .reject, .tests => return error.RungHasNoScore,
        };
        const config: @import("score.zig").Options = .{
            .corpus = corpus,
            .ranks = ranks orelse .{ .last = if (flags.all or crates != null) 5000 else 300 },
            .crates = crates,
            .jobs = if (opts.jobs == 0) 4 else opts.jobs,
            .stage = stage,
            .target = opts.target,
            .output = output,
            .since = since,
            .from = opts.from,
            .forms = opts.forms,
            .limit = limit orelse 300,
            .without_outputs = flags.without_outputs,
            .bodies = opts.bodies,
            .together = opts.together,
        };
        if (verify_store) |dir| return @import("score.zig").verifyStore(a, io, config, dir, w);
        return @import("score.zig").run(a, io, config, w);
    }
    if (systems != null and !flags.build_scripts and !flags.ready) return error.SystemsRequireScripts;
    if (flags.ready) {
        if (roots.items.len != 1) return error.ExpectedOneCorpus;
        return scripts.finished(
            a,
            io,
            roots.items[0],
            ranks orelse .{ .last = if (flags.all) 5000 else 300 },
            opts.target,
            opts.together,
            systems,
            if (opts.jobs == 0) 4 else opts.jobs,
            w,
        );
    }
    if (flags.build_scripts) {
        if (roots.items.len != 1) return error.ExpectedOneCorpus;
        return scripts.run(
            a,
            io,
            roots.items[0],
            ranks orelse .{ .last = if (flags.all) 5000 else 300 },
            programs,
            opts.top,
            opts.target,
            opts.together,
            systems,
            if (opts.jobs == 0) scripts.usual_lanes else opts.jobs,
            w,
        );
    }
    if (programs != .all) return error.NoMacrosRequiresScripts;
    if (flags.all) return error.AllRequiresScore;
    if (flags.fetch) {
        if (roots.items.len > 1) return error.ExpectedOneCorpus;
        const graph = @import("graph.zig");
        if (roots.items.len == 0) try roots.append(a, try @import("../project/files.zig").corpus(a));
        try graph.complete(a, io, roots.items[0], w);
        opts.rung = .graph;
    }
    if (opts.rung == .tests) {
        if (roots.items.len > 1) return error.ExpectedOneCorpus;
        const corpus = if (roots.items.len == 1) roots.items[0] else try @import("../project/files.zig").corpus(a);
        return @import("own_tests.zig").run(
            a,
            io,
            .{
                .corpus = corpus,
                .ranks = ranks orelse .{ .last = 300 },
                .only = opts.only,
                .jobs = opts.jobs,
                .output = output,
                .since = since,
            },
            w,
        );
    }
    if (roots.items.len == 0) return error.MissingCorpus;
    if (opts.corpus != null) switch (opts.rung) {
        .names, .items, .bodies, .flow, .code => {},
        .lex, .syntax, .graph, .run, .reject, .tests => return error.CorpusNeedsNamesToCode,
    };
    if (opts.rung == .reject) return @import("reject.zig").run(a, io, roots.items, opts, output, w);
    return run(a, io, roots.items, opts, w);
}

pub fn run(a: Allocator, io: Io, roots: []const []const u8, opts: Options, w: *Io.Writer) !u8 {
    @import("texts.zig").forget();
    if (opts.rung == .code or opts.rung == .run) return @import("code.zig").run(a, io, roots, opts, w);
    if (opts.rung == .bodies) return @import("bodies.zig").run(a, io, roots, opts, w);
    if (opts.rung == .flow) return @import("flow.zig").run(a, io, roots, opts, w);
    if (opts.rung == .names) return @import("names.zig").runStage(a, io, roots, opts, .names, w);
    if (opts.rung == .items) {
        if (opts.oracle) return error.UnknownFlag;
        if (opts.all_files) return error.ItemsRequireCrateRoots;
        const rust = @import("../rust/mod.zig");
        return @import("items.zig").run(rust.names, a, io, roots, opts, w);
    }
    if (opts.names_root != null) return error.UnknownFlag;
    if (opts.rung == .graph) {
        if (roots.len != 1) return error.ExpectedOneCorpus;
        return @import("graph.zig").run(a, io, roots[0], opts.top, opts.oracle, opts.unlocked, w);
    }
    if ((opts.oracle and opts.rung != .syntax) or opts.unlocked) return error.RequiresGraph;
    var crates: ArrayList([]const u8) = .empty;
    var files: ArrayList(File) = .empty;
    for (roots) |root| {
        if (opts.all_files) try collectAll(a, io, root, &crates, &files) else try collect(a, io, root, &crates, &files);
    }
    if (files.items.len == 0) return error.EmptyCorpus;

    const lease = try pool.acquirePool(io, opts.jobs);
    defer lease.release();
    const lanes = try a.alloc(Lane, lease.pool.threadCount());
    for (lanes) |*lane| lane.* = .{ .scratch = .init(heap.smp_allocator), .keep = .init(heap.smp_allocator) };
    defer for (lanes) |*lane| {
        lane.scratch.deinit();
        lane.keep.deinit();
    };
    var initialized: usize = 0;
    defer for (lanes[0..initialized]) |*lane| lane.symbols.deinit();
    if (opts.rung == .syntax) {
        for (lanes) |*lane| {
            try lane.symbols.init(heap.smp_allocator);
            initialized += 1;
        }
    }
    const results = try a.alloc(Result, files.items.len);
    const batch: Batch = .{ .rung = opts.rung, .files = files.items, .results = results, .lanes = lanes };
    const start = now();
    lease.pool.parallelForSteal(files.items.len, &batch, Batch.work);
    const wall = now() - start;
    if (opts.oracle) {
        var refused: ArrayList(@import("refusals.zig").Refused) = .empty;
        for (files.items, results) |file, r| {
            if (r.fault != null) {
                try refused.append(a, .{
                    .path = file.path,
                    .root = crates.items[file.crate],
                    .edition = file.edition.name(),
                });
            }
        }
        return @import("refusals.zig").run(a, io, refused.items, w);
    }

    var sum: Result = .{};
    var bytes: u64 = 0;
    var lines: u64 = 0;
    var passed: usize = 0;
    var timed_lines: u64 = 0;
    // The one kind of fault each crate has, or `mixed`.
    const mixed = "\x00";
    const blockers = try a.alloc(?[]const u8, crates.items.len);
    @memset(blockers, null);
    var clusters: std.StringArrayHashMapUnmanaged(Cluster) = .empty;
    for (files.items, results) |file, r| {
        lines += r.lines;
        const fault = r.fault orelse {
            // A failed parse can stop early. Time only complete files.
            bytes += r.bytes;
            sum.lex_ns += r.lex_ns;
            sum.parse_ns += r.parse_ns;
            timed_lines += r.lines;
            passed += 1;
            continue;
        };
        if (opts.failures) {
            try w.print("{s}:{d}:{d}: {s}: {s}\n", .{ file.path, fault.line, fault.offset, fault.kind, fault.excerpt });
        }
        const entry = try clusters.getOrPut(a, fault.kind);
        if (!entry.found_existing) entry.value_ptr.* = .{ .kind = fault.kind, .path = file.path, .fault = fault };
        entry.value_ptr.files += 1;
        if (entry.value_ptr.last != file.crate) {
            entry.value_ptr.last = file.crate;
            entry.value_ptr.crates += 1;
        }
        const seen = &blockers[file.crate];
        if (seen.*) |kind| {
            if (!mem.eql(u8, kind, fault.kind)) seen.* = mixed;
        } else seen.* = fault.kind;
    }
    var clean: usize = 0;
    for (blockers) |b| {
        if (b) |kind| {
            if (clusters.getPtr(kind)) |c| c.sole += 1;
        } else {
            clean += 1;
        }
    }
    mem.sortUnstable(Cluster, clusters.values(), {}, struct {
        fn before(_: void, x: Cluster, y: Cluster) bool {
            if (x.sole != y.sole) return x.sole > y.sole;
            return if (x.crates != y.crates) x.crates > y.crates else x.files > y.files;
        }
    }.before);

    try w.print("{t}: {d}/{d} crates, {d}/{d} files, {d} lines\n", .{
        opts.rung,
        clean,
        crates.items.len,
        passed,
        files.items.len,
        lines,
    });
    try w.print("wall {d:.0} ms on {d} threads; per core on passed files: lex {d:.0} MB/s", .{
        @as(f64, @floatFromInt(wall)) / 1e6,
        lanes.len,
        rate(bytes, sum.lex_ns),
    });
    if (opts.rung != .lex) {
        try w.print(", parse {d:.1} MB/s, combined {d:.1} MB/s", .{
            rate(bytes, sum.parse_ns),
            rate(bytes, sum.parse_ns + sum.lex_ns),
        });
    }
    try w.print(", {d:.2} M lines/s in all\n", .{rate(timed_lines, sum.lex_ns + sum.parse_ns)});
    for (clusters.values()[0..@min(opts.top, clusters.count())]) |c| {
        try w.print("{d} sole, {d} crates, {d} files: {s}\n    {s}:{d}: {s}\n", .{
            c.sole,          c.crates, c.files, c.kind, c.path, c.fault.line,
            c.fault.excerpt,
        });
    }
    return @intFromBool(clean != crates.items.len);
}

/// Units per microsecond: MB/s for bytes, millions per second for lines.
pub fn rate(units: u64, ns: u64) f64 {
    return @as(f64, @floatFromInt(units)) * 1000 / @as(f64, @floatFromInt(@max(ns, 1)));
}

/// A root is one package or a directory of packages. Only `src` counts: it is
/// what a dependent compiles.
fn collect(a: Allocator, io: Io, root: []const u8, crates: *ArrayList([]const u8), files: *ArrayList(File)) !void {
    if (try written(a, io, root)) |found| {
        for (found) |x| try package(a, io, x.dir, x, crates, files);
        return;
    }
    var dir = try Io.Dir.cwd().openDir(io, root, .{ .iterate = true });
    defer dir.close(io);
    if (dir.access(io, "Cargo.toml", .{})) |_| {
        if (dir.access(io, "src", .{})) |_| return package(a, io, root, null, crates, files) else |_| {}
    } else |_| {}
    var names: ArrayList([]const u8) = .empty;
    var it = dir.iterate();
    while (try it.next(io)) |entry| if (entry.kind == .directory) try names.append(a, try a.dupe(u8, entry.name));
    mem.sortUnstable([]const u8, names.items, {}, struct {
        fn before(_: void, x: []const u8, y: []const u8) bool {
            return mem.lessThan(u8, x, y);
        }
    }.before);
    for (names.items) |name| {
        const path = try fs.path.join(a, &.{ root, name });
        const src = try fs.path.join(a, &.{ path, "src" });
        Io.Dir.cwd().access(io, src, .{}) catch continue;
        try package(a, io, path, null, crates, files);
    }
}

fn written(a: Allocator, io: Io, root: []const u8) !?[]const packages.Written {
    var cache: packages.Cache = .{ .a = a, .io = io, .src_dir = "", .index_dir = "", .until = null };
    return packages.packagesIn(a, &cache, root);
}

fn package(
    a: Allocator,
    io: Io,
    path: []const u8,
    of: ?packages.Written,
    crates: *ArrayList([]const u8),
    files: *ArrayList(File),
) !void {
    const id: u32 = @intCast(crates.items.len);
    const edition = if (of == null) try readEdition(io, path) orelse .rust2015 else null;
    const src = try fs.path.join(a, &.{ path, "src" });
    // A small package can have its one file beside package.bl.
    const found = paths.collectSources(a, io, src) catch |err|
        if (err == error.FileNotFound and of != null) try beside(a, io, path) else return err;
    try crates.append(a, path);
    for (found) |file| {
        try files.append(a, .{ .crate = id, .edition = edition orelse of.?.edition(file), .path = file });
    }
}

fn isManifest(name: []const u8) bool {
    return mem.eql(u8, name, "project.bl") or mem.eql(u8, name, "package.bl");
}

fn beside(a: Allocator, io: Io, path: []const u8) ![]const []const u8 {
    var out: ArrayList([]const u8) = .empty;
    var dir = try Io.Dir.cwd().openDir(io, path, .{ .iterate = true });
    defer dir.close(io);
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (entry.kind == .file and !isManifest(entry.name) and paths.isSource(entry.name)) {
            try out.append(a, try fs.path.join(a, &.{ path, entry.name }));
        }
    }
    return out.items;
}

test "rust.syntax ladder scores each crate and names the construct that blocks it" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2][]const u8{ .{ "good", "pub fn f() -> u8 { 1 }" }, .{ "bad", "fn f() {\n  let = 1; }" } }) |crate| {
        var dir = try tmp.dir.createDirPathOpen(t.io, crate[0], .{});
        defer dir.close(t.io);
        try dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[package]\n" });
        try dir.createDirPath(t.io, "src");
        try dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = crate[1] });
    }
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out = Io.Writer.Allocating.init(a);
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try t.expectEqual(1, try run(a, t.io, &.{root}, .{}, &out.writer));
    const text = out.written();
    try t.expect(mem.startsWith(u8, text, "syntax: 1/2 crates, 1/2 files"));
    try t.expect(mem.indexOf(u8, text, "1 sole, 1 crates, 1 files: eq after kw_let") != null);
    try t.expect(mem.indexOf(u8, text, "lib.rs:2: let = 1; }") != null);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "good/Cargo.toml", .data = "[package]\nedition = '2024'\n" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "good/extra.rs", .data = "async fn f() {}" });
    var detailed = Io.Writer.Allocating.init(a);
    try t.expectEqual(
        1,
        try command(a, t.io, &.{ root, "--rung=syntax", "--all-files", "--failures", "--jobs=1" }, &detailed.writer),
    );
    try t.expect(mem.indexOf(u8, detailed.written(), "syntax: 1/2 crates, 2/3 files") != null);
    try t.expect(mem.indexOf(u8, detailed.written(), "lib.rs:2:15:") != null);
}

test "rust.syntax ladder reads the packages of a project, each file in its own language" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    for ([_][2][]const u8{
        .{ "project.bl", "name: \"p\",\nolder: (\"2015\": [\"old\"]),\n" },
        .{ "libs/old/src/lib.rs", "pub fn async() {}" },
        .{ "libs/new/src/lib.rs", "pub fn async() {}" },
        .{ "libs/one/package.bl", "features: (wide: [])" },
        .{ "libs/one/lib.bl", "pub fn f() {}" },
        .{ "loose/a.rs", "fn f() { let = 1; }" },
    }) |file| {
        if (fs.path.dirname(file[0])) |dir| try tmp.dir.createDirPath(t.io, dir);
        try tmp.dir.writeFile(t.io, .{ .sub_path = file[0], .data = file[1] });
    }
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var out = Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try run(a, t.io, &.{root}, .{}, &out.writer));
    try t.expect(mem.startsWith(u8, out.written(), "syntax: 2/3 crates, 2/3 files"));
    var all = Io.Writer.Allocating.init(a);
    try t.expectEqual(1, try run(a, t.io, &.{root}, .{ .all_files = true }, &all.writer));
    try t.expect(mem.startsWith(u8, all.written(), "syntax: 2/4 crates, 2/4 files"));
}

fn readEdition(io: Io, path: []const u8) !?Edition {
    var scratch = heap.ArenaAllocator.init(heap.smp_allocator);
    defer scratch.deinit();
    const a = scratch.allocator();
    const name = try fs.path.join(a, &.{ path, "Cargo.toml" });
    const bytes = Io.Dir.cwd().readFileAlloc(io, name, a, .limited(32 * 1024 * 1024)) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    const m = try manifest.parse(a, bytes);
    if (m.package.inherits.contains(.edition)) return error.UnresolvedWorkspaceEdition;
    const ed = m.package.edition;
    if (ed.len == 0) return .rust2015;
    const edition = Edition.fromString(ed);
    if (edition.isBlaze() or !mem.eql(u8, edition.name(), ed)) return error.InvalidEdition;
    return edition;
}

/// --all-files includes nested packages, tests, examples and files outside src.
/// Group by nearest manifest before counting distinct crates in each cluster.
fn collectAll(a: Allocator, io: Io, root: []const u8, crates: *ArrayList([]const u8), files: *ArrayList(File)) !void {
    const start = files.items.len;
    // Without an edition the ending of the file says it.
    const Owner = struct { id: u32, edition: ?Edition };
    var owners: std.StringHashMapUnmanaged(Owner) = .empty;
    const base = try Io.Dir.cwd().realPathFileAlloc(io, root, a);
    if (try written(a, io, base)) |found| {
        for (found) |x| {
            try owners.put(a, x.dir, .{ .id = @intCast(crates.items.len), .edition = x.older });
            try crates.append(a, x.dir);
        }
    }
    for (try paths.collectSources(a, io, base)) |path| {
        if (isManifest(fs.path.basename(path))) continue;
        var dir = fs.path.dirname(path) orelse base;
        const owner = while (true) {
            if (owners.get(dir)) |o| break o;
            const ed = try readEdition(io, dir);
            if (ed != null or dir.len <= base.len) {
                const o: Owner = .{
                    .id = @intCast(crates.items.len),
                    .edition = ed orelse if (paths.isBlazeFile(path)) null else .rust2015,
                };
                try crates.append(a, dir);
                try owners.put(a, dir, o);
                break o;
            }
            dir = fs.path.dirname(dir) orelse base;
        };
        try files.append(a, .{
            .crate = owner.id,
            .path = path,
            .edition = owner.edition orelse if (paths.isBlazeFile(path)) .blaze2027 else .rust2024,
        });
    }
    mem.sort(File, files.items[start..], {}, struct {
        fn before(_: void, x: File, y: File) bool {
            return x.crate < y.crate;
        }
    }.before);
}

test {
    _ = @import("reduce.zig");
    _ = @import("graph.zig");
    _ = @import("score.zig");
    _ = @import("compare.zig");
    _ = @import("commands.zig");
    _ = @import("rows.zig");
    _ = @import("together.zig");
    _ = @import("plan.zig");
    _ = @import("parts.zig");
    _ = @import("slow.zig");
    _ = @import("blockers.zig");
    _ = @import("reject.zig");
    _ = @import("items.zig");
}

test "rust.items ladder requires resolved names and reads library roots" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out = Io.Writer.Allocating.init(a);
    if (!@hasDecl(@import("../rust/mod.zig"), "names")) {
        try t.expectError(error.NamesUnavailable, command(a, t.io, &.{ "--rung=items", "." }, &out.writer));
        return;
    }
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='example'\nedition='2024'\n[lib]\npath='root.rs'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data = "pub fn identity(x:u32)->u32{x}" });
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try t.expectEqual(0, try command(a, t.io, &.{ "--rung=items", "--jobs=1", root }, &out.writer));
    try t.expect(mem.startsWith(u8, out.written(), "items: 1/1 crates complete, 2/2 known definitions answered"));
}

test "rust.body ladder counts functions and clusters repeated errors once per crate" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='sample'\nversion='1.0.0'\nedition='2024'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data =
        \\fn ok() -> u8 { 1 }
        \\fn longer() -> bool { 2u8 }
        \\fn x() -> bool { 3u8 }
    });
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out = Io.Writer.Allocating.init(a);
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expectEqual(1, try run(a, t.io, &.{root}, .{ .rung = .bodies, .jobs = 2 }, &out.writer));
    for ([_][]const u8{
        "1/3 known functions checked",
        "1 sole, 1 crates, 2 failures: mismatched_types",
        "fn x() -> bool { 3u8 }",
    }) |needle| {
        try t.expect(mem.indexOf(u8, out.written(), needle) != null);
    }
}
