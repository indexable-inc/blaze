//! Fast optimization iteration & diagnosis harness over pkgbench workloads.
//! Caches Blood binaries and baselines, builds Blaze fixtures in parallel,
//! tracks geometric-mean deltas across runs, and summarizes --explain IR + otool.
const std = @import("std");
const builtin = @import("builtin");
const r = @import("run.zig");
const pb = @import("pkgbench.zig");
const Dev = r.Dev;
const S = []const u8;
const Package = pb.Package;

pub const usage =
    \\dev optbench PKG BLOOD [BLAZE] [--runs=N] [--rebuild] [--save] [--filter=a,b] [--diagnose]
    \\  Fast edit-measure-diagnose loop on Apple Silicon.
    \\  Omitting BLAZE builds a fast compiler via `dev fast blaze`.
    \\  Caches Blood binaries + 6-run baselines in compiler/.zig-cache/optbench-blood/.
    \\  Compiles all selected Blaze fixtures in parallel and sorts worst-first.
    \\  --runs=N      timed Blaze runs per workload after 1 warmup (default 3, max 6)
    \\  --rebuild     ignore cached Blood baselines and rebuild them
    \\  --save        merge this run's ratios into optbench-last.tsv even when filtered
    \\  --filter=a,b  comma-separated package subset
    \\  --diagnose    dump bench::main SSA, remaining call targets, and AArch64 loop disassembly
    \\
;

const Baseline = struct {
    blood_size: u64,
    blood_mtime: i96,
    cycles_x2: u65,
    insns_x2: u65,
    exe: S,
};

const Row = struct {
    pkg: Package,
    cyc_ratio: f64,
    insn_ratio: f64,
    blaze_ipc: f64,
    blood_ipc: f64,
    blaze_cyc: u64,
    blood_cyc: u64,
    prev_ratio: ?f64 = null,
    work: S,
    blaze_exe: S,
    blood_exe: S,
    explain: ?S = null,
    failed: bool = false,
};

pub fn run(d: *Dev, argv: []const S) !r.Exit {
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.RequiresAppleSilicon;
    var pos: [3]S = undefined;
    var npos: usize = 0;
    var runs: usize = 3;
    var rebuild = false;
    var save = false;
    var diagnose = false;
    var filter: ?S = null;
    for (argv) |arg| {
        if (r.eql(arg, "--rebuild")) {
            rebuild = true;
        } else if (r.eql(arg, "--save")) {
            save = true;
        } else if (r.eql(arg, "--diagnose")) {
            diagnose = true;
        } else if (std.mem.cutPrefix(u8, arg, "--runs=")) |v| {
            runs = std.fmt.parseUnsigned(usize, v, 10) catch return error.Usage;
            if (runs == 0 or runs > 6) return error.Usage;
        } else if (std.mem.cutPrefix(u8, arg, "--filter=")) |v| {
            filter = v;
        } else if (r.starts(arg, "-")) {
            return error.Usage;
        } else {
            if (npos >= 3) return error.Usage;
            pos[npos] = arg;
            npos += 1;
        }
    }
    if (npos < 2) return error.Usage;
    const pkg = try d.real(pos[0]);
    const blood = try d.real(pos[1]);
    const blaze = if (npos == 3) try d.real(pos[2]) else try buildFastBlaze(d);
    const crates = if (d.env.get("BLAZE_PACKAGES")) |p| try d.real(p) else try d.path(&.{ d.root, "packages" });

    var selected: std.ArrayList(Package) = .empty;
    for (std.enums.values(Package)) |c| {
        if (filter) |f| if (!inFilter(f, @tagName(c))) continue;
        try selected.append(d.a, c);
    }
    if (selected.items.len == 0) return error.NoFixture;

    const cache_dir = try d.makeDir(try d.path(&.{ d.compiler, ".zig-cache", "optbench-blood" }));
    const prev = try loadPrev(d, try d.path(&.{ d.compiler, ".zig-cache", "optbench-last.tsv" }));

    const blood_stat = try std.Io.Dir.cwd().statFile(d.io, blood, .{});
    const baselines = try d.a.alloc(Baseline, selected.items.len);
    for (selected.items, baselines) |c, *base| {
        base.* = try ensureBlood(d, c, pkg, blood, blood_stat.size, blood_stat.mtime.nanoseconds, cache_dir, rebuild);
    }

    const work_root = try d.scratch();
    defer d.discard(work_root);

    // Stage all Blaze sources and compile them in parallel batches of 6.
    const works = try d.a.alloc(S, selected.items.len);
    const exes = try d.a.alloc(S, selected.items.len);
    const explains = try d.a.alloc(?S, selected.items.len);
    const steps = try d.a.alloc(r.Step, selected.items.len);
    for (selected.items, 0..) |c, i| {
        works[i] = try d.makeDir(try d.path(&.{ work_root, @tagName(c) }));
        exes[i] = try d.path(&.{ works[i], "blaze-run" });
        const fixture = try pb.fixturePath(d, c);
        const staged = try pb.prepareBlaze(d, c, works[i], fixture, crates);
        const log = try d.path(&.{ works[i], "blaze.log" });
        if (diagnose) {
            const exp = try d.path(&.{ works[i], "explain.jsonl" });
            explains[i] = exp;
            steps[i] = .{ .cwd = works[i], .argv = try d.a.dupe(S, &.{ blaze, "build", staged, "--target", "aarch64-apple-darwin", "--opt", "speed", "--explain", exp, "--explain-only", "main", "-o", exes[i] }), .log = log, .tail = 1200 };
        } else {
            explains[i] = null;
            steps[i] = .{ .cwd = works[i], .argv = try d.a.dupe(S, &.{ blaze, "build", staged, "--target", "aarch64-apple-darwin", "--opt", "speed", "-o", exes[i] }), .log = log, .tail = 1200 };
        }
    }
    const built = try d.a.alloc(bool, selected.items.len);
    // Warm the stdlib cache with item 0 before compiling the rest in parallel.
    built[0] = (try d.each(steps[0..1]))[0];
    var offset: usize = 1;
    while (offset < steps.len) {
        const end = @min(offset + 3, steps.len);
        const ok = try d.each(steps[offset..end]);
        @memcpy(built[offset..end], ok);
        offset = end;
    }

    var rows: std.ArrayList(Row) = .empty;
    var failed: usize = 0;
    for (selected.items, 0..) |c, i| {
        if (!built[i]) {
            try d.note("{s}: blaze build failed\n", .{@tagName(c)});
            failed += 1;
            continue;
        }
        const m = measureBlaze(d, c, works[i], exes[i], runs) catch |err| {
            try d.note("{s}: run failed ({t})\n", .{ @tagName(c), err });
            failed += 1;
            continue;
        };
        const b = baselines[i];
        const cyc_ratio = ratio(m.cycles_x2, b.cycles_x2);
        const insn_ratio = ratio(m.insns_x2, b.insns_x2);
        try rows.append(d.a, .{
            .pkg = c,
            .cyc_ratio = cyc_ratio,
            .insn_ratio = insn_ratio,
            .blaze_ipc = ratio(m.insns_x2, m.cycles_x2),
            .blood_ipc = ratio(b.insns_x2, b.cycles_x2),
            .blaze_cyc = @intCast(m.cycles_x2 / 2),
            .blood_cyc = @intCast(b.cycles_x2 / 2),
            .prev_ratio = prev.get(@tagName(c)),
            .work = works[i],
            .blaze_exe = exes[i],
            .blood_exe = b.exe,
            .explain = explains[i],
        });
    }

    std.mem.sort(Row, rows.items, {}, worseFirst);

    try d.say("package\tcyc_x\tdelta\tinsn_x\tblaze_ipc\tblood_ipc\tblaze_Mcyc\tfloor+\tblood_Mcyc\n", .{});
    var log_cyc: f64 = 0;
    var log_insn: f64 = 0;
    var wins: usize = 0;
    for (rows.items) |row| {
        log_cyc += @log(row.cyc_ratio);
        log_insn += @log(row.insn_ratio);
        wins += @intFromBool(row.cyc_ratio < 1.0);
        const delta_str = if (row.prev_ratio) |p| blk: {
            const diff = row.cyc_ratio - p;
            break :blk try d.fmt("{s}{d:.2}x", .{ if (diff >= 0) "+" else "", diff });
        } else "-";
        const blaze_m = @as(f64, @floatFromInt(row.blaze_cyc)) / 1e6;
        const floor_gap = @max(0.0, blaze_m - 40.0);
        try d.say("{s}\t{d:.2}x\t{s}\t{d:.2}x\t{d:.2}\t{d:.2}\t{d:.1}\t+{d:.1}\t{d:.1}\n", .{
            @tagName(row.pkg),
            row.cyc_ratio,
            delta_str,
            row.insn_ratio,
            row.blaze_ipc,
            row.blood_ipc,
            blaze_m,
            floor_gap,
            @as(f64, @floatFromInt(row.blood_cyc)) / 1e6,
        });
    }

    if (rows.items.len > 0) {
        const n: f64 = @floatFromInt(rows.items.len);
        const gm_cyc = @exp(log_cyc / n);
        const gm_insn = @exp(log_insn / n);
        try d.note("geomean: {d:.2}x cycles, {d:.2}x instructions | wins: {d}/{d} | failed: {d}\n", .{ gm_cyc, gm_insn, wins, rows.items.len, failed });
        if ((filter == null or save) and failed == 0) try savePrev(d, try d.path(&.{ d.compiler, ".zig-cache", "optbench-last.tsv" }), prev, rows.items);
    }

    if (diagnose) {
        for (rows.items) |row| try diagnoseRow(d, row);
    }
    return if (failed == 0) .ok else .fail;
}

fn worseFirst(_: void, a: Row, b: Row) bool {
    return a.cyc_ratio > b.cyc_ratio;
}

fn ratio(num: u65, den: u65) f64 {
    return @as(f64, @floatFromInt(num)) / @as(f64, @floatFromInt(den));
}

fn inFilter(filter: S, name: S) bool {
    var it = std.mem.splitScalar(u8, filter, ',');
    while (it.next()) |part| if (r.eql(std.mem.trim(u8, part, " \t"), name)) return true;
    return false;
}

fn buildFastBlaze(d: *Dev) !S {
    try d.note("building fast blaze compiler...\n", .{});
    return d.text(.{ .argv = try d.self(&.{ "fast", "blaze" }), .env = &.{.{ "MEMORY", "0" }} });
}

fn ensureBlood(d: *Dev, c: Package, pkg: S, blood: S, size: u64, mtime: i96, cache_dir: S, rebuild: bool) !Baseline {
    const dir = try d.makeDir(try d.path(&.{ cache_dir, @tagName(c) }));
    const exe = try d.path(&.{ dir, "blood-run" });
    const meta_path = try d.path(&.{ dir, "meta.txt" });
    if (!rebuild and try d.exists(exe) and try d.exists(meta_path)) {
        const text = try d.read(meta_path);
        var tok = std.mem.tokenizeAny(u8, text, " \t\r\n");
        const s = std.fmt.parseUnsigned(u64, tok.next() orelse "", 10) catch 0;
        const m = std.fmt.parseInt(i96, tok.next() orelse "", 10) catch -1;
        const cx2 = std.fmt.parseUnsigned(u65, tok.next() orelse "", 10) catch 0;
        const ix2 = std.fmt.parseUnsigned(u65, tok.next() orelse "", 10) catch 0;
        if (s == size and m == mtime and cx2 > 0 and ix2 > 0) {
            return .{ .blood_size = size, .blood_mtime = mtime, .cycles_x2 = cx2, .insns_x2 = ix2, .exe = exe };
        }
    }
    try d.note("caching Blood baseline for {s}...\n", .{@tagName(c)});
    const work = try d.scratch();
    defer d.discard(work);
    const fixture = try pb.fixturePath(d, c);
    const prog = try pb.buildBlood(d, c, work, fixture, pkg, blood);
    try d.copy(prog.exe, exe);
    const measured = try measureRuns(d, c, work, exe, 6);
    try d.write(meta_path, try d.fmt("{d} {d} {d} {d}\n", .{ size, mtime, measured.cycles_x2, measured.insns_x2 }));
    return .{ .blood_size = size, .blood_mtime = mtime, .cycles_x2 = measured.cycles_x2, .insns_x2 = measured.insns_x2, .exe = exe };
}

const Measured = struct { cycles_x2: u65, insns_x2: u65 };

fn measureBlaze(d: *Dev, c: Package, work: S, exe: S, runs: usize) !Measured {
    return measureRuns(d, c, work, exe, runs);
}

fn measureRuns(d: *Dev, c: Package, work: S, exe: S, runs: usize) !Measured {
    const log = try d.path(&.{ work, "time" });
    var cyc: [6]u64 = undefined;
    var ins: [6]u64 = undefined;
    for (0..runs + 1) |round| {
        const result = try d.text(.{ .cwd = work, .argv = &.{ "/usr/bin/time", "-l", "-o", log, "/usr/bin/sandbox-exec", "-p", pb.profile, exe } });
        if (!r.eql(result, c.answer())) {
            try d.note("{s}: expected {s}, got {s}\n", .{ @tagName(c), c.answer(), result });
            return error.WrongAnswer;
        }
        if (round == 0) continue;
        const text = try d.read(log);
        cyc[round - 1] = try pb.counter(text, "cycles elapsed");
        ins[round - 1] = try pb.counter(text, "instructions retired");
    }
    return .{ .cycles_x2 = medianX2(cyc[0..runs]), .insns_x2 = medianX2(ins[0..runs]) };
}

fn medianX2(slice: []u64) u65 {
    std.mem.sort(u64, slice, {}, std.sort.asc(u64));
    const n = slice.len;
    if (n % 2 == 1) return @as(u65, slice[n / 2]) * 2;
    return @as(u65, slice[n / 2 - 1]) + slice[n / 2];
}

fn loadPrev(d: *Dev, path: S) !std.StringHashMapUnmanaged(f64) {
    var map: std.StringHashMapUnmanaged(f64) = .empty;
    if (!try d.exists(path)) return map;
    const text = try d.read(path);
    var lines = r.lines(text);
    while (lines.next()) |line| {
        var tok = std.mem.tokenizeScalar(u8, line, '\t');
        const name = tok.next() orelse continue;
        const val = std.fmt.parseFloat(f64, tok.next() orelse continue) catch continue;
        try map.put(d.a, try d.a.dupe(u8, name), val);
    }
    return map;
}

fn savePrev(d: *Dev, path: S, prev: std.StringHashMapUnmanaged(f64), rows: []const Row) !void {
    var merged = prev;
    for (rows) |row| try merged.put(d.a, @tagName(row.pkg), row.cyc_ratio);
    var out: std.Io.Writer.Allocating = .init(d.a);
    for (std.enums.values(Package)) |c| {
        if (merged.get(@tagName(c))) |v| try out.writer.print("{s}\t{d:.4}\n", .{ @tagName(c), v });
    }
    try d.write(path, out.written());
}

const V = std.json.Value;
const ExplainRow = struct {
    function: S = "",
    after: []const Block = &.{},
    const Block = struct { id: u32 = 0, phis: []const V = &.{}, instructions: []const V = &.{} };
};

fn diagnoseRow(d: *Dev, row: Row) !void {
    try d.say("\n=== DIAGNOSE {s} (cycles {d:.2}x, insns {d:.2}x, blaze {d:.1}M vs blood {d:.1}M) ===\n", .{
        @tagName(row.pkg),
        row.cyc_ratio,
        row.insn_ratio,
        @as(f64, @floatFromInt(row.blaze_cyc)) / 1e6,
        @as(f64, @floatFromInt(row.blood_cyc)) / 1e6,
    });
    if (row.explain) |path| {
        if (try d.exists(path)) try summarizeExplain(d, path);
    }
    try summarizeAsm(d, "Blaze", row.blaze_exe, "4main17h", true);
    try summarizeAsm(d, "Blood", row.blood_exe, "_main:", false);
}

fn summarizeExplain(d: *Dev, path: S) !void {
    const f = try std.Io.Dir.cwd().openFile(d.io, path, .{});
    defer f.close(d.io);
    var buf: [32768]u8 = undefined;
    var reader = f.reader(d.io, &buf);
    const input = &reader.interface;
    var arena = std.heap.ArenaAllocator.init(d.a);
    defer arena.deinit();
    while (true) {
        defer _ = arena.reset(.retain_capacity);
        var line: std.Io.Writer.Allocating = .init(arena.allocator());
        _ = input.streamDelimiter(&line.writer, '\n') catch |err| switch (err) {
            error.EndOfStream => break,
            else => return err,
        };
        input.toss(1);
        const text = line.written();
        const parsed = std.json.parseFromSliceLeaky(ExplainRow, arena.allocator(), text, .{ .ignore_unknown_fields = true }) catch continue;
        if (std.mem.find(u8, parsed.function, "4main17h") == null or std.mem.find(u8, parsed.function, "lang_start") != null or std.mem.find(u8, parsed.function, "guard") != null) continue;
        var insts: usize = 0;
        var calls: usize = 0;
        var traps: usize = 0;
        var allocs: usize = 0;
        var loads: usize = 0;
        var stores: usize = 0;
        var divs: usize = 0;
        var vecs: usize = 0;
        var phis: usize = 0;
        for (parsed.after) |blk| {
            phis += blk.phis.len;
            insts += blk.instructions.len;
            for (blk.instructions) |inst| {
                if (inst != .array or inst.array.items.len < 2 or inst.array.items[1] != .string) continue;
                const op = inst.array.items[1].string;
                if (r.eql(op, "call") or r.eql(op, "call_indirect")) calls += 1 else if (r.eql(op, "trap")) traps += 1 else if (r.eql(op, "stack_alloc")) allocs += 1 else if (r.starts(op, "load")) loads += 1 else if (r.starts(op, "store")) stores += 1 else if (r.eql(op, "udiv") or r.eql(op, "sdiv") or r.eql(op, "urem")) divs += 1 else if (r.eql(op, "vector") or r.eql(op, "v128")) vecs += 1;
            }
        }
        try d.say("  SSA {s}: blks={d} insts={d} phis={d} calls={d} traps={d} allocs={d} ld={d} st={d} div={d} vec={d}\n", .{
            parsed.function, parsed.after.len, insts, phis, calls, traps, allocs, loads, stores, divs, vecs,
        });
        var shown: usize = 0;
        for (parsed.after, 0..) |blk, bi| {
            if (shown >= 400) {
                try d.say("    ... ({d} more blocks)\n", .{parsed.after.len - bi});
                break;
            }
            try d.say("    bb{d}: (phis={d} insts={d})\n", .{ bi, blk.phis.len, blk.instructions.len });
            for (blk.phis) |p| {
                if (shown >= 400) break;
                try d.say("      phi ", .{});
                try printJsonCompact(d, p);
                try d.say("\n", .{});
                shown += 1;
            }
            for (blk.instructions) |inst| {
                if (shown >= 400) break;
                try d.say("      ", .{});
                try printJsonCompact(d, inst);
                try d.say("\n", .{});
                shown += 1;
            }
        }
        break;
    }
}

fn printJsonCompact(d: *Dev, v: V) !void {
    switch (v) {
        .null => try d.say("null", .{}),
        .bool => |b| try d.say("{s}", .{if (b) "true" else "false"}),
        .integer => |n| try d.say("{d}", .{n}),
        .float => |fl| try d.say("{d}", .{fl}),
        .string, .number_string => |s| try d.say("{s}", .{s}),
        .array => |arr| {
            try d.say("[", .{});
            for (arr.items, 0..) |item, i| {
                if (i != 0) try d.say(" ", .{});
                try printJsonCompact(d, item);
            }
            try d.say("]", .{});
        },
        .object => |obj| {
            try d.say("{{", .{});
            var it = obj.iterator();
            var i: usize = 0;
            while (it.next()) |e| : (i += 1) {
                if (i != 0) try d.say(" ", .{});
                try d.say("{s}=", .{e.key_ptr.*});
                try printJsonCompact(d, e.value_ptr.*);
            }
            try d.say("}}", .{});
        },
    }
}

fn summarizeAsm(d: *Dev, side: S, exe: S, needle: S, dump_details: bool) !void {
    const out = d.text(.{ .argv = &.{ "/usr/bin/otool", "-tvV", exe } }) catch return;
    var lines = r.lines(out);
    var in_fn = false;
    var fn_name: S = "";
    var total: usize = 0;
    var calls: usize = 0;
    var traps: usize = 0;
    var divs: usize = 0;
    var spills: usize = 0;
    var neon: usize = 0;
    var branches: usize = 0;
    var fn_lines: std.ArrayList(S) = .empty;
    var call_lines: std.ArrayList(S) = .empty;
    while (lines.next()) |line| {
        if (std.mem.endsWith(u8, line, ":")) {
            if (in_fn) break;
            if (std.mem.find(u8, line, needle) != null and std.mem.find(u8, line, "lang_start") == null and std.mem.find(u8, line, "rt") == null) {
                in_fn = true;
                fn_name = line;
            }
            continue;
        }
        if (!in_fn) continue;
        if (line.len < 18) continue;
        total += 1;
        if (dump_details) try fn_lines.append(d.a, line);
        if (std.mem.find(u8, line, "\tbl\t") != null) {
            calls += 1;
            if (dump_details) try call_lines.append(d.a, line);
        }
        if (std.mem.find(u8, line, "\tbrk\t") != null) traps += 1;
        if (std.mem.find(u8, line, "\tudiv\t") != null or std.mem.find(u8, line, "\tsdiv\t") != null) divs += 1;
        if (std.mem.find(u8, line, "[sp") != null) spills += 1;
        if (std.mem.find(u8, line, ".16b") != null or std.mem.find(u8, line, ".4s") != null or std.mem.find(u8, line, ".8b") != null or std.mem.find(u8, line, ".2d") != null) neon += 1;
        if (std.mem.find(u8, line, "\tb.") != null or std.mem.find(u8, line, "\tcbz\t") != null or std.mem.find(u8, line, "\tcbnz\t") != null or std.mem.find(u8, line, "\ttbz\t") != null or std.mem.find(u8, line, "\ttbnz\t") != null) branches += 1;
    }
    try d.say("  ASM {s} ({s}): ops={d} br={d} bl={d} brk={d} div={d} sp={d} neon={d}\n", .{
        side, fn_name, total, branches, calls, traps, divs, spills, neon,
    });
    if (dump_details) {
        for (call_lines.items) |cl| try d.say("    CALL {s}\n", .{cl});
        const limit = @min(fn_lines.items.len, 90);
        for (fn_lines.items[0..limit]) |l| try d.say("    {s}\n", .{l});
        if (fn_lines.items.len > limit) try d.say("    ... ({d} more asm ops)\n", .{fn_lines.items.len - limit});
    }
}
