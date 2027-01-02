//! Diagnostics for people, in rustc's layout: what is wrong first, then what was not checked and why.
const std = @import("std");
const Rows = @import("rows.zig").Rows;
const check = @import("../rust/check.zig");
const typed_tree = @import("../rust/body/typed.zig");
const names = @import("../rust/names/crate.zig");
const files = @import("files.zig");
const paths = @import("../rust/paths.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
const debug = std.debug;

pub const Line = struct {
    fault: *const check.Fault,
    /// As it is shown.
    file: S,
    spot: ?names.Spot,

    /// Which cause it is, and where.
    fn order(x: Line, y: Line) std.math.Order {
        const file = mem.order(u8, x.file, y.file);
        if (file != .eq) return file;
        const place = std.math.order(if (x.spot) |s| s.offset else 0, if (y.spot) |s| s.offset else 0);
        if (place != .eq) return place;
        const cause = std.math.order(
            @backingInt(std.meta.activeTag(x.fault.cause)),
            @backingInt(std.meta.activeTag(y.fault.cause)),
        );
        return if (cause != .eq) cause else mem.order(u8, x.fault.reason, y.fault.reason);
    }

    /// Of several that are the same the first is shown, so nothing that is shown may depend on which was found first.
    fn before(_: void, x: Line, y: Line) bool {
        const first = x.order(y);
        if (first != .eq) return first == .lt;
        for ([_][2]S{ .{ x.fault.left, y.fault.left }, .{ x.fault.right, y.fault.right } }) |two| {
            // The shortest type says it best.
            if (two[0].len != two[1].len) return two[0].len < two[1].len;
            const text = mem.order(u8, two[0], two[1]);
            if (text != .eq) return text == .lt;
        }
        const codes = mem.order(u16, x.fault.codes, y.fault.codes);
        if (codes != .eq) return codes == .lt;
        const a = x.spot orelse return false;
        const b = y.spot orelse return false;
        return if (a.len != b.len) a.len < b.len else !a.expanded and b.expanded;
    }

    /// The same source can be built twice, as a dependency and for a build script, and a macro can make one fault
    /// often.
    fn same(x: Line, y: Line) bool {
        return x.order(y) == .eq;
    }
};

/// Counted from one.
pub const Where = struct { file: S, line: usize };

/// Of every fault that is a cause of its own.
pub fn places(a: A, r: check.Report) ![]const Where {
    var out: ArrayList(Where) = .empty;
    for (r.faults) |f| {
        if (f.cause == .cut) continue;
        const at = f.at orelse continue;
        const spot = try at.crate.find(at.place, at.token);
        try out.append(
            a,
            if (spot) |s| .{ .file = s.file, .line = s.line() } else .{ .file = at.crate.options.file, .line = 1 },
        );
    }
    return out.items;
}

pub const Lines = struct { wrong: []Line, open: []Line, cut: usize };

pub fn collect(a: A, dir: S, r: check.Report) !Lines {
    var errors: ArrayList(Line) = .empty;
    var skipped: ArrayList(Line) = .empty;
    var cut: usize = 0;
    for (r.faults) |*f| {
        if (f.cause == .cut) {
            cut += 1;
            continue;
        }
        const spot = if (f.at) |at| try at.crate.find(at.place, at.token) else null;
        const file = if (spot) |s| s.file else if (f.at) |at| at.crate.options.file else "";
        const line: Line = .{ .fault = f, .spot = spot, .file = try paths.shown(a, dir, file) };
        try (if (f.certain) &errors else &skipped).append(a, line);
    }
    return .{ .wrong = try sorted(errors.items), .open = try sorted(skipped.items), .cut = cut };
}

// Several numbers are guesses between rustc's own cases.
pub fn diagnosticCode(f: check.Fault) ?u16 {
    return if (f.certain and f.codes.len == 1 and f.codes[0] < 1000) f.codes[0] else null;
}

/// Paths below `dir` are shown from there.
pub fn write(a: A, w: *Io.Writer, dir: S, name: S, r: check.Report) !void {
    return writeRows(a, w, dir, name, r, null);
}

const Database = @import("../rust/session.zig").Database;

// Compare at the same source token after moving it past insertions and replacements.
// A fault inside replaced text can survive anywhere inside its replacement.
fn survives(old: Line, new: Line, edits: []const check.Edit) bool {
    if (!mem.eql(u8, old.file, new.file) or
        !std.meta.eql(old.fault.cause, new.fault.cause) or
        !mem.eql(u8, old.fault.reason, new.fault.reason)) return false;
    const spot = old.spot orelse return new.spot == null;
    const now = new.spot orelse return false;
    var offset: usize = spot.offset;
    var width_: usize = 0;
    for (edits) |e| {
        if (!mem.eql(u8, spot.file, e.file) or e.start > spot.offset) continue;
        if (e.end <= spot.offset) {
            offset = offset - (e.end - e.start) + e.text.len;
        } else {
            offset -= spot.offset - e.start;
            width_ = e.text.len;
        }
    }
    return now.offset >= offset and now.offset - offset <= width_;
}

fn attempt(a: A, dir: S, before: []const Line, target: *const Line, fix: *check.Fix, db: ?*const Database) !void {
    const crate = (target.fault.at orelse return).crate;
    var arena = heap.ArenaAllocator.init(@import("../fast/general.zig").general);
    defer arena.deinit();
    const scratch = arena.allocator();
    fix.scope = crate.options.name;
    const result = @import("recheck.zig").run(scratch, target.fault.*, fix.edits, db) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        fix.outcome = .incomplete;
        fix.first = @errorName(err);
        return;
    };
    fix.scope = try fmt.allocPrint(a, "{s}, {d}/{d} bodies checked", .{
        crate.options.name,
        result.checked,
        result.bodies,
    });
    const after = try collect(scratch, dir, result);
    const matched = try scratch.alloc(bool, after.wrong.len);
    @memset(matched, false);
    var gone = Io.Writer.Allocating.init(a);
    var remains = false;
    for (before) |*old| {
        if ((old.fault.at orelse continue).crate != crate) continue;
        for (after.wrong, matched) |new, *taken| {
            if (taken.* or !survives(old.*, new, fix.edits)) continue;
            taken.* = true;
            if (old == target) remains = true;
            break;
        } else {
            if (gone.written().len != 0) try gone.writer.writeAll(", ");
            try gone.writer.print("{s}:{d} ", .{ old.file, if (old.spot) |s| s.line() else 1 });
            if (diagnosticCode(old.fault.*)) |code| {
                try gone.writer.print("E{d:0>4}", .{code});
            } else {
                try gone.writer.writeAll(old.fault.reason);
            }
        }
    }
    fix.removed = gone.written();
    fix.leaves = @intCast(mem.countScalar(bool, matched, true));
    fix.adds = @intCast(matched.len - fix.leaves);
    for (after.wrong, matched) |new, taken| {
        if (taken) continue;
        var first = Io.Writer.Allocating.init(a);
        try first.writer.print("{s}:{d} ", .{ new.file, if (new.spot) |s| s.line() else 1 });
        try sentence(&first.writer, new.fault.*);
        fix.first = first.written();
        break;
    }
    fix.outcome = if (remains) .unchanged else if (after.open.len != 0 or result.status() == 2)
        .incomplete
    else if (fix.adds != 0) .then else .checks;
}

pub fn writeRows(a: A, w: *Io.Writer, dir: S, name: S, r: check.Report, rows: ?*Rows) !void {
    return diagnose(a, w, dir, name, r, rows, null);
}

fn proposalsFor(a: A, f: check.Fault, source: S, cell: bool) ![]const check.Fix {
    if (f.fixes.len != 0) return f.fixes;
    if (!cell) return if (f.wrapper != .none)
        @import("wrappers.zig").propose(a, f, source)
    else
        @import("import_fixes.zig").propose(a, f);
    var fixes: ArrayList(check.Fix) = .empty;
    if (f.wrapper != .none) {
        const wrappers = @import("wrappers.zig");
        const values = try wrappers.cell(a, f, source);
        try fixes.appendSlice(a, values);
    }
    for (try @import("clone_fix.zig").propose(a, f, source)) |value| {
        var copy = value;
        copy.producer = .clone;
        try fixes.append(a, copy);
    }
    for (try @import("borrow_fix.zig").propose(a, f, source)) |value| {
        var copy = value;
        copy.producer = .borrow;
        try fixes.append(a, copy);
    }
    for (try @import("import_fixes.zig").propose(a, f)) |value| {
        var copy = value;
        copy.producer = .imports;
        try fixes.append(a, copy);
    }
    return fixes.items;
}

pub fn tryFixes(a: A, dir: S, wrong: []Line, budget: *Rows, db: ?*const Database) !void {
    var label: usize = 0;
    var previous: ?Line = null;
    for (wrong) |*line| {
        const spot = line.spot orelse continue;
        if (spot.expanded or atSource(line.file, spot.line(), spot.offset, budget.replay).generated) continue;
        if (previous) |p| {
            if (!mem.eql(u8, p.file, line.file) or p.spot.?.line() != spot.line()) label = 0;
        }
        previous = line.*;
        const f = line.fault.*;
        if (budget.cell) |cell| {
            if (budget.tried >= cell.limit or
                !mem.eql(u8, line.file, "src/main.bl") or
                spot.offset < cell.start or
                spot.offset >= cell.end)
            {
                continue;
            }
        }
        const written = if (f.wrapper != .none or budget.cell != null) try spot.text.read(a, files.again) else null;
        const proposals = try proposalsFor(a, f, written orelse "", budget.cell != null);
        if (proposals.len == 0) continue;
        const source = written orelse try spot.text.read(a, files.again);
        const fixes = try a.dupe(check.Fix, proposals);
        for (fixes) |*fix| {
            fix.label = try letter(a, label);
            label += 1;
            const edits = try a.dupe(check.Edit, fix.edits);
            for (edits) |*edit| {
                if (mem.eql(u8, edit.file, spot.file)) edit.original = source;
            }
            fix.edits = edits;
            const enabled = if (budget.cell) |cell|
                cell.enabled[@backingInt(fix.producer)][@backingInt(fix.kind)]
            else
                true;
            if (enabled and try budget.reserveTrial(spot.file)) try attempt(a, dir, wrong, line, fix, db);
            for (edits) |*edit| edit.file = try paths.shown(a, dir, edit.file);
        }
        const annotated = try a.create(check.Fault);
        annotated.* = f;
        annotated.fixes = fixes;
        line.fault = annotated;
    }
}

pub fn diagnose(a: A, w: *Io.Writer, dir: S, name: S, r: check.Report, rows: ?*Rows, db: ?*const Database) !void {
    var local: Rows = .{ .a = a, .count_only = true };
    const budget = rows orelse &local;
    const lines = try collect(a, dir, r);
    const wrong = lines.wrong;
    const open = lines.open;
    const cut = lines.cut;
    try tryFixes(a, dir, wrong, budget, db);
    // A failed obligation can be attached to the wrapper that requested
    // it, with the argument as its related site. Never try an edit there.
    if (budget.replay) |replay| {
        for ([_][]Line{ wrong, open }) |group| {
            for (group) |*line| {
                if (line.fault.cause == .item) continue;
                const other = line.fault.related orelse continue;
                const primary = line.spot orelse continue;
                if (!atSource(line.file, primary.line(), primary.offset, replay).generated) continue;
                const spot = try other.crate.find(other.place, other.token) orelse continue;
                const file = try paths.shown(a, dir, spot.file);
                if (atSource(file, spot.line(), spot.offset, replay).generated) continue;
                line.spot = spot;
                line.file = file;
            }
        }
    }
    if (rows) |result| {
        for ([_][]Line{ wrong, open }) |group| {
            for (group) |line| {
                const f = line.fault.*;
                var buf: [5]u8 = undefined;
                const code = if (diagnosticCode(f)) |n|
                    try fmt.bufPrint(&buf, "E{d:0>4}", .{n})
                else if (f.certain)
                    "error"
                else
                    "incomplete";
                const mapped = if (line.spot) |spot|
                    atSource(line.file, spot.line(), spot.offset, budget.replay)
                else
                    position(line.file, 1, budget.replay);
                var message = Io.Writer.Allocating.init(a);
                if (!result.count_only) {
                    if (mapped.generated) try message.writer.writeAll("Compiler fault in generated source: ");
                    try describe(&message.writer, f);
                    try requiredAt(a, &message.writer, dir, f);
                }
                try result.add(.{
                    .crate = if (f.at) |at| at.crate.options.name else name,
                    .file = mapped.file,
                    .line = mapped.line,
                    .code = if (mapped.generated) "CompilerFault" else code,
                    .message = message.written(),
                    .fixes = if (mapped.generated) &.{} else f.fixes,
                });
            }
        }
    }
    for (wrong) |line| {
        try w.writeAll("error");
        if (diagnosticCode(line.fault.*)) |n| try w.print("[E{d:0>4}]", .{n});
        try w.writeAll(": ");
        try sentence(w, line.fault.*);
        try requiredAt(a, w, dir, line.fault.*);
        try w.writeByte('\n');
        try show(a, w, line, line.fault.*, budget.replay);
        if (budget.cell == null and line.fault.fixes.len != 0) {
            try remedies(w, line.file, if (line.spot) |s| s.line() else 1, line.fault.fixes);
        }
    }
    for (open) |line| {
        try w.writeAll("not checked: ");
        try skip(w, line.fault.*);
        try requiredAt(a, w, dir, line.fault.*);
        try w.writeByte('\n');
        try show(a, w, line, null, budget.replay);
    }
    if (wrong.len != 0) {
        try w.print("error: could not compile `{s}` due to {d} error{s}\n", .{
            name,
            wrong.len,
            if (wrong.len == 1) "" else "s",
        });
        if (r.checked < r.bodies) try w.print("{d} of {d} bodies were checked in full\n", .{ r.checked, r.bodies });
    } else if (r.status() != 0) {
        try w.print("`{s}` is not checked in full: {d} of {d} bodies were, and {d} place{s} above stopped the rest", .{
            name,     r.checked,                      r.bodies,
            open.len, if (open.len == 1) "" else "s",
        });
        if (cut != 0) try w.print(" ({d} definitions use something that was refused)", .{cut});
        try w.writeByte('\n');
    }
}

fn letter(a: A, index: usize) !S {
    if (index < 26) return a.dupe(u8, &.{@as(u8, @intCast('a' + index))});
    return fmt.allocPrint(a, "a{d}", .{index + 1});
}

fn remedies(w: *Io.Writer, file: S, number: usize, fixes: []const check.Fix) !void {
    var skipped: usize = 0;
    var accept: ?S = null;
    for (fixes) |fix| {
        const automatic = fix.kind == .sure and fix.outcome == .checks;
        if (automatic) {
            try w.writeAll("  sure  ");
        } else {
            try w.print("  {s}  ", .{fix.label});
            // Saving a regression intentionally leaves the failed clause in place.
            if (accept == null and (fix.outcome == .checks or fix.outcome == .then or
                (fix.regression and fix.outcome == .unchanged and fix.adds == 0))) accept = fix.label;
        }
        try w.print("{s}  ", .{fix.name});
        switch (fix.outcome) {
            .untried => {
                skipped += 1;
                try w.writeAll("not tried");
            },
            .unchanged => try w.writeAll("error remains"),
            .incomplete => try w.writeAll("check incomplete"),
            .then => try w.writeAll("then"),
            .checks => try w.writeAll("checks"),
        }
        if (fix.first.len != 0) try w.print(" {s}", .{fix.first});
        if (fix.scope.len != 0) try w.print(" ({s})", .{fix.scope});
        if (fix.removed.len != 0) try w.print(" removes {s}", .{fix.removed});
        try w.writeByte('\n');
    }
    if (skipped != 0) try w.print("  {d} not tried\n", .{skipped});
    if (accept) |key| try w.print("accept: project.fix(\"{s}:{d}\", \"{s}\")\n", .{ file, number, key });
}

/// The same faults, `file:line: cause` each, for programs.
pub fn flat(a: A, w: *Io.Writer, dir: S, r: check.Report) !void {
    var all: ArrayList(Line) = .empty;
    for (r.faults) |*f| {
        if (f.cause == .cut) continue;
        const spot = if (f.at) |at| try at.crate.find(at.place, at.token) else null;
        const file = if (spot) |s| s.file else if (f.at) |at| at.crate.options.file else "";
        try all.append(a, .{ .fault = f, .spot = spot, .file = try paths.shown(a, dir, file) });
    }
    for (try sorted(all.items)) |line| {
        try w.print("{s}:{d}: ", .{ line.file, if (line.spot) |s| s.line() else 1 });
        if (!line.fault.certain) try w.writeAll("not checked: ");
        try describe(w, line.fault.*);
        try requiredAt(a, w, dir, line.fault.*);
        try w.writeByte('\n');
    }
}

/// A single diagnostic without its source frame. The caller omits dependent failures (.cut).
pub fn describe(w: *Io.Writer, f: check.Fault) Io.Writer.Error!void {
    return if (f.certain) sentence(w, f) else skip(w, f);
}

fn requiredAt(a: A, w: *Io.Writer, dir: S, f: check.Fault) !void {
    const at = (if (f.cause == .item or f.cause == .names) f.related else f.implied_by) orelse return;
    const label: S = switch (f.cause) {
        .item => "other impl",
        .names => "first defined",
        else => "bound declared",
    };
    if (try at.crate.find(at.place, at.token)) |spot| {
        try w.print(" ({s} at {s}:{d})", .{ label, try paths.shown(a, dir, spot.file), spot.line() });
    } else {
        try w.print(" ({s} in {s})", .{ label, try paths.shown(a, dir, at.crate.options.file) });
    }
}

/// What was checked only as far as anyone can without these. Once for the whole answer.
pub fn without(w: *Io.Writer, lacks: []const names.Lack) !void {
    if (lacks.len == 0) return;
    try w.writeAll("checked without");
    for (lacks, 0..) |lack, i| {
        try w.print("{s} {s} (for `{s}`)", .{ if (i == 0) "" else ",", lack.library, lack.crate });
    }
    try w.print(
        ": not on this machine, so {s} link lines are not known, and no program can be built\n",
        .{if (lacks.len == 1) "its version and" else "their versions and"},
    );
}

fn sorted(lines: []Line) ![]Line {
    mem.sortUnstable(Line, lines, {}, Line.before);
    var n: usize = 0;
    for (lines) |line| {
        if (n != 0 and lines[n - 1].same(line)) continue;
        lines[n] = line;
        n += 1;
    }
    return lines[0..n];
}

const Position = struct { file: S, line: usize, generated: bool = false, source: ?S = null, column: usize = 0 };

fn atSource(file: S, number: usize, offset: usize, replay: ?Rows.Replay) Position {
    const mapped = position(file, number, replay);
    if (mapped.generated or !mem.eql(u8, mapped.file, "cell")) return mapped;
    const input = (replay orelse return mapped).input orelse return mapped;
    const byte = input.offset(offset) orelse return .{ .file = file, .line = number, .generated = true };
    const before = input.text[0..byte];
    const start = if (mem.lastIndexOfScalar(u8, before, '\n')) |i| i + 1 else 0;
    return .{
        .file = mapped.file,
        .line = 1 + mem.countScalar(u8, before, '\n'),
        .source = input.text[start..],
        .column = byte - start,
    };
}

test "a query diagnostic points into the original chain and excludes generated setup" {
    const replay: Rows.Replay = .{
        .expr = "setup\nquery.take(2)",
        .earlier = 0,
        .input = .{ .text = "p().take(2)", .start = 30, .skip = 3 },
    };
    const call = atSource("src/main.bl", 3, 31, replay);
    try testing.expectEqual(4, call.column);
    try testing.expectEqual(1, call.line);
    try testing.expect(atSource("src/main.bl", 2, 12, replay).generated);
}

// Generated main has one line before the declarations and one after the cell.
fn position(file: S, number: usize, replay: ?Rows.Replay) Position {
    const raw: Position = .{ .file = file, .line = number };
    const source = replay orelse return raw;
    const generated: Position = .{ .file = file, .line = number, .generated = true };
    for (source.generated) |path| if (mem.eql(u8, file, path)) return generated;
    if (!mem.eql(u8, file, "src/main.bl")) return raw;
    if (number <= 1) return generated;
    const n = number - 1;
    if (n <= source.earlier) return .{ .file = "session", .line = n };
    if (n > 1 + mem.countScalar(u8, source.expr, '\n')) return generated;
    return .{ .file = "cell", .line = n - source.earlier };
}

test "replay positions identify wrappers and preserve dependency locations" {
    const t = testing;
    const src: Rows.Replay = .{ .expr = "fn f() {}\n1 +\n é", .earlier = 1 };
    const file = "src/main.bl";
    try t.expect(position("helper.bl", 7, .{ .expr = "", .earlier = 0, .generated = &.{"helper.bl"} }).generated);
    try t.expectEqualDeep(Position{ .file = file, .line = 1, .generated = true }, position(file, 1, src));
    try t.expectEqualDeep(Position{ .file = "session", .line = 1 }, position(file, 2, src));
    try t.expectEqualDeep(Position{ .file = "cell", .line = 1 }, position(file, 3, src));
    try t.expectEqualDeep(Position{ .file = file, .line = 5, .generated = true }, position(file, 5, src));
    try t.expectEqualDeep(Position{ .file = "dep/lib.rs", .line = 7 }, position("dep/lib.rs", 7, src));
}

fn show(a: A, w: *Io.Writer, line: Line, label: ?check.Fault, replay: ?Rows.Replay) !void {
    const spot = line.spot orelse {
        if (position(line.file, 1, replay).generated) try w.writeAll("Compiler fault in generated source\n");
        return w.print(" --> {s}\n\n", .{line.file});
    };
    const original = spot.line();
    const mapped = atSource(line.file, original, spot.offset, replay);
    const number = mapped.line;
    const file = mapped.file;
    if (mapped.generated) try w.writeAll("Compiler fault in generated source\n");
    const start = spot.text.lines[original - 1];
    const rest = mapped.source orelse (try spot.text.read(a, files.again))[start..];
    const text = mem.trimEnd(u8, rest[0 .. mem.indexOfScalar(u8, rest, '\n') orelse rest.len], " \t\r");
    const at = if (mapped.source != null) mapped.column else spot.offset - start;
    const margin = fmt.count("{d}", .{number});
    try w.splatByteAll(' ', margin);
    try w.print("--> {s}:{d}:{d}\n", .{ file, number, 1 + width(text[0..@min(at, text.len)]) });
    // A generated file can have everything on one line.
    if (text.len > 400) return w.writeByte('\n');
    try w.splatByteAll(' ', margin);
    try w.print(" |\n{d} | ", .{number});
    // The caret must stand below its place, whatever a tab is worth.
    for (text) |c| try w.writeAll(if (c == '\t') "    " else &.{c});
    try w.writeByte('\n');
    try w.splatByteAll(' ', margin);
    try w.writeAll(" | ");
    for (text[0..@min(at, text.len)]) |c| {
        if (c == '\t') try w.writeAll("    ") else if (c & 0xc0 != 0x80) try w.writeByte(' ');
    }
    const end = @min(text.len, at + spot.len);
    try w.splatByteAll('^', @max(1, if (end > at) width(text[at..end]) else 0));
    if (label) |f| {
        if (f.cause == .typed and f.left.len != 0 and f.right.len != 0) switch (f.cause.typed) {
            .mismatched_types => if (f.record_hint.len != 0)
                try w.print(" {s}", .{f.record_hint})
            else
                try w.print(" expected `{s}`, found `{s}`", .{ f.right, f.left }),
            else => {},
        };
    }
    if (spot.expanded) try w.writeAll(" in the code that this macro makes");
    try w.writeAll("\n\n");
}

fn width(text: S) usize {
    var n: usize = 0;
    for (text) |c| n += @intFromBool(c & 0xc0 != 0x80);
    return n;
}

fn skip(w: *Io.Writer, f: check.Fault) Io.Writer.Error!void {
    switch (f.cause) {
        .script => {
            try w.writeAll("this crate needs the output of its build script, ");
            if (f.left.len == 0) {
                try w.writeAll(if (@import("builtin").os.tag == .windows)
                    "and no build script runs on Windows yet"
                else
                    "and blaze-host-worker, which confines scripts, is not installed beside blaze");
            } else {
                try w.print("which was refused: {s}", .{f.left});
            }
        },
        .names => |code| if (code.state() == .gap) try sentence(w, f) else {
            try sentence(w, f);
            try w.writeAll(", unless something that is not supported yet defines it");
        },
        .typed => |code| if (code == .unproved)
            try w.writeAll(f.reason)
        else if (code == .gap)
            try w.writeAll("blaze does not check this expression yet")
        else {
            try sentence(w, f);
            try w.writeAll(", unless something that is not supported yet changes it");
        },
        .flow => {
            try sentence(w, f);
            try w.writeAll(", unless something that is not supported yet changes it");
        },
        .item => if (f.codes.len != 0)
            try sentence(w, f)
        else
            try w.print("blaze stopped at this item ({s})", .{f.reason}),
        .failed => try w.print("blaze stopped here ({s})", .{f.reason}),
        .cut => unreachable,
    }
}

/// Whether `sentence` needs only the code and `left`. An item that needs a refused body keeps no more of its fault.
fn complete(code: check.BodyCode) bool {
    return switch (code) {
        .typed => |t| switch (t) {
            .unproved, .counterexample, .bad_code, .gap => false,
            else => true,
        },
        .flow => |f| switch (f) {
            .arithmetic_may_overflow, .arithmetic_always_overflows => false,
            else => true,
        },
    };
}

fn sentence(w: *Io.Writer, fault: check.Fault) Io.Writer.Error!void {
    if (fault.record_hint.len != 0) return w.writeAll(fault.record_hint);
    switch (fault.cause) {
        .names => |code| switch (code) {
            .compile_error => return w.writeAll(fault.reason),
            .syntax => return w.print("this is not valid syntax: {s}", .{fault.reason}),
            .unresolved_import => return w.print("the import `{s}` leads to nothing", .{fault.reason}),
            .unresolved_path => return if (fault.right.len != 0)
                w.writeAll(fault.right)
            else
                w.print("cannot find `{s}` here", .{fault.reason}),
            .unresolved_unstable => return w.print(
                "cannot find `{s}`: it is in an unstable module, which may have had it in another version",
                .{fault.reason},
            ),
            .outer_parameter => return w.print(
                "`{s}` belongs to the item around this one, which cannot name it",
                .{fault.reason},
            ),
            .outer_local => return w.print(
                "`{s}` is a local of the function around this item, which cannot use it",
                .{fault.reason},
            ),
            .constant_local => return w.print(
                "`{s}` has a value only when the program runs, and a constant needs one before",
                .{fault.reason},
            ),
            .shadowed => return w.print(
                "a binding cannot be named `{s}`: that is a static, a constant or a constructor",
                .{fault.reason},
            ),
            .no_module => return w.print("`{s}` is no module, and only a module can see an item", .{fault.reason}),
            .dependent_parameter => return w.print(
                "the type of a constant parameter cannot name `{s}`, another parameter",
                .{fault.reason},
            ),
            .module_arguments => return w.print(
                "`{s}` is a module here, which takes no generic arguments",
                .{fault.reason},
            ),
            .parameter_pattern => return w.writeAll(
                "a function without a body only names its parameters: write `name` or `_` here",
            ),
            .dotted_range => return w.writeAll("since edition 2021 a range pattern is written with `..=`"),
            .needless_visibility => return w.writeAll(
                "nothing decides who sees this but the item that it belongs to: remove the `pub`",
            ),
            .lifetime_name => return w.print("a lifetime parameter cannot be called `{s}`", .{fault.reason}),
            .unrelated_module => return w.print(
                "`{s}` is not around this item, so the item cannot be visible only there",
                .{fault.reason},
            ),
            .outer_label => return w.print("the label `{s}` is outside this closure or block", .{fault.reason}),
            .unresolved_macro => return if (fault.right.len != 0)
                w.writeAll(fault.right)
            else
                w.print("cannot find the macro `{s}` here", .{fault.reason}),
            .no_rule_matched => return w.print("no rule of this macro accepts these tokens ({s})", .{fault.reason}),
            .ambiguous => return w.print("`{s}` can mean more than one thing here", .{fault.reason}),
            .private => return w.print("`{s}` is private", .{fault.reason}),
            .duplicate => return w.print("`{s}` is defined more than once", .{fault.reason}),
            .missing_file => return w.print("there is no file for this module ({s})", .{fault.reason}),
            .refused_file => return w.print("this file is not read: {s}", .{fault.reason}),
            .recursion_limit => return w.print("this expands without an end in sight ({s})", .{fault.reason}),
            .malformed_attribute => return w.print("`{s}` takes other arguments than these", .{fault.reason}),
            .attribute_arguments => return w.print("`{s}` does not take this argument", .{fault.reason}),
            .attribute_count => return w.print("`{s}` takes exactly one argument", .{fault.reason}),
            .attribute_twice => return w.print("`{s}` gives an argument twice", .{fault.reason}),
            .attribute_alignment => return w.print(
                "`{s}` asks for an alignment that is no power of two up to 2^29",
                .{fault.reason},
            ),
            .attribute_reason => return w.print(
                "`{s}` has something after its reason, which comes last",
                .{fault.reason},
            ),
            .attribute_since => return w.print("`{s}` does not say since when", .{fault.reason}),
            .attribute_feature => return w.print("`{s}` does not name its feature", .{fault.reason}),
            .invalid_attribute => return w.print("this attribute is not valid here ({s})", .{fault.reason}),
            .feature_gate => return w.print("this is not stable: add `#![feature({s})]` to the crate", .{fault.reason}),
            .missing_library => return w.print(
                "its build script makes this only with {s}, which is not on this machine",
                .{fault.reason},
            ),
            .missing_env => return w.writeAll(fault.reason),
            .gap => return w.print("blaze does not support this yet ({s})", .{fault.reason}),
        },
        .typed => |code| {
            const l = fault.left;
            const r = fault.right;
            const one = l.len != 0;
            const both = one and r.len != 0;
            switch (code) {
                .mismatched_types => return if (both)
                    w.print("this has type `{s}`, but `{s}` is expected here", .{ l, r })
                else
                    w.writeAll("this does not have the type that is expected here"),
                .argument_count,
                .closure_argument_count,
                => return w.writeAll("this call has the wrong number of arguments"),
                .variadic_argument_count => return w.writeAll("this call has too few arguments"),
                .unpromoted_variadic => return if (one)
                    w.print("C cannot pass a `{s}` to `...`: cast it to the wider type first", .{l})
                else
                    w.writeAll("C cannot pass this type to `...`: cast it to the wider type first"),
                .wrong_generic_count => return w.writeAll("the wrong number of generic arguments is given"),
                .not_a_struct_field => return w.writeAll("the struct has no field with this name"),
                // The bound, and the one that it comes down to: `E: From<u64>` by an impl that asks `E: IntFrom<u64>`.
                .unsatisfied_bound, .projection_mismatch => {
                    if (fault.field.len != 0 and both) {
                        return w.print("field `{s}` has type `{s}`, which fails the bound `{s}`", .{
                            fault.field,
                            r,
                            l,
                        });
                    }
                    if (!one) {
                        return if (r.len == 0)
                            w.writeAll("a trait that is required here is not implemented")
                        else
                            w.print("`{s}` does not implement a trait that is required here", .{r});
                    }
                    try w.print("`{s}` does not hold", .{l});
                    if (r.len != 0 and !mem.eql(u8, l, r)) try w.print(", because `{s}` does not", .{r});
                },
                .endless_goal => return if (one)
                    w.print(
                        "whether `{s}` holds depends on ever more bounds: break the circle, or raise `#![recursion_limit]`",
                        .{l},
                    )
                else
                    w.writeAll("this depends on ever more bounds: break the circle, or raise `#![recursion_limit]`"),
                .endless_deref => return if (one)
                    w.print("dereferencing `{s}` does not end within `#![recursion_limit]`", .{l})
                else
                    w.writeAll("dereferencing this does not end within `#![recursion_limit]`"),
                .type_annotations_needed => return if (one)
                    w.print("the type `{s}` is not known here: write it", .{l})
                else
                    w.writeAll("the type is not known here: write it"),
                .undecided_bound, .undecided_projection => return if (one)
                    w.print("several types could satisfy `{s}` here: write the one that is meant", .{l})
                else
                    w.writeAll("several types could satisfy a bound here: write the one that is meant"),
                .undecided_self => return if (one)
                    w.print("nothing says for which type `{s}` is meant: write `<Type as Trait>::name`", .{l})
                else
                    w.writeAll("nothing says for which type this trait is meant: write `<Type as Trait>::name`"),
                .call_inputs => return if (both)
                    w.print("this takes `{s}`, but it is called with `{s}`", .{ l, r })
                else
                    w.writeAll("this takes other arguments than it is called with"),
                .call_arity => return w.writeAll("this takes another number of arguments than it is called with"),
                .closure_in_itself => return w.writeAll(
                    "this closure takes or gives a type that names the closure itself, and such a type has no end",
                ),
                .closure_kind => return w.writeAll(
                    "this closure changes or uses up what it captures, so it cannot be called in the way that is required here",
                ),
                .cast_to_bool => return w.writeAll("a number cannot be cast to `bool`: compare it with zero"),
                .cast_to_char => return w.writeAll("only `u8` can be cast to `char`"),
                .non_primitive_cast => return if (both)
                    w.print("`{s}` cannot be cast to `{s}`", .{ l, r })
                else
                    w.writeAll("only primitive types can be cast"),
                .invalid_cast => return if (both)
                    w.print("a cast from `{s}` to `{s}` is not allowed", .{ l, r })
                else
                    w.writeAll("this cast is not allowed"),
                .no_field => return if (one)
                    w.print("`{s}` has no such field", .{l})
                else
                    w.writeAll("there is no such field"),
                .no_method => return if (one)
                    w.print("`{s}` has no such method", .{l})
                else
                    w.writeAll("there is no such method"),
                .newer_method => return w.writeAll(if (one)
                    l
                else
                    "this method is newer than the crate's `rust-version`"),
                .not_callable => return if (one)
                    w.print("a `{s}` cannot be called", .{l})
                else
                    w.writeAll("this cannot be called"),
                .ambiguous_member_type => return w.writeAll(
                    "write `<Type as Trait>::Name`: a type has no such names of its own",
                ),
                .ambiguous_method => return if (r.len != 0)
                    w.print("more than one trait gives this method. Name one of {s}", .{r})
                else
                    w.writeAll("more than one trait gives this method: name the trait"),
                .not_dereferencable => return if (one)
                    w.print("a `{s}` cannot be dereferenced", .{l})
                else
                    w.writeAll("this cannot be dereferenced"),
                .unary_operand => return if (one)
                    w.print("this operator does not take `{s}`", .{l})
                else
                    w.writeAll("this operator does not take this type"),
                .not_indexable => return if (one)
                    w.print("a `{s}` cannot be indexed", .{l})
                else
                    w.writeAll("this cannot be indexed"),
                .not_iterable => return if (one)
                    w.print("`{s}` is not an iterator", .{l})
                else
                    w.writeAll("this cannot be iterated over"),
                .private, .private_member => return w.writeAll("this field is private"),
                .private_item => return w.writeAll("this function or constant is private"),
                .private_type => return if (one)
                    w.print("type `{s}` is private", .{l})
                else
                    w.writeAll("a type in this signature is private"),
                .sealed_field => return if (one)
                    w.print("this field is sealed. Methods that change it include {s}", .{l})
                else
                    w.writeAll(
                        "only the defining module and its children can build or change a sealed value or access a field with interior mutability",
                    ),
                .private_constructor => return w.writeAll(
                    "a field of this struct is private, so its constructor is too",
                ),
                .non_exhaustive => return w.writeAll("this `match` leaves out some values"),
                .refutable => return w.writeAll("this pattern leaves out some values: use `if let` or `let ... else`"),
                .duplicate_field => return w.writeAll("this field is given twice"),
                .missing_field => return w.writeAll("a field of this struct is missing"),
                .array_pattern_length => return w.writeAll("this pattern does not have the length of the array"),
                .array_pattern_minimum => return w.writeAll("this pattern needs more elements than the array has"),
                .array_pattern_open => return w.writeAll("a pattern needs an array whose length is known"),
                .expected_sequence => return if (one)
                    w.print("a slice pattern needs an array or a slice, not `{s}`", .{l})
                else
                    w.writeAll("a slice pattern needs an array or a slice"),
                .no_object => return if (one)
                    w.print("`{s}` is not dyn compatible", .{l})
                else
                    w.writeAll("this trait is not dyn compatible"),
                .opaque_parameters => return w.writeAll(
                    "an item that defines an `impl Trait` alias names it with its own parameters, and its type can have no others",
                ),
                .unproved, .counterexample => return w.writeAll(fault.reason),
                .literal_panic => return if (one)
                    w.print("the literal constructor panicked with {s}", .{l})
                else
                    w.writeAll("the literal constructor panicked"),
                .bad_code => return w.print("cannot run this quoted code ({s})", .{fault.reason}),
                .open_constant => return w.writeAll("a pattern cannot depend on a generic parameter"),
                .added_auto_trait => return w.writeAll("a pointer cast cannot add an auto trait to a trait object"),
                .thin_to_wide => return w.writeAll("a thin pointer cannot be cast to a wide one"),
                .invalid_operand, .assigned_operand => return if (both)
                    w.print("this operator does not take `{s}` and `{s}`", .{ l, r })
                else if (one)
                    w.print("this operator does not take `{s}`", .{l})
                else
                    w.writeAll("this operator does not take these types"),
                .integer_out_of_range => return if (one)
                    w.print("this number does not fit in `{s}`", .{l})
                else
                    w.writeAll("this number does not fit in its type"),
                .misplaced_assembly => return w.writeAll(
                    "`naked_asm!` belongs in a `#[naked]` function, and `asm!` in any other",
                ),
                .naked_parameter => return w.writeAll("a parameter of a naked function is a plain name"),
                .naked_body => return w.writeAll("the body of a naked function is one `naked_asm!` and nothing else"),
                .naked_attribute => return w.writeAll(
                    "this function has an attribute that a naked function cannot have",
                ),
                .object_return => return w.writeAll(
                    "a function cannot return a trait object by value: its size is not known",
                ),
                .unsized_move => return if (one)
                    w.print("a value of type `{s}` cannot be moved: its size is not known", .{l})
                else
                    w.writeAll("a value cannot be moved if its size is not known"),
                .missing_else => return w.writeAll("this `if` needs an `else`: a value is expected here"),
                .missing_return_value => return w.writeAll("this `return` needs a value"),
                .yield_outside_walk => return w.writeAll(
                    "this needs a function that says what it yields: write `yields T` after its parameters, and keep the yield out of closures",
                ),
                .return_outside_function => return w.writeAll(
                    "this needs a function or a closure to leave, and a constant, a static, a length and a discriminant are neither",
                ),
                .tail_call_operand => return w.writeAll("`become` takes a call of a function or a method"),
                .unordered_range => return w.writeAll("only numbers and characters have a range pattern"),
                .moved_capture => return w.writeAll(
                    "this closure can be called more than once, so it cannot move out what it captured",
                ),
                .fixed_borrow => return w.writeAll(
                    "this cannot be borrowed as `&mut`: what it is reached through gives only shared access",
                ),
                .fixed_assignment => return w.writeAll(
                    "this cannot be assigned: what it is reached through gives only shared access",
                ),
                .invalid_place, .invalid_changed_place => return w.writeAll("this cannot be assigned to"),
                .invalid_raw_place => return w.writeAll(
                    "this value has no address to take: give it a name with `let` first",
                ),
                .named_destructor => return w.writeAll(
                    "a destructor cannot be called or named, because it runs again where the value ends: use `drop(value)`",
                ),
                .fallible_static => {
                    try w.writeAll("ending this static can return ");
                    try if (one) w.print("`{s}`", .{l}) else w.writeAll("an error");
                    return w.writeAll(
                        ". Keep the value in a function that handles the error or use a type with `End<Error = !>`",
                    );
                },
                .end_error => {
                    try w.writeAll("ending this value can return ");
                    try if (one) w.print("`{s}`", .{l}) else w.writeAll("an error");
                    try w.writeAll(". Include it in the return type or use `Result<T, _>`, or ");
                    if (r.len == 0) return w.writeAll("name the value and handle `value.end()` here");
                    return w.print("handle `{s}.end()` before leaving this scope", .{r});
                },
                .needs_unsafe => return w.writeAll("this needs an `unsafe` block"),
                .wildcard_enum_arm => return w.writeAll(
                    "name every variant of the enum: in the blaze edition `_` does not stand for them",
                ),
                .write_the_type => return w.writeAll("write the type here: the blaze edition does not guess it"),
                .no_such_member => return w.writeAll("the type has no such member"),
                .missing_capability => return w.writeAll("no value in scope has the type of the `using` parameter"),
                .ambiguous_capability => return w.writeAll(
                    "several values in scope have the type of the `using` parameter",
                ),
                .unmarked_change => return w.writeAll("this call can change the value: write `mut` before it"),
                .unmarked_keep => return w.writeAll(
                    "this call keeps the value, and it is gone after it: write `move` before it, or pass a `.clone()`",
                ),
                .needless_change => return w.writeAll("this call only looks at the value: remove the `mut`"),
                .not_const => return w.writeAll("a constant cannot call a function that is not `const`"),
                .thread_local_in_constant => return w.writeAll(
                    "a constant cannot use a `#[thread_local]` static: each thread has its own",
                ),
                .member_escapes => return w.writeAll("a type of an `inline for` member is used outside the loop"),
                .other => return w.writeAll("this expression does not type-check"),
                .gap => return w.writeAll("blaze does not check this expression yet"),
            }
        },
        .flow => |code| return w.writeAll(switch (code) {
            .lifetime => if (fault.through.len != 0)
                return w.print("the context cannot end `{s}` because the lifetimes do not match", .{fault.through})
            else
                "a reference may not live long enough here",
            .unproved_lifetime => if (fault.through.len != 0)
                return w.print(
                    "cannot prove that the context may end `{s}` here: end it by name, or give it a type with fewer lifetimes",
                    .{fault.through},
                )
            else
                "cannot prove that this lives long enough: copy or own the value here, or name its lifetime in the signature",
            .unproved_loan => "cannot prove that nothing borrows this any more: use the borrow for the last time before here, or own a copy of what it reads",
            .bound => "what this holds while it is suspended does not meet a bound",
            .mismatched => "the types differ in the lifetimes of a `for<..>` within them",
            .uninitialized => "this is used before it has a value on every path",
            .moved => if (fault.through.len != 0)
                return w.print("`{s}` was moved before", .{fault.through})
            else
                "this value was moved before",
            .constant_drop => "the destructor of this value cannot run while compiling",
            .kept_cell => "a constant cannot keep a reference to a temporary that can change behind it; name the value in a `static` of its own",
            .kept_mut => "a constant cannot keep a `&mut` to a temporary",
            .immutable => "this is assigned twice, or borrowed as `&mut`, but it is not `mut`",
            .double_mut => "this is already borrowed as `&mut`",
            .conflict => "this borrow conflicts with one that is still in use",
            .capture_after => "this closure needs exclusive access to what is already borrowed",
            .before_capture => "this is borrowed while a closure has exclusive access to it",
            .captured_twice => "two closures need exclusive access to this at the same time",
            .borrowed_use => "this is used while it is borrowed as `&mut`",
            .borrowed_move => "this is moved while it is borrowed",
            .borrowed_assign => "this is assigned while it is borrowed",
            .borrowed_content => {
                if (fault.look_param) {
                    return w.print(
                        "`{s}` only looks at the value: write `move {s}: T` in the signature, or `.clone()`",
                        .{ fault.through, fault.through },
                    );
                }
                if (fault.through.len != 0) {
                    return w.print("cannot move out of `{s}` because it is borrowed", .{fault.through});
                }
                return w.writeAll("a value cannot be moved out of a borrow");
            },
            .tested => "a value cannot be replaced while an index into it, or the guard of a `match` on it, is evaluated",
            .indexed_move => "a value cannot be moved out of an array or a slice by its index",
            .destructor_move => "a field cannot be moved out of a type that implements `Drop`",
            .captured_escape => "this closure borrows a local and may outlive it; `move` makes it own what it uses",
            .escape => "this returns a reference to something that ends with the function",
            .readonly => "this cannot be assigned through a shared reference",
            .borrow_mut => "this cannot be borrowed as `&mut`: it is not mutable",
            .dangling => "this does not live as long as the reference to it",
            .suspended_borrow => "this borrows what the function itself owns, and the borrow is still in use after a `yield`: take the value as a reference, `&T`, so that the caller keeps it, or go through the value itself",
            .temporary => "this temporary value ends while it is still borrowed; bind it with `let` to keep it",
            .head_temporary => if (fault.left.len != 0)
                return w.print(
                    "this keeps `{s}` for every arm: name it with `let`. Write `let guard = {s};` and use `guard` here",
                    .{ fault.left, fault.left },
                )
            else
                "this keeps a temporary for every arm: name it with `let`",
            .sizes_differ => "these two types do not always have the same size, so one cannot be read as the other",
            .unaligned => "this field of a packed type may lie at an address that its type does not allow, so no reference to it can exist; copy the value, or take its address with `&raw const`",
            .endless => "this future holds itself, so it has no size; box the call, as in `Box::pin(f()).await`",
            .unending => "a value of this type owns ever larger types without end, so no code can drop it",
            .destroyed => "the destructor of what holds this could still use it, so it cannot stay borrowed",
            .thread_borrow => "a reference to a thread-local variable outlives the function that made it",
            .arithmetic_may_overflow, .arithmetic_always_overflows => {
                const o = fault.operation.?;
                const wider = if (o.widens()) ", use a wider type" else "";
                if (code == .arithmetic_always_overflows) {
                    return w.print(
                        "this `{s}` always overflows, which is a panic: write {s}{s}, or correct the operands",
                        .{ o.sign(), o.explicit(), wider },
                    );
                }
                return w.print(
                    "this `{s}` may overflow, which is a panic, and this function must not panic{s}: write {s}{s}, or check the operands first",
                    .{ o.sign(), fault.limit, o.explicit(), wider },
                );
            },
            .divisor_may_be_zero => return w.print("this divisor may be zero{s}", .{fault.limit}),
            .length_mismatch => {
                if (fault.right.len == 0) return w.writeAll("the result must have the promised input length");
                return w.print("cannot prove `{s}`. Test `if {s} {{ … }}` before the call", .{
                    fault.right,
                    fault.right,
                });
            },
            .index_may_be_outside => {
                const guard = if (fault.right.len == 0) "index < slice.len()" else fault.right;
                return w.print("cannot prove `{s}`{s}. Guard the access with `if {s} {{ … }}`", .{
                    guard,
                    fault.limit,
                    guard,
                });
            },
            .linear_drop => "this value must be used up and is dropped instead. To give it up on purpose, write `unsafe(contract) { std::mem::abandon(value) }`",
            .linear_overwrite => "this value must be used up and is overwritten instead",
            .linear_lost => "this value must be used up and is lost on one path",
            .linear_divided => "some fields were moved out of this value, so nothing can end the rest. Take it apart with a pattern that names every field, `field: _` for one that is not needed",
            .linear_suspend => "this value must be used up before the function suspends",
            .unhandled => "this result must be handled",
            .linear_context => {
                if (fault.field.len != 0) {
                    return w.print(
                        "several providers could end this value ({s}). Tie it to one provider with a lifetime in the signature",
                        .{fault.field},
                    );
                }
                if (fault.right.len != 0) {
                    return w.print("this value can come from {s} or {s}. End it on each path before they join", .{
                        fault.left,
                        fault.right,
                    });
                }
                return w.writeAll("several contexts could end this value. Choose one explicitly");
            },
            .wrong_provider => if (fault.right.len != 0)
                return w.print("this value was made with {s} but gets {s} here", .{ fault.left, fault.right })
            else
                "this provider differs from the one that made the value",
            .provider_gone => if (fault.left.len != 0)
                return w.print("the provider {s} ends before this value", .{fault.left})
            else
                "the provider that made this value is no longer available at its end",
            .code_once => "call each code parameter exactly once on every path, in parameter order",
            .code_effect => "call the code parameter before any other effect or loop",
        }),
        .item => {
            if (fault.within) |x| {
                if (complete(x.code)) {
                    var body = fault;
                    body.cause = x.code.cause();
                    body.left = x.left;
                    try sentence(w, body);
                    if (x.evaluated.len != 0) try w.print(", while evaluating {s}", .{x.evaluated});
                    return;
                }
            }
            const code = if (fault.codes.len == 1) fault.codes[0] else 0;
            // The evaluator says why after the number.
            if (code == 38 and mem.eql(u8, fault.reason, "E0038 callback")) {
                return w.writeAll(
                    "a method compiled per callback cannot be called through `dyn`. Use a concrete receiver",
                );
            }
            if (code == 80) {
                const why = mem.cutPrefix(u8, fault.reason, "E0080 ") orelse "";
                if (why.len != 0) return w.print("this cannot be evaluated: {s}", .{why});
            }
            if (code == 282) {
                return w.writeAll(
                    "the initializer does not determine the constant's type. Write `: Type` after its name",
                );
            }
            // What follows these numbers says what to write.
            if (fault.reason.len > "E0121 ".len and
                (code == 121 or code == 191 or code == 391 and !mem.eql(u8, fault.reason, "E0391 ConstantCycle")))
            {
                return w.writeAll(fault.reason["E0121 ".len..]);
            }
            return w.writeAll(if (rule(code)) |r| r.text else "this item breaks a rule of the language");
        },
        .script, .failed, .cut => return skip(w, fault),
    }
}

const Rule = struct { text: S, example: S };

/// Rules between items, by rustc's number.
fn rule(code: u16) ?Rule {
    return switch (code) {
        15 => .{
            .text = "a constant cannot call a function that is not `const`",
            .example = "fn f() {} const C: () = f();",
        },
        34 => .{
            .text = "more than one trait gives this item: name the trait",
            .example = "Calling x.f() when two traits in scope define f for x.",
        },
        46 => .{
            .text = "this impl leaves out an item that its trait requires",
            .example = "trait A { fn f(); } impl A for () {}",
        },
        49 => .{
            .text = "this method does not have the generic parameters that the trait declares",
            .example = "Declaring fn f<T>() in a trait and implementing fn f().",
        },
        50 => .{
            .text = "this method does not have the number of parameters that the trait declares",
            .example = "Declaring fn f(x: u8) in a trait and implementing fn f().",
        },
        53 => .{
            .text = "this method does not have the types that the trait declares",
            .example = "Declaring fn f(x: u8) in a trait and implementing fn f(x: bool).",
        },
        72 => .{
            .text = "this type contains itself without indirection, so it has no size",
            .example = "struct Link { next: Link }",
        },
        84 => .{ .text = "an enum without variants cannot have a `repr`", .example = "#[repr(u8)] enum Empty {}" },
        106 => .{ .text = "a lifetime is missing here", .example = "struct View { text: &str }" },
        107 => .{ .text = "the wrong number of generic arguments is given", .example = "type A = Option<u8, u8>;" },
        109 => .{ .text = "this type takes no generic arguments", .example = "type A = u8<bool>;" },
        116 => .{
            .text = "an inherent impl must be in the crate that defines the type",
            .example = "impl String { fn f() {} }",
        },
        117 => .{
            .text = "neither the trait nor the type of this impl is from this crate",
            .example = "impl std::fmt::Display for Vec<u8> {}",
        },
        118 => .{
            .text = "an inherent impl needs a struct, enum, union or trait object of this crate",
            .example = "impl [u8] {}",
        },
        119 => .{
            .text = "two impls of this trait overlap",
            .example = "trait A {} impl<T> A for T {} impl A for u8 {}",
        },
        121 => .{ .text = "`_` cannot stand for a type in a signature", .example = "fn f(x: _) {}" },
        124 => .{ .text = "this field is declared twice", .example = "struct S { x: u8, x: u8 }" },
        128 => .{
            .text = "this default uses a parameter that is declared later",
            .example = "struct Pair<T = U, U = u8>(T, U);",
        },
        131 => .{ .text = "`main` cannot have generic parameters", .example = "fn main<T>() {}" },
        185 => .{
            .text = "this method takes `self`, but the trait's does not",
            .example = "Declaring fn f() in a trait and implementing fn f(&self).",
        },
        186 => .{
            .text = "this method does not take `self`, but the trait's does",
            .example = "Declaring fn f(&self) in a trait and implementing fn f().",
        },
        191 => .{
            .text = "this trait object leaves out the value of an associated type",
            .example = "type A = dyn Iterator;",
        },
        197 => .{ .text = "an inherent impl cannot be `unsafe`", .example = "struct S; unsafe impl S {}" },
        198 => .{ .text = "a negative impl cannot be `unsafe`", .example = "unsafe impl !Send for S {}" },
        199 => .{
            .text = "this trait is safe, so its impl cannot be `unsafe`",
            .example = "trait A {} unsafe impl A for () {}",
        },
        200 => .{
            .text = "this trait is `unsafe`, so its impl must be too",
            .example = "unsafe trait A {} impl A for () {}",
        },
        201 => .{
            .text = "this impl defines the same item twice",
            .example = "Defining fn f() twice inside one trait impl.",
        },
        204 => .{
            .text = "this type cannot be `Copy`: one of its fields is not",
            .example = "#[derive(Clone, Copy)] struct S(String);",
        },
        391 => .{ .text = "this needs itself before it is known", .example = "const N: usize = N;" },
        367 => .{
            .text = "this destructor can run while compiling, but a field's cannot",
            .example = "Implementing const Drop for a wrapper around a value with a runtime destructor.",
        },
        207 => .{
            .text = "this parameter does not appear in the trait, the type or a bound of the impl",
            .example = "struct S; impl<T> S {}",
        },
        210 => .{
            .text = "this impl of a foreign trait needs a type of this crate before its parameters",
            .example = "struct Local; impl<T> From<Local> for T {}",
        },
        220 => .{
            .text = "there is no associated type with this name",
            .example = "fn f<T: Iterator<Unknown = u8>>() {}",
        },
        221 => .{
            .text = "more than one bound gives this associated type: name the trait",
            .example = "Using T::Item when T implements two traits that define Item.",
        },
        223 => .{ .text = "this associated type is ambiguous: name the trait", .example = "type A = Vec<u8>::Item;" },
        224 => .{ .text = "a trait object needs at least one trait", .example = "type A = dyn 'static;" },
        225 => .{
            .text = "a trait object can have only one trait that is not an auto trait",
            .example = "type A = dyn std::fmt::Debug + std::fmt::Display;",
        },
        226, 227 => .{
            .text = "more than one lifetime bound fits this trait object: write it",
            .example = "Leaving the object lifetime implicit when both 'a and 'b could supply it.",
        },
        228 => .{
            .text = "the lifetime of this trait object is not known here: write it",
            .example = "Omitting the lifetime of a trait object where no default applies.",
        },
        229 => .{
            .text = "an associated type cannot be bound here",
            .example = "Supplying Item = u8 as a generic argument to a struct.",
        },
        261 => .{ .text = "this lifetime is not declared", .example = "fn f(x: &'a str) {}" },
        276 => .{
            .text = "this item asks for more than the trait's",
            .example = "Adding T: Copy to an impl method when its trait accepts every T.",
        },
        277 => .{
            .text = "a trait that is required here is not implemented",
            .example = "fn copy<T: Copy>(_: T) {} copy(String::new());",
        },
        307 => .{
            .text = "this type of `self` does not lead to the type of the impl",
            .example = "struct S; impl S { fn f(self: u8) {} }",
        },
        308 => .{ .text = "this does not have the type that is expected here", .example = "let x: u8 = true;" },
        309, 310 => .{
            .text = "a type parameter may not live long enough here",
            .example = "Storing &'static T without requiring T: 'static.",
        },
        316 => .{
            .text = "this `where` clause has a `for<..>`, so its bounds cannot have their own: write all lifetimes in the first, `for<'a, 'b>`",
            .example = "for<'a> F: for<'b> Fn(&'a str, &'b str)",
        },
        321 => .{
            .text = "this auto trait cannot be implemented for this type",
            .example = "Implementing Send for a tuple of local types.",
        },
        322 => .{ .text = "this trait cannot be implemented by hand", .example = "struct S; impl Sized for S {}" },
        323 => .{
            .text = "the trait has an item with this name, but it is not a constant",
            .example = "Implementing const X when the trait declares type X.",
        },
        324 => .{
            .text = "the trait has an item with this name, but it is not a method",
            .example = "Implementing fn x() when the trait declares type x.",
        },
        326 => .{
            .text = "this constant does not have the type that the trait declares",
            .example = "Implementing const X: bool when the trait declares const X: u8.",
        },
        390 => .{ .text = "a primitive type cannot have an inherent impl here", .example = "impl u8 { fn f() {} }" },
        403 => .{ .text = "this parameter is declared twice", .example = "fn f<T, T>() {}" },
        404 => .{ .text = "this is not a trait", .example = "struct S; fn f<T: S>() {}" },
        407 => .{
            .text = "the trait has no method with this name",
            .example = "trait A {} impl A for () { fn f() {} }",
        },
        411 => .{ .text = "`Self` has no meaning here", .example = "fn f(x: Self) {}" },
        412 => .{ .text = "there is no type with this name here", .example = "fn f(x: Missing) {}" },
        437 => .{
            .text = "the trait has no type with this name",
            .example = "trait A {} impl A for () { type X = u8; }",
        },
        438 => .{
            .text = "the trait has no constant with this name",
            .example = "trait A {} impl A for () { const X: u8 = 0; }",
        },
        478 => .{
            .text = "a lifetime bound is not met here",
            .example = "Using dyn A<'a> + 'b where A<'a> requires 'a and 'b may be shorter.",
        },
        516 => .{ .text = "`typeof` is reserved and not implemented", .example = "type A = typeof(1);" },
        517 => .{ .text = "this `repr` does not fit this kind of item", .example = "#[repr(C)] fn f() {}" },
        520 => .{
            .text = "this item is not `default`, so it cannot be specialized",
            .example = "Overriding a blanket impl's method without marking it default.",
        },
        552 => .{ .text = "this `repr` is not known", .example = "#[repr(unknown)] struct S;" },
        562 => .{ .text = "`impl Trait` is not allowed here", .example = "struct S { field: impl Copy }" },
        566 => .{ .text = "these `repr` hints conflict", .example = "#[repr(u8, u16)] enum E { A }" },
        573 => .{ .text = "this is not a type", .example = "const N: u8 = 1; fn f(x: N) {}" },
        580 => .{
            .text = "`main` cannot take arguments, be `unsafe` or have another ABI",
            .example = "fn main(x: u8) {}",
        },
        587 => .{
            .text = "`packed` and `align` cannot be used together",
            .example = "#[repr(packed, align(8))] struct S(u8);",
        },
        589 => .{ .text = "this alignment is not valid", .example = "#[repr(align(3))] struct S(u8);" },
        592 => .{
            .text = "this item is defined twice for the type",
            .example = "struct S; impl S { fn f() {} } impl S { fn f() {} }",
        },
        600 => .{ .text = "this operator does not take this type", .example = "let n = -true;" },
        601 => .{ .text = "this program has no function `main`", .example = "A binary containing only fn start() {}." },
        643 => .{
            .text = "this method and the trait's differ in whether a parameter is `impl Trait`",
            .example = "Declaring fn f(x: impl Copy) and implementing fn f<T: Copy>(x: T).",
        },
        646 => .{ .text = "`main` cannot have a `where` clause", .example = "fn main() where u8: Copy {}" },
        658 => .{
            .text = "this feature is unstable and needs its `#![feature]`",
            .example = "Using an unstable feature without enabling it in the crate.",
        },
        692 => .{
            .text = "`transparent` cannot be used with another `repr`",
            .example = "#[repr(transparent, C)] struct S(u8);",
        },
        703 => .{ .text = "this ABI is not known", .example = "extern \"unknown\" fn f() {}" },
        731 => .{
            .text = "a `transparent` enum needs exactly one variant",
            .example = "#[repr(transparent)] enum E { A(u8), B }",
        },
        747 => .{
            .text = "generic arguments are in the wrong order or of the wrong kind",
            .example = "struct S<const N: usize>; type A = S<bool>;",
        },
        749 => .{
            .text = "a negative impl cannot have items",
            .example = "Defining a method inside impl !Send for S.",
        },
        751 => .{
            .text = "this trait has both a positive and a negative impl for the type",
            .example = "Giving S both impl Send and impl !Send.",
        },
        752 => .{ .text = "`main` cannot be `async`", .example = "async fn main() {}" },
        782 => .{
            .text = "a trait object is written with `dyn`",
            .example = "type A = Iterator<Item = u8>; // edition 2021",
        },
        785 => .{
            .text = "an inherent impl for a trait object needs a trait of this crate",
            .example = "impl dyn std::fmt::Debug {}",
        },
        801 => .{
            .text = "`self` cannot have a type parameter of the method as its type",
            .example = "struct S; impl S { fn f<T>(self: T) {} }",
        },
        else => null,
    };
}

test "project. inferred named constants show where to write the type" {
    var buffer: [200]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    try sentence(&w, .{ .cause = .item, .state = .wrong, .codes = &.{282}, .reason = "E0282", .at = null });
    try testing.expect(mem.find(u8, w.buffered(), "Write `: Type` after its name") != null);
}

test "project. a constant without a value is told with what its evaluation did" {
    var buffer: [200]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    try sentence(&w, .{
        .cause = .item,
        .state = .wrong,
        .codes = &.{80},
        .reason = "E0080 a division by zero",
        .at = null,
    });
    try testing.expectEqualStrings("this cannot be evaluated: a division by zero", w.buffered());
}

test "project. the error of a body is told in full where only its code is known" {
    inline for (.{ "typed", "flow" }) |step| {
        for (std.enums.values(@FieldType(check.BodyCode, step))) |code| {
            const body = @unionInit(check.BodyCode, step, code);
            if (!complete(body)) continue;
            var buffer: [400]u8 = undefined;
            var w: Io.Writer = .fixed(&buffer);
            errdefer debug.print("{t}: {s}\n", .{ code, w.buffered() });
            try sentence(&w, .{ .cause = body.cause(), .state = .wrong, .reason = "REASON", .at = null });
            try testing.expect(w.buffered().len != 0);
            for ([_]S{ "REASON", "``" }) |part| try testing.expectEqual(null, mem.find(u8, w.buffered(), part));
        }
    }
}

test "project. a failed field bound names the field and its type" {
    var buffer: [200]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    try sentence(&w, .{
        .cause = .{ .typed = .unsatisfied_bound },
        .state = .wrong,
        .reason = "",
        .at = null,
        .left = "Mute: Debug",
        .right = "Mute",
        .field = "mute",
    });
    for ([_]S{ "`mute`", "`Mute`", "Debug" }) |part| try testing.expect(mem.indexOf(u8, w.buffered(), part) != null);
}

test "project. a bound that does not hold is told with the one that it comes down to" {
    for ([_][3]S{
        .{ "E: From<u64>", "E: IntFrom<u64>", "`E: From<u64>` does not hold, because `E: IntFrom<u64>` does not" },
        .{ "E: From<u64>", "E: From<u64>", "`E: From<u64>` does not hold" },
        .{ "E: From<u64>", "", "`E: From<u64>` does not hold" },
        .{ "", "[u8]", "`[u8]` does not implement a trait that is required here" },
        .{ "", "", "a trait that is required here is not implemented" },
    }) |row| {
        var buffer: [200]u8 = undefined;
        var w: Io.Writer = .fixed(&buffer);
        try sentence(&w, .{
            .cause = .{ .typed = .unsatisfied_bound },
            .state = .wrong,
            .reason = "",
            .at = null,
            .left = row[0],
            .right = row[1],
        });
        try testing.expectEqualStrings(row[2], w.buffered());
    }
}

test "project. of one fault that a macro makes several times the same one is shown in every order" {
    const types = [_]S{ "&Map<(T1, T2)>", "&Map<(T1,)>", "&Map<(T1, T2, T3)>", "&Map<(T0,)>" };
    var faults: [types.len]check.Fault = undefined;
    for (&faults, types) |*f, left| {
        f.* = .{ .cause = .{ .typed = .no_method }, .state = .wrong, .reason = "no_method", .at = null, .left = left };
    }
    for (0..types.len) |turn| {
        var lines: [types.len]Line = undefined;
        for (&lines, 0..) |*line, i| {
            line.* = .{ .fault = &faults[(i + turn) % types.len], .file = "a.rs", .spot = null };
        }
        const shown = try sorted(&lines);
        try testing.expectEqual(1, shown.len);
        try testing.expectEqualStrings("&Map<(T0,)>", shown[0].fault.left);
    }
}

test "project. a head borrow names the temporary and gives the binding" {
    var buffer: [200]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    try sentence(&w, .{
        .cause = .{ .flow = .head_temporary },
        .state = .wrong,
        .reason = "",
        .at = null,
        .left = "m.lock()",
    });
    try testing.expectEqualStrings(
        "this keeps `m.lock()` for every arm: name it with `let`. Write `let guard = m.lock();` and use `guard` here",
        w.buffered(),
    );
}

test "project. a move through a look parameter names it and explains how to keep it" {
    var buffer: [200]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    var f: check.Fault = .{ .cause = .{ .flow = .borrowed_content }, .state = .wrong, .reason = "", .at = null };
    try sentence(&w, f);
    try testing.expectEqualStrings("a value cannot be moved out of a borrow", w.buffered());
    w = .fixed(&buffer);
    f.cause = .{ .flow = .moved };
    try sentence(&w, f);
    try testing.expectEqualStrings("this value was moved before", w.buffered());
    w = .fixed(&buffer);
    f.cause = .{ .flow = .borrowed_content };
    f.through = "row";
    f.look_param = true;
    try sentence(&w, f);
    try testing.expectEqualStrings(
        "`row` only looks at the value: write `move row: T` in the signature, or `.clone()`",
        w.buffered(),
    );
    w = .fixed(&buffer);
    f.cause = .{ .flow = .moved };
    try sentence(&w, f);
    try testing.expectEqualStrings("`row` was moved before", w.buffered());
}

test "project. arithmetic that does not fit names the operation and the forms that say what should happen" {
    var buffer: [300]u8 = undefined;
    for ([_]struct { check.Fault, S }{
        .{
            .{
                .cause = .{ .flow = .arithmetic_may_overflow },
                .state = .wrong,
                .reason = "",
                .at = null,
                .operation = .add,
            },
            "this `+` may overflow, which is a panic, and this function must not panic: write `checked_add`, `wrapping_add` or `saturating_add`, use a wider type, or check the operands first",
        },
        .{
            .{
                .cause = .{ .flow = .arithmetic_always_overflows },
                .state = .wrong,
                .reason = "",
                .at = null,
                .operation = .shl,
            },
            "this `<<` always overflows, which is a panic: write `checked_shl` or `wrapping_shl`, or correct the operands",
        },
    }) |row| {
        var w: Io.Writer = .fixed(&buffer);
        try sentence(&w, row[0]);
        try testing.expectEqualStrings(row[1], w.buffered());
    }
}

test "project one overlap names both impls across crates" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var front: @import("../rust/session.zig").Session = try .init(a, &.{});
    const dep = try front.add(.{
        .symbols = front.symbols,
        .id = @fromBackingInt(0),
        .name = "dep",
        .file = "dep.bl",
        .read = noOther,
        .edition = .blaze,
        .source = "#[lang=\"sized\"] pub trait Sized {}\npub trait Rank {}\nimpl<T> Rank for T {}",
    });
    const app = try front.add(.{
        .symbols = front.symbols,
        .id = @fromBackingInt(1),
        .name = "app",
        .file = "app.bl",
        .read = noOther,
        .edition = .blaze,
        .deps = &.{.{ .name = "dep", .crate = dep }},
        .source = "struct Score;\nimpl dep::Rank for Score {}",
    });
    var db = try front.queries(1);
    const report = try check.program(a, t.allocator, &db, &.{.{ .crate = app }}, .{}, null, .flow, null);
    var rows: Rows = .{ .a = a };
    var out = Io.Writer.Allocating.init(a);
    try writeRows(a, &out.writer, ".", "app", report, &rows);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(1, rows.items.items.len);
    const row = rows.items.items[0];
    try t.expectEqualStrings("E0119", row.code);
    try t.expectEqualStrings("app.bl", row.file);
    try t.expectEqual(2, row.line);
    try t.expect(mem.find(u8, row.message, "other impl at dep.bl:3") != null);
    try t.expect(mem.find(u8, out.written(), row.message) != null);
}

/// The rows of a crate whose root is `source`. `read` gives its other files.
fn expectRows(
    edition: @FieldType(names.Options, "edition"),
    read: fn (A, S) anyerror!S,
    source: S,
    expected: []const struct { file: ?S = null, line: usize, code: S, says: []const S = &.{} },
) !void {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var front: @import("../rust/session.zig").Session = try .init(a, &.{});
    const file: S = if (edition.isBlaze()) "src/lib.bl" else "src/lib.rs";
    const app = try front.add(.{
        .symbols = front.symbols,
        .id = @fromBackingInt(0),
        .name = "app",
        .file = file,
        .read = read,
        .edition = edition,
        .source = source,
    });
    var db = try front.queries(1);
    const report = try check.program(a, t.allocator, &db, &.{.{ .crate = app }}, .{}, null, .flow, null);
    var rows: Rows = .{ .a = a };
    var out = Io.Writer.Allocating.init(a);
    try writeRows(a, &out.writer, ".", "app", report, &rows);
    errdefer debug.print("{s}", .{out.written()});
    try t.expectEqual(1, report.status());
    try t.expectEqual(expected.len, rows.items.items.len);
    for (expected, rows.items.items) |want, row| {
        try t.expectEqualStrings(want.code, row.code);
        try t.expect(mem.endsWith(u8, row.file, want.file orelse file));
        try t.expectEqual(want.line, row.line);
        for (want.says) |words| try t.expect(mem.find(u8, row.message, words) != null);
    }
}

fn noOther(_: A, _: S) !S {
    return error.FileNotFound;
}

test "project a literal panic keeps its message in a constant that calls the function" {
    const message = "the literal constructor panicked with expected a relative path";
    try expectRows(.blaze2027, noOther,
        \\#[lang="sized"] trait Sized {}
        \\#[lang="copy"] trait Copy {}
        \\#[lang="drop"] trait Drop {}
        \\#[lang="panic_display"] #[rustc_do_not_const_check] const fn fail<T>(_: &T)->! {loop{}}
        \\type Path()
        \\impl Path { #[blaze::literal] const fn parse(_: &'static str)->Self { fail(&"expected a relative path") } }
        \\const fn bad() -> Path { "/etc" }
        \\const ROOT: Path = bad();
    , &.{
        .{ .line = 7, .code = "E0080", .says = &.{message} },
        .{ .line = 8, .code = "E0080", .says = &.{message ++ ", while evaluating `bad`"} },
    });
}

test "project a wrong field of a literal is reported at the field" {
    try expectRows(.rust2021, noOther,
        \\#![feature(no_core, lang_items)]
        \\#![no_core]
        \\#[lang = "sized"] pub trait Sized {}
        \\pub struct P { pub x: u32, pub y: u32 }
        \\pub fn unknown() -> P {
        \\    P {
        \\        x: 1,
        \\        z: 2,
        \\        y: 3,
        \\    }
        \\}
        \\pub fn twice(x: u32) -> P {
        \\    P {
        \\        x: 1,
        \\        y:
        \\            2,
        \\        x,
        \\    }
        \\}
    , &.{ .{ .line = 8, .code = "E0560" }, .{ .line = 17, .code = "E0062" } });
}

test "project a bound where none can stand is reported at the bound" {
    const value = "a trait object gives an associated type a value: `X = T`, not a bound";
    try expectRows(.rust2021, noOther,
        \\#![feature(no_core, lang_items)]
        \\#![no_core]
        \\#[lang = "sized"] pub trait Sized {}
        \\pub trait I { type X; }
        \\pub trait L<'a> {}
        \\pub fn object(
        \\    _: &dyn I<X = u8>,
        \\    _: &dyn I<
        \\        X: 'static>,
        \\) {}
        \\pub fn binder<T>() where
        \\    for<'a> T: L<'a> +
        \\        for<'b> L<'b> {}
        \\macro_rules! shown { () => { &'static dyn I<X: 'static> } }
        \\
        \\pub type Shown = shown!();
    , &.{
        .{ .line = 9, .code = "E0191", .says = &.{value} },
        .{ .line = 13, .code = "E0316", .says = &.{"write all lifetimes in the first, `for<'a, 'b>`"} },
        .{ .line = 16, .code = "E0191", .says = &.{value} },
    });
}

test "project a second definition is reported at its own place, and names the first" {
    const inner = struct {
        fn read(_: A, path: S) !S {
            if (!mem.endsWith(u8, path, "inner.rs")) return error.FileNotFound;
            return "pub fn twice() {}\n\npub struct Other;\n\npub fn twice() {}\npub struct Other();\n";
        }
    };
    // `Other` is a type and a constructor both times: one line for each place.
    try expectRows(
        .rust2021,
        inner.read,
        "#![feature(no_core, lang_items)]\n#![no_core]\n#[lang = \"sized\"] pub trait Sized {}\nmod inner;\n",
        &.{
            .{ .file = "inner.rs", .line = 5, .code = "E0428", .says = &.{ "first defined at", "inner.rs:1" } },
            .{ .file = "inner.rs", .line = 6, .code = "E0428", .says = &.{ "first defined at", "inner.rs:3" } },
        },
    );
}

test "project rows share the report's deduplication and code selection" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{ .a = arena.allocator() };
    var out = Io.Writer.Allocating.init(rows.a);
    const f: check.Fault = .{
        .cause = .{ .flow = .borrowed_content },
        .state = .wrong,
        .reason = "",
        .at = null,
        .certain = true,
        .codes = &.{507},
    };
    try writeRows(rows.a, &out.writer, ".", "demo", .{ .faults = &.{ f, f } }, &rows);
    try t.expectEqual(1, rows.items.items.len);
    const row = rows.items.items[0];
    try t.expectEqualStrings("demo", row.crate);
    try t.expectEqualStrings("E0507", row.code);
    try t.expect(row.message.len > 0 and mem.indexOf(u8, out.written(), row.message) != null);
}

const Example = struct {
    code: u16,
    cause: check.Cause,
    source: S,
    reason: S = "",
    left: S = "",
};

fn typed(code: typed_tree.Code, source: S) Example {
    return .{ .code = @backingInt(code), .cause = .{ .typed = code }, .source = source };
}

fn flow(code: @import("../rust/flow/fault.zig").Code, source: S) Example {
    return .{ .code = @backingInt(code), .cause = .{ .flow = code }, .source = source };
}

fn named(code: u16, cause: check.Cause, reason: S, source: S) Example {
    return .{ .code = code, .cause = cause, .reason = reason, .source = source };
}

// Choose one representative when several causes share a number.
const examples = [_]Example{
    named(80, .item, "E0080 a division by zero", "const N: u8 = 1 / 0;"),
    named(401, .{ .names = .outer_parameter }, "T", "fn f<T>() { fn g(_: T) {} }"),
    named(767, .{ .names = .outer_label }, "'a", "'a: loop { let f = || break 'a; }"),
    named(434, .{ .names = .outer_local }, "x", "fn f(x: u8) { fn g() -> u8 { x } }"),
    named(435, .{ .names = .constant_local }, "n", "let n = 3; let a = [0; n];"),
    named(530, .{ .names = .shadowed }, "X", "static X: u8 = 0; fn f(X: u8) {}"),
    named(577, .{ .names = .no_module }, "S", "struct S; pub(in crate::S) fn f() {}"),
    named(742, .{ .names = .unrelated_module }, "a", "mod a {} mod b { pub(in crate::a) fn f() {} }"),
    named(770, .{ .names = .dependent_parameter }, "T", "struct A<T, const N: T>;"),
    named(449, .{ .names = .needless_visibility }, "", "trait A { pub fn f(); }"),
    named(783, .{ .names = .dotted_range }, "", "match n { 0...3 => true, _ => false }"),
    named(539, .{ .names = .malformed_attribute }, "inline", "#[inline = 1] fn f() {}"),
    named(565, .{ .names = .attribute_arguments }, "inline", "#[inline(sometimes)] fn f() {}"),
    named(805, .{ .names = .attribute_count }, "align", "#[repr(align(2, 4))] struct S;"),
    named(538, .{ .names = .attribute_twice }, "deprecated", "#[deprecated(note = \"a\", note = \"b\")] fn f() {}"),
    named(
        452,
        .{ .names = .attribute_reason },
        "allow",
        "#[allow(dead_code, reason = \"unused\", unused_imports)] mod m {}",
    ),
    named(542, .{ .names = .attribute_since }, "stable", "#[stable(feature = \"a\")] fn f() {}"),
    named(546, .{ .names = .attribute_feature }, "stable", "#[stable(since = \"1.0.0\")] fn f() {}"),
    named(659, .{ .names = .ambiguous }, "X", "Using X after two glob imports that each provide X."),
    named(583, .{ .names = .missing_file }, "a", "Writing mod a; without a.rs or a/mod.rs."),
    named(425, .{ .names = .unresolved_path }, "x", "fn f() -> u8 { x }"),
    named(432, .{ .names = .unresolved_import }, "crate::missing", "use crate::missing;"),
    named(433, .{ .names = .unresolved_path }, "missing", "fn f() { missing::g(); }"),
    named(463, .{ .names = .unresolved_import }, "missing", "extern crate missing;"),
    named(405, .{ .names = .unresolved_path }, "Missing", "fn f<T: Missing>() {}"),
    named(408, .{ .names = .unresolved_path }, "x", "match option { Some(x) | None => x }"),
    named(423, .{ .names = .unresolved_path }, "S", "struct S { x: u8 } let s = S;"),
    named(424, .{ .names = .unresolved_path }, "self", "fn f() { drop(self); }"),
    named(426, .{ .names = .unresolved_path }, "'outer", "loop { break 'outer; }"),
    named(531, .{ .names = .unresolved_path }, "Missing", "if let Missing(x) = value {}"),
    named(532, .{ .names = .unresolved_path }, "S", "struct S; let S(x) = value;"),
    named(574, .{ .names = .unresolved_path }, "Missing", "let x = Missing { field: 0 };"),
    named(576, .{ .names = .unresolved_path }, "Item", "trait A {} type X<T> = <T as A>::Item;"),
    named(130, .{ .names = .parameter_pattern }, "", "extern \"C\" { fn f((a, b): (u8, u8)); }"),
    named(561, .{ .names = .parameter_pattern }, "", "type F = fn((a, b): (u8, u8));"),
    named(642, .{ .names = .parameter_pattern }, "", "trait A { fn f((a, b): (u8, u8)); }"),
    named(262, .{ .names = .lifetime_name }, "'static", "fn f<'static>() {}"),
    named(637, .{ .names = .lifetime_name }, "'_", "fn f<'_>() {}"),
    named(364, .{ .names = .private }, "inner::f", "mod inner { pub(crate) fn f() {} } pub use inner::f;"),
    named(365, .{ .names = .private }, "inner", "mod inner {} pub use inner as api;"),
    named(415, .{ .names = .duplicate }, "x", "fn f(x: u8, x: u8) {}"),
    named(416, .{ .names = .duplicate }, "x", "let (x, x) = (1, 2);"),
    named(252, .{ .names = .duplicate }, "Result", "use std::io::Result; use std::fmt::Result;"),
    named(254, .{ .names = .duplicate }, "core", "extern crate core; extern crate core;"),
    named(255, .{ .names = .duplicate }, "Vec", "use std::vec::Vec; struct Vec;"),
    named(259, .{ .names = .duplicate }, "core", "struct core; extern crate core;"),
    named(260, .{ .names = .duplicate }, "core", "extern crate core; struct core;"),
    named(496, .{ .names = .duplicate }, "'a", "fn f<'a, T: for<'a> Fn(&'a u8)>() {}"),
    named(521, .{ .flow = .lifetime }, "", "Saving a reference supplied to a closure in a vector outside it."),
    named(621, .{ .flow = .lifetime }, "", "fn f<'a>(s: &str) -> &'a str { s }"),
    named(
        700,
        .{ .flow = .lifetime },
        "",
        "Returning an opaque type that captures a lifetime absent from its bounds in Rust 2021.",
    ),
    named(428, .{ .names = .duplicate }, "f", "fn f() {} fn f() {}"),
    typed(.argument_count, "fn f(x: u8) {} f();"),
    typed(.closure_argument_count, "let f = |x: u8| x; f();"),
    typed(.variadic_argument_count, "Calling printf() without its format string."),
    typed(.unpromoted_variadic, "Passing 1u8 to a C variadic argument without widening it."),
    typed(.not_a_struct_field, "struct S {} S { x: 0 };"),
    .{ .code = 38, .cause = .{ .typed = .no_object }, .left = "A", .source = "trait A: Sized {} type T = dyn A;" },
    typed(.endless_goal, "Proving T: A requires Vec<T>: A, which requires Vec<Vec<T>>: A."),
    typed(.endless_deref, "Looking up a method on a type whose Deref target is itself."),
    .{
        .code = 161,
        .cause = .{ .typed = .unsized_move },
        .left = "str",
        .source = "fn f(s: Box<str>) { let text = *s; }",
    },
    typed(.projection_mismatch, "Passing an iterator over u8 where Iterator<Item = bool> is required."),
    typed(.type_annotations_needed, "let items = Vec::new();"),
    typed(.undecided_bound, "let chars = \"abc\".chars().collect();"),
    typed(.undecided_projection, "let mut n = 1u32; n = n + 2u8.into();"),
    typed(.undecided_self, "let value = Default::default();"),
    typed(.call_inputs, "Passing fn(u8) where Fn(bool) is required."),
    typed(.call_arity, "Passing || 0 where Fn(u8) -> u8 is required."),
    typed(.closure_kind, "Passing move || drop(s) for a String s where Fn is required."),
    typed(.closure_in_itself, "Passing a closure as its own argument."),
    typed(.missing_else, "let n: u8 = if ready { 1 };"),
    typed(.missing_return_value, "fn f() -> u8 { return; }"),
    typed(.return_outside_function, "const N: u8 = return 1;"),
    typed(.tail_call_operand, "fn f() -> u8 { become 1 }"),
    typed(.yield_outside_walk, "fn f() { yield 1; }"),
    typed(.unordered_range, "match b { false..=true => 1 }"),
    typed(.object_return, "fn f() -> dyn std::fmt::Debug { 1 }"),
    typed(.cast_to_bool, "1u8 as bool"),
    typed(.cast_to_char, "65u32 as char"),
    typed(.non_primitive_cast, "1u8 as String"),
    typed(.invalid_cast, "true as f32"),
    typed(.no_field, "struct S; let x = S.missing;"),
    typed(.no_method, "true.missing()"),
    typed(.not_callable, "let f = 1; f();"),
    typed(.not_dereferencable, "*42u8"),
    typed(.not_indexable, "true[0]"),
    typed(.private, "Reading s.x outside the module that declares private field x."),
    typed(.private_item, "Calling S::f() outside the module that defines private method f."),
    typed(.private_type, "mod m { struct Hidden; pub fn f(_: Hidden) {} } fn g() { let _ = m::f; }"),
    typed(.private_member, "Constructing S { x: 1 } outside the module that owns private field x."),
    typed(.private_constructor, "mod m { pub struct S(u8); } fn f() { m::S(1); }"),
    typed(.non_exhaustive, "match b { true => 1 }"),
    typed(.refutable, "let Some(n) = option;"),
    typed(.duplicate_field, "S { x: 1, x: 2 }"),
    typed(.missing_field, "struct S { x: u8 } S {};"),
    typed(.array_pattern_length, "let [a, b] = [1];"),
    typed(.array_pattern_minimum, "let [a, b, ..] = [1];"),
    typed(.array_pattern_open, "fn f<const N: usize>(a: [u8; N]) { let [x, ..] = a; }"),
    typed(.expected_sequence, "let [x] = 1;"),
    typed(.open_constant, "Matching against T::N where T is a type parameter."),
    typed(.thin_to_wide, "p as *const [u8] where p has type *const u8."),
    typed(.added_auto_trait, "Casting *const dyn A to *const (dyn A + Send)."),
    typed(.invalid_operand, "true + false"),
    typed(.assigned_operand, "let mut b = true; b += false;"),
    typed(.naked_body, "#[unsafe(naked)] extern \"C\" fn f() {}"),
    typed(.naked_attribute, "Marking a naked function #[inline(always)]."),
    typed(.invalid_place, "1 = 2;"),
    typed(.invalid_raw_place, "let p = &raw const 1;"),
    typed(.invalid_changed_place, "1 += 2;"),
    typed(.needs_unsafe, "fn read(p: *const u8) -> u8 { *p }"),
    typed(.named_destructor, "fn f<T: Drop>(mut x: T) { x.drop(); }"),
    .{
        .code = 60019,
        .cause = .{ .typed = .end_error },
        .left = "CloseError",
        .source = "fn save() { let f = open(); }",
    },
    .{
        .code = 60020,
        .cause = .{ .typed = .fallible_static },
        .left = "CloseError",
        .source = "static FILE: Handle = Handle;",
    },
    typed(.thread_local_in_constant, "Reading a thread-local static in a const initializer."),
    flow(.uninitialized, "let x: u8; let y = x;"),
    flow(.moved, "let s = String::new(); drop(s); drop(s);"),
    flow(.constant_drop, "const C: () = { let s = String::new(); };"),
    flow(.kept_cell, "const C: &Cell<u8> = &Cell::new(0);"),
    flow(.kept_mut, "const C: &mut u8 = &mut 1;"),
    flow(.immutable, "let x = 0; x = 1;"),
    flow(.double_mut, "let pair = (&mut x, &mut x);"),
    flow(.conflict, "let pair = (&x, &mut x);"),
    flow(.capture_after, "let r = &x; let f = || x += 1; use_ref(r);"),
    flow(.before_capture, "let mut f = || x += 1; use_ref(&x); f();"),
    flow(.captured_twice, "let pair = (|| x += 1, || x += 2);"),
    flow(.borrowed_use, "let r = &mut x; let y = x; *r += 1;"),
    flow(.borrowed_move, "let r = &s; drop(s); use_ref(r); // s is a String"),
    flow(.borrowed_assign, "let r = &x; x = 1; use_ref(r);"),
    flow(.borrowed_content, "fn take(s: &String) -> String { *s }"),
    flow(.indexed_move, "fn take(a: [String; 2]) -> String { a[0] }"),
    flow(.destructor_move, "Moving a String field out of a struct that implements Drop."),
    flow(.tested, "Assigning to the matched value in a match guard."),
    flow(.captured_escape, "fn f(x: i32) -> impl Fn() -> i32 { || x }"),
    flow(.escape, "fn f() -> &'static u8 { let x = 1; &x }"),
    flow(.unending, "Dropping Node<T> requires dropping Node<Vec<T>> and so on."),
    flow(.readonly, "fn f(x: &u8) { *x = 1; }"),
    flow(.borrow_mut, "let x = 0; let r = &mut x;"),
    flow(.dangling, "let r; { let x = 1; r = &x; } use_ref(r);"),
    flow(.suspended_borrow, "let _walk = gen { let x = 1; let r = &x; yield 1; use_ref(r); };"),
    flow(.temporary, "let s = String::new().as_str(); use_ref(s);"),
    flow(.destroyed, "Returning a borrow of a field that the owner's destructor still needs."),
    flow(.thread_borrow, "Returning a static reference to a thread-local variable."),
    flow(.sizes_differ, "std::mem::transmute::<u8, u16>(0)"),
    flow(.unaligned, "Taking &s.x when x is a u32 in a #[repr(packed)] struct."),
    flow(.unproved_lifetime, "A borrow that goes through a type whose lifetimes the compiler does not see."),
    flow(
        .unproved_loan,
        "A change to a value while a type whose lifetimes the compiler does not see may still borrow it.",
    ),
    flow(.endless, "async fn f() { f().await }"),
};

pub fn explain(w: *Io.Writer, code: u16) Io.Writer.Error!bool {
    if (rule(code)) |r| {
        try w.print("E{d:0>4}: {s}\nExample: {s}\n", .{ code, r.text, r.example });
        return true;
    }
    for (examples) |e| {
        if (code != e.code) continue;
        try w.print("E{d:0>4}: ", .{code});
        try sentence(w, .{
            .cause = e.cause,
            .state = .wrong,
            .codes = &.{code},
            .reason = e.reason,
            .left = e.left,
            .at = null,
        });
        try w.print("\nExample: {s}\n", .{e.source});
        return true;
    }
    return false;
}

test "project. explain uses each numbered example once and renders its cause" {
    const t = testing;
    var buf: [512]u8 = undefined;
    for (examples, 0..) |e, i| {
        try t.expect(rule(e.code) == null);
        for (examples[0..i]) |earlier| try t.expect(earlier.code != e.code);
        var w: Io.Writer = .fixed(&buf);
        try t.expect(try explain(&w, e.code));
        try t.expect(w.buffered().len > e.source.len);
    }
    var w: Io.Writer = .fixed(&buf);
    try t.expect(try explain(&w, 382));
    try t.expectEqualStrings(
        "E0382: this value was moved before\nExample: let s = String::new(); drop(s); drop(s);\n",
        w.buffered(),
    );
}
