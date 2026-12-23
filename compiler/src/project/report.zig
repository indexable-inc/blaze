//! Diagnostics for people, in rustc's layout: what is wrong first, then what was not checked and why.
const std = @import("std");
const Rows = @import("rows.zig").Rows;
const check = @import("../rust/check.zig");
const names = @import("../rust/names/crate.zig");
const files = @import("files.zig");
const paths = @import("../rust/paths.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;

const Line = struct {
    fault: *const check.Fault,
    /// As it is shown.
    file: S,
    spot: ?names.Spot,

    /// Which cause it is, and where.
    fn order(x: Line, y: Line) std.math.Order {
        const file = std.mem.order(u8, x.file, y.file);
        if (file != .eq) return file;
        const place = std.math.order(if (x.spot) |s| s.offset else 0, if (y.spot) |s| s.offset else 0);
        if (place != .eq) return place;
        const cause = std.math.order(@backingInt(std.meta.activeTag(x.fault.cause)), @backingInt(std.meta.activeTag(y.fault.cause)));
        return if (cause != .eq) cause else std.mem.order(u8, x.fault.reason, y.fault.reason);
    }

    /// Of several that are the same the first is shown, so nothing that is shown may depend on which was found first.
    fn before(_: void, x: Line, y: Line) bool {
        const first = x.order(y);
        if (first != .eq) return first == .lt;
        for ([_][2]S{ .{ x.fault.left, y.fault.left }, .{ x.fault.right, y.fault.right } }) |two| {
            // The shortest type says it best.
            if (two[0].len != two[1].len) return two[0].len < two[1].len;
            const text = std.mem.order(u8, two[0], two[1]);
            if (text != .eq) return text == .lt;
        }
        const codes = std.mem.order(u16, x.fault.codes, y.fault.codes);
        if (codes != .eq) return codes == .lt;
        const a = x.spot orelse return false;
        const b = y.spot orelse return false;
        return if (a.len != b.len) a.len < b.len else !a.expanded and b.expanded;
    }

    /// The same source can be built twice, as a dependency and for a build script, and a macro can make one fault often.
    fn same(x: Line, y: Line) bool {
        return x.order(y) == .eq;
    }
};

/// Counted from one.
pub const Where = struct { file: S, line: usize };

/// Of every fault that is a cause of its own.
pub fn places(a: A, r: check.Report) ![]const Where {
    var out: std.ArrayList(Where) = .empty;
    for (r.faults) |f| {
        if (f.cause == .cut) continue;
        const at = f.at orelse continue;
        const spot = try at.crate.find(at.place, at.token);
        try out.append(a, if (spot) |s| .{ .file = s.file, .line = s.line() } else .{ .file = at.crate.options.file, .line = 1 });
    }
    return out.items;
}

const Lines = struct { wrong: []Line, open: []Line, cut: usize };

fn collect(a: A, dir: S, r: check.Report) !Lines {
    var errors: std.ArrayList(Line) = .empty;
    var skipped: std.ArrayList(Line) = .empty;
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
fn diagnosticCode(f: check.Fault) ?u16 {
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
    if (!std.mem.eql(u8, old.file, new.file) or
        !std.meta.eql(old.fault.cause, new.fault.cause) or
        !std.mem.eql(u8, old.fault.reason, new.fault.reason)) return false;
    const spot = old.spot orelse return new.spot == null;
    const now = new.spot orelse return false;
    var offset: usize = spot.offset;
    var width_: usize = 0;
    for (edits) |e| {
        if (!std.mem.eql(u8, spot.file, e.file) or e.start > spot.offset) continue;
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
    var arena = std.heap.ArenaAllocator.init(@import("../fast/general.zig").general);
    defer arena.deinit();
    const scratch = arena.allocator();
    fix.scope = crate.options.name;
    const result = @import("recheck.zig").run(scratch, target.fault.*, fix.edits, db) catch |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        fix.outcome = .incomplete;
        fix.first = @errorName(err);
        return;
    };
    fix.scope = try std.fmt.allocPrint(a, "{s}, {d}/{d} bodies checked", .{ crate.options.name, result.checked, result.bodies });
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
            if (diagnosticCode(old.fault.*)) |code| try gone.writer.print("E{d:0>4}", .{code}) else try gone.writer.writeAll(old.fault.reason);
        }
    }
    fix.removed = gone.written();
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
    else if (fix.first.len != 0) .then else .checks;
}

pub fn writeRows(a: A, w: *Io.Writer, dir: S, name: S, r: check.Report, rows: ?*Rows) !void {
    return diagnose(a, w, dir, name, r, rows, null);
}

pub fn diagnose(a: A, w: *Io.Writer, dir: S, name: S, r: check.Report, rows: ?*Rows, db: ?*const Database) !void {
    var local: Rows = .{ .a = a, .count_only = true };
    const budget = rows orelse &local;
    const lines = try collect(a, dir, r);
    const wrong = lines.wrong;
    const open = lines.open;
    const cut = lines.cut;
    var label: usize = 0;
    var previous: ?Line = null;
    for (wrong) |*line| {
        const spot = line.spot orelse continue;
        if (spot.expanded) continue;
        if (previous) |p| {
            if (!std.mem.eql(u8, p.file, line.file) or p.spot.?.line() != spot.line()) label = 0;
        }
        previous = line.*;
        const f = line.fault.*;
        const written = if (f.wrapper != .none) try spot.text.read(a, files.again) else null;
        const proposals = if (f.fixes.len != 0) f.fixes else if (f.wrapper != .none)
            try @import("wrappers.zig").propose(a, f, written.?)
        else
            try @import("import_fixes.zig").propose(a, f);
        if (proposals.len == 0) continue;
        const source = written orelse try spot.text.read(a, files.again);
        const fixes = try a.dupe(check.Fix, proposals);
        for (fixes) |*fix| {
            fix.label = try letter(a, label);
            label += 1;
            const edits = try a.dupe(check.Edit, fix.edits);
            for (edits) |*edit| {
                if (std.mem.eql(u8, edit.file, spot.file)) edit.original = source;
            }
            fix.edits = edits;
            if (try budget.reserveTrial(spot.file)) try attempt(a, dir, wrong, line, fix, db);
            for (edits) |*edit| edit.file = try paths.shown(a, dir, edit.file);
        }
        const annotated = try a.create(check.Fault);
        annotated.* = f;
        annotated.fixes = fixes;
        line.fault = annotated;
    }
    if (rows) |result| {
        for ([_][]Line{ wrong, open }) |group| for (group) |line| {
            const f = line.fault.*;
            var buf: [5]u8 = undefined;
            const code = if (diagnosticCode(f)) |n| try std.fmt.bufPrint(&buf, "E{d:0>4}", .{n}) else if (f.certain) "error" else "incomplete";
            var message = Io.Writer.Allocating.init(a);
            if (!result.count_only) {
                if (f.certain) try sentence(&message.writer, f) else try skip(&message.writer, f);
                try requiredAt(a, &message.writer, dir, f);
            }
            try result.add(.{
                .crate = if (f.at) |at| at.crate.options.name else name,
                .file = line.file,
                .line = if (line.spot) |spot| spot.line() else 1,
                .code = code,
                .message = message.written(),
                .fixes = f.fixes,
            });
        };
    }
    for (wrong) |line| {
        try w.writeAll("error");
        if (diagnosticCode(line.fault.*)) |n| try w.print("[E{d:0>4}]", .{n});
        try w.writeAll(": ");
        try sentence(w, line.fault.*);
        try requiredAt(a, w, dir, line.fault.*);
        try w.writeByte('\n');
        try show(a, w, line, line.fault.*);
        if (line.fault.fixes.len != 0) try remedies(w, line.file, if (line.spot) |s| s.line() else 1, line.fault.fixes);
    }
    for (open) |line| {
        try w.writeAll("not checked: ");
        try skip(w, line.fault.*);
        try requiredAt(a, w, dir, line.fault.*);
        try w.writeByte('\n');
        try show(a, w, line, null);
    }
    if (wrong.len != 0) {
        try w.print("error: could not compile `{s}` due to {d} error{s}\n", .{ name, wrong.len, if (wrong.len == 1) "" else "s" });
        if (r.checked < r.bodies) try w.print("{d} of {d} bodies were checked in full\n", .{ r.checked, r.bodies });
    } else if (r.status() != 0) {
        try w.print("`{s}` is not checked in full: {d} of {d} bodies were, and {d} place{s} above stopped the rest", .{ name, r.checked, r.bodies, open.len, if (open.len == 1) "" else "s" });
        if (cut != 0) try w.print(" ({d} definitions use something that was refused)", .{cut});
        try w.writeByte('\n');
    }
}

fn letter(a: A, index: usize) !S {
    if (index < 26) return a.dupe(u8, &.{@as(u8, @intCast('a' + index))});
    return std.fmt.allocPrint(a, "a{d}", .{index + 1});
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
            if (accept == null and (fix.outcome == .checks or fix.outcome == .then)) accept = fix.label;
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
    var all: std.ArrayList(Line) = .empty;
    for (r.faults) |*f| {
        if (f.cause == .cut) continue;
        const spot = if (f.at) |at| try at.crate.find(at.place, at.token) else null;
        const file = if (spot) |s| s.file else if (f.at) |at| at.crate.options.file else "";
        try all.append(a, .{ .fault = f, .spot = spot, .file = try paths.shown(a, dir, file) });
    }
    for (try sorted(all.items)) |line| {
        try w.print("{s}:{d}: ", .{ line.file, if (line.spot) |s| s.line() else 1 });
        if (line.fault.certain) try sentence(w, line.fault.*) else {
            try w.writeAll("not checked: ");
            try skip(w, line.fault.*);
        }
        try requiredAt(a, w, dir, line.fault.*);
        try w.writeByte('\n');
    }
}

fn requiredAt(a: A, w: *Io.Writer, dir: S, f: check.Fault) !void {
    const at = f.implied_by orelse return;
    if (try at.crate.find(at.place, at.token)) |spot| {
        try w.print(" (bound declared at {s}:{d})", .{ try paths.shown(a, dir, spot.file), spot.line() });
    } else {
        try w.print(" (bound declared in {s})", .{try paths.shown(a, dir, at.crate.options.file)});
    }
}

/// What was checked only as far as anyone can without these. Once for the whole answer.
pub fn without(w: *Io.Writer, lacks: []const names.Lack) !void {
    if (lacks.len == 0) return;
    try w.writeAll("checked without");
    for (lacks, 0..) |lack, i| try w.print("{s} {s} (for `{s}`)", .{ if (i == 0) "" else ",", lack.library, lack.crate });
    try w.print(": not on this machine, so {s} link lines are not known, and no program can be built\n", .{if (lacks.len == 1) "its version and" else "their versions and"});
}

fn sorted(lines: []Line) ![]Line {
    std.mem.sortUnstable(Line, lines, {}, Line.before);
    var n: usize = 0;
    for (lines) |line| {
        if (n != 0 and lines[n - 1].same(line)) continue;
        lines[n] = line;
        n += 1;
    }
    return lines[0..n];
}

fn show(a: A, w: *Io.Writer, line: Line, label: ?check.Fault) !void {
    const file = line.file;
    const spot = line.spot orelse return w.print(" --> {s}\n\n", .{file});
    const number = spot.line();
    const start = spot.text.lines[number - 1];
    const rest = (try spot.text.read(a, files.again))[start..];
    const text = std.mem.trimEnd(u8, rest[0 .. std.mem.indexOfScalar(u8, rest, '\n') orelse rest.len], " \t\r");
    const at = spot.offset - start;
    const margin = std.fmt.count("{d}", .{number});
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
    if (label) |f| if (f.cause == .typed and f.left.len != 0 and f.right.len != 0) switch (f.cause.typed) {
        .mismatched_types => try w.print(" expected `{s}`, found `{s}`", .{ f.right, f.left }),
        else => {},
    };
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
            if (f.left.len == 0) try w.writeAll(if (@import("builtin").os.tag == .windows) "and no build script runs on Windows yet" else "and blaze-host-worker, which confines scripts, is not installed beside blaze") else try w.print("which was refused: {s}", .{f.left});
        },
        .names => |code| if (code == .gap or code == .missing_library) try sentence(w, f) else {
            try sentence(w, f);
            try w.writeAll(", unless something that is not supported yet defines it");
        },
        .typed => |code| if (code == .gap) try w.writeAll("blaze does not check this expression yet") else {
            try sentence(w, f);
            try w.writeAll(", unless something that is not supported yet changes it");
        },
        .flow => {
            try sentence(w, f);
            try w.writeAll(", unless something that is not supported yet changes it");
        },
        .item => if (f.codes.len != 0) try sentence(w, f) else try w.print("blaze stopped at this item ({s})", .{f.reason}),
        .failed => try w.print("blaze stopped here ({s})", .{f.reason}),
        .cut => unreachable,
    }
}

fn sentence(w: *Io.Writer, f: check.Fault) Io.Writer.Error!void {
    switch (f.cause) {
        .names => |code| switch (code) {
            .compile_error => return w.writeAll(f.reason),
            .syntax => return w.print("this is not valid syntax: {s}", .{f.reason}),
            .unresolved_import => return w.print("the import `{s}` leads to nothing", .{f.reason}),
            .unresolved_path => return w.print("cannot find `{s}` here", .{f.reason}),
            .unresolved_unstable => return w.print("cannot find `{s}`: it is in an unstable module, which may have had it in another version", .{f.reason}),
            .outer_parameter => return w.print("`{s}` belongs to the item around this one, which cannot name it", .{f.reason}),
            .outer_local => return w.print("`{s}` is a local of the function around this item, which cannot use it", .{f.reason}),
            .constant_local => return w.print("`{s}` has a value only when the program runs, and a constant needs one before", .{f.reason}),
            .shadowed => return w.print("a binding cannot be named `{s}`: that is a static, a constant or a constructor", .{f.reason}),
            .no_module => return w.print("`{s}` is no module, and only a module can see an item", .{f.reason}),
            .dependent_parameter => return w.print("the type of a constant parameter cannot name `{s}`, another parameter", .{f.reason}),
            .module_arguments => return w.print("`{s}` is a module here, which takes no generic arguments", .{f.reason}),
            .parameter_pattern => return w.writeAll("a function without a body only names its parameters: write `name` or `_` here"),
            .dotted_range => return w.writeAll("since edition 2021 a range pattern is written with `..=`"),
            .needless_visibility => return w.writeAll("nothing decides who sees this but the item that it belongs to: remove the `pub`"),
            .lifetime_name => return w.print("a lifetime parameter cannot be called `{s}`", .{f.reason}),
            .unrelated_module => return w.print("`{s}` is not around this item, so the item cannot be visible only there", .{f.reason}),
            .outer_label => return w.print("the label `{s}` is outside this closure or block", .{f.reason}),
            .unresolved_macro => return w.print("cannot find the macro `{s}` here", .{f.reason}),
            .no_rule_matched => return w.print("no rule of this macro accepts these tokens ({s})", .{f.reason}),
            .ambiguous => return w.print("`{s}` can mean more than one thing here", .{f.reason}),
            .private => return w.print("`{s}` is private", .{f.reason}),
            .duplicate => return w.print("`{s}` is defined more than once", .{f.reason}),
            .missing_file => return w.print("there is no file for this module ({s})", .{f.reason}),
            .recursion_limit => return w.print("this expands without an end in sight ({s})", .{f.reason}),
            .malformed_attribute => return w.print("`{s}` takes other arguments than these", .{f.reason}),
            .attribute_arguments => return w.print("`{s}` does not take this argument", .{f.reason}),
            .attribute_count => return w.print("`{s}` takes exactly one argument", .{f.reason}),
            .attribute_twice => return w.print("`{s}` gives an argument twice", .{f.reason}),
            .attribute_alignment => return w.print("`{s}` asks for an alignment that is no power of two up to 2^29", .{f.reason}),
            .attribute_reason => return w.print("`{s}` has something after its reason, which comes last", .{f.reason}),
            .attribute_since => return w.print("`{s}` does not say since when", .{f.reason}),
            .attribute_feature => return w.print("`{s}` does not name its feature", .{f.reason}),
            .invalid_attribute => return w.print("this attribute is not valid here ({s})", .{f.reason}),
            .feature_gate => return w.print("this is not stable: add `#![feature({s})]` to the crate", .{f.reason}),
            .missing_library => return w.print("its build script makes this only with {s}, which is not on this machine", .{f.reason}),
            .gap => return w.print("blaze does not support this yet ({s})", .{f.reason}),
        },
        .typed => |code| {
            const l = f.left;
            const r = f.right;
            const one = l.len != 0;
            const both = one and r.len != 0;
            switch (code) {
                .mismatched_types => return if (both) w.print("this has type `{s}`, but `{s}` is expected here", .{ l, r }) else w.writeAll("this does not have the type that is expected here"),
                .argument_count, .closure_argument_count => return w.writeAll("this call has the wrong number of arguments"),
                .variadic_argument_count => return w.writeAll("this call has too few arguments"),
                .unpromoted_variadic => return if (one) w.print("C cannot pass a `{s}` to `...`: cast it to the wider type first", .{l}) else w.writeAll("C cannot pass this type to `...`: cast it to the wider type first"),
                .wrong_generic_count => return w.writeAll("the wrong number of generic arguments is given"),
                .not_a_struct_field => return w.writeAll("the struct has no field with this name"),
                // The bound, and the one that it comes down to: `E: From<u64>` by an impl that asks `E: IntFrom<u64>`.
                .unsatisfied_bound, .projection_mismatch => {
                    if (!one) return if (r.len == 0) w.writeAll("a trait that is required here is not implemented") else w.print("`{s}` does not implement a trait that is required here", .{r});
                    try w.print("`{s}` does not hold", .{l});
                    if (r.len != 0 and !std.mem.eql(u8, l, r)) try w.print(", because `{s}` does not", .{r});
                },
                .endless_goal => return if (one) w.print("whether `{s}` holds depends on ever more bounds: break the circle, or raise `#![recursion_limit]`", .{l}) else w.writeAll("this depends on ever more bounds: break the circle, or raise `#![recursion_limit]`"),
                .endless_deref => return if (one) w.print("dereferencing `{s}` does not end within `#![recursion_limit]`", .{l}) else w.writeAll("dereferencing this does not end within `#![recursion_limit]`"),
                .type_annotations_needed => return if (one) w.print("the type `{s}` is not known here: write it", .{l}) else w.writeAll("the type is not known here: write it"),
                .undecided_bound, .undecided_projection => return if (one) w.print("several types could satisfy `{s}` here: write the one that is meant", .{l}) else w.writeAll("several types could satisfy a bound here: write the one that is meant"),
                .undecided_self => return if (one) w.print("nothing says for which type `{s}` is meant: write `<Type as Trait>::name`", .{l}) else w.writeAll("nothing says for which type this trait is meant: write `<Type as Trait>::name`"),
                .call_inputs => return if (both) w.print("this takes `{s}`, but it is called with `{s}`", .{ l, r }) else w.writeAll("this takes other arguments than it is called with"),
                .call_arity => return w.writeAll("this takes another number of arguments than it is called with"),
                .closure_in_itself => return w.writeAll("this closure takes or gives a type that names the closure itself, and such a type has no end"),
                .closure_kind => return w.writeAll("this closure changes or uses up what it captures, so it cannot be called in the way that is required here"),
                .cast_to_bool => return w.writeAll("a number cannot be cast to `bool`: compare it with zero"),
                .cast_to_char => return w.writeAll("only `u8` can be cast to `char`"),
                .non_primitive_cast => return if (both) w.print("`{s}` cannot be cast to `{s}`", .{ l, r }) else w.writeAll("only primitive types can be cast"),
                .invalid_cast => return if (both) w.print("a cast from `{s}` to `{s}` is not allowed", .{ l, r }) else w.writeAll("this cast is not allowed"),
                .no_field => return if (one) w.print("`{s}` has no such field", .{l}) else w.writeAll("there is no such field"),
                .no_method => return if (one) w.print("`{s}` has no such method", .{l}) else w.writeAll("there is no such method"),
                .not_callable => return if (one) w.print("a `{s}` cannot be called", .{l}) else w.writeAll("this cannot be called"),
                .ambiguous_member_type => return w.writeAll("write `<Type as Trait>::Name`: a type has no such names of its own"),
                .ambiguous_method => return w.writeAll("more than one trait gives this method: name the trait"),
                .not_dereferencable => return if (one) w.print("a `{s}` cannot be dereferenced", .{l}) else w.writeAll("this cannot be dereferenced"),
                .unary_operand => return if (one) w.print("this operator does not take `{s}`", .{l}) else w.writeAll("this operator does not take this type"),
                .not_indexable => return if (one) w.print("a `{s}` cannot be indexed", .{l}) else w.writeAll("this cannot be indexed"),
                .not_iterable => return if (one) w.print("`{s}` is not an iterator", .{l}) else w.writeAll("this cannot be iterated over"),
                .private, .private_member => return w.writeAll("this field is private"),
                .private_item => return w.writeAll("this function or constant is private"),
                .sealed_field => return if (one) w.print("this field is sealed. Methods that change it include {s}", .{l}) else w.writeAll("only the defining module and its children can build or change a sealed value or access a field with interior mutability"),
                .private_constructor => return w.writeAll("a field of this struct is private, so its constructor is too"),
                .non_exhaustive => return w.writeAll("this `match` leaves out some values"),
                .refutable => return w.writeAll("this pattern leaves out some values: use `if let` or `let ... else`"),
                .duplicate_field => return w.writeAll("this field is given twice"),
                .missing_field => return w.writeAll("a field of this struct is missing"),
                .array_pattern_length => return w.writeAll("this pattern does not have the length of the array"),
                .array_pattern_minimum => return w.writeAll("this pattern needs more elements than the array has"),
                .array_pattern_open => return w.writeAll("a pattern needs an array whose length is known"),
                .expected_sequence => return if (one) w.print("a slice pattern needs an array or a slice, not `{s}`", .{l}) else w.writeAll("a slice pattern needs an array or a slice"),
                .no_object => return w.print("`{s}` is not dyn compatible", .{l}),
                .opaque_parameters => return w.writeAll("an item that defines an `impl Trait` alias names it with its own parameters, and its type can have no others"),
                .literal_panic => return w.print("the literal constructor panicked with {s}", .{f.reason}),
                .bad_code => return w.print("cannot run this quoted code ({s})", .{f.reason}),
                .open_constant => return w.writeAll("a pattern cannot depend on a generic parameter"),
                .added_auto_trait => return w.writeAll("a pointer cast cannot add an auto trait to a trait object"),
                .thin_to_wide => return w.writeAll("a thin pointer cannot be cast to a wide one"),
                .invalid_operand, .assigned_operand => return if (both) w.print("this operator does not take `{s}` and `{s}`", .{ l, r }) else if (one) w.print("this operator does not take `{s}`", .{l}) else w.writeAll("this operator does not take these types"),
                .integer_out_of_range => return if (one) w.print("this number does not fit in `{s}`", .{l}) else w.writeAll("this number does not fit in its type"),
                .misplaced_assembly => return w.writeAll("`naked_asm!` belongs in a `#[naked]` function, and `asm!` in any other"),
                .naked_parameter => return w.writeAll("a parameter of a naked function is a plain name"),
                .naked_body => return w.writeAll("the body of a naked function is one `naked_asm!` and nothing else"),
                .naked_attribute => return w.writeAll("this function has an attribute that a naked function cannot have"),
                .object_return => return w.writeAll("a function cannot return a trait object by value: its size is not known"),
                .unsized_move => return w.print("a value of type `{s}` cannot be moved: its size is not known", .{l}),
                .missing_else => return w.writeAll("this `if` needs an `else`: a value is expected here"),
                .missing_return_value => return w.writeAll("this `return` needs a value"),
                .return_outside_function => return w.writeAll("this needs a function or a closure to leave, and a constant, a static, a length and a discriminant are neither"),
                .unordered_range => return w.writeAll("only numbers and characters have a range pattern"),
                .moved_capture => return w.writeAll("this closure can be called more than once, so it cannot move out what it captured"),
                .fixed_borrow => return w.writeAll("this cannot be borrowed as `&mut`: what it is reached through gives only shared access"),
                .fixed_assignment => return w.writeAll("this cannot be assigned: what it is reached through gives only shared access"),
                .invalid_place, .invalid_changed_place => return w.writeAll("this cannot be assigned to"),
                .named_destructor => return w.writeAll("a destructor cannot be called or named, because it runs again where the value ends: use `drop(value)`"),
                .needs_unsafe => return w.writeAll("this needs an `unsafe` block"),
                .wildcard_enum_arm => return w.writeAll("name every variant of the enum: in the blaze edition `_` does not stand for them"),
                .write_the_type => return w.writeAll("write the type here: the blaze edition does not guess it"),
                .no_such_member => return w.writeAll("the type has no such member"),
                .witness_unreached => return w.writeAll("nothing in this scope uses the impl that `with` names"),
                .ambiguous_witness => return w.writeAll("more than one impl that `with` names fits here"),
                .witness_escapes => return w.writeAll("the opaque result would hide which impl `with` chose"),
                .not_a_witness => return w.writeAll("`with` needs an impl here"),
                .missing_capability => return w.writeAll("no value in scope has the type of the `using` parameter"),
                .ambiguous_capability => return w.writeAll("several values in scope have the type of the `using` parameter"),
                .unmarked_change => return w.writeAll("this call can change the value: write `mut` before it"),
                .unmarked_keep => return w.writeAll("this call keeps the value, and it is gone after it: write `move` before it, or pass a `.clone()`"),
                .needless_change => return w.writeAll("this call only looks at the value: remove the `mut`"),
                .not_const => return w.writeAll("a constant cannot call a function that is not `const`"),
                .thread_local_in_constant => return w.writeAll("a constant cannot use a `#[thread_local]` static: each thread has its own"),
                .member_escapes => return w.writeAll("a type of an `inline for` member is used outside the loop"),
                .other => return w.writeAll("this expression does not type-check"),
                .gap => return w.writeAll("blaze does not check this expression yet"),
            }
        },
        .flow => |code| return w.writeAll(switch (code) {
            .lifetime => if (f.through.len != 0) return w.print("the context cannot end `{s}` because the lifetimes do not match", .{f.through}) else "a reference may not live long enough here",
            .bound => "what this holds while it is suspended does not meet a bound",
            .mismatched => "the types differ in the lifetimes of a `for<..>` within them",
            .uninitialized => "this is used before it has a value on every path",
            .moved => if (f.through.len != 0) return w.print("`{s}` was moved before", .{f.through}) else "this value was moved before",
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
                if (f.look_param) return w.print("`{s}` only looks at the value: write `move {s}: T` in the signature, or `.clone()`", .{ f.through, f.through });
                if (f.through.len != 0) return w.print("cannot move out of `{s}` because it is borrowed", .{f.through});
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
            .temporary => "this temporary value ends while it is still borrowed; bind it with `let` to keep it",
            .head_temporary => if (f.left.len != 0) return w.print("this keeps `{s}` for every arm: name it with `let`. Write `let guard = {s};` and use `guard` here", .{ f.left, f.left }) else "this keeps a temporary for every arm: name it with `let`",
            .sizes_differ => "these two types do not always have the same size, so one cannot be read as the other",
            .unaligned => "this field of a packed type may lie at an address that its type does not allow, so no reference to it can exist; copy the value, or take its address with `&raw const`",
            .endless => "this future holds itself, so it has no size; box the call, as in `Box::pin(f()).await`",
            .unending => "a value of this type owns ever larger types without end, so no code can drop it",
            .destroyed => "the destructor of what holds this could still use it, so it cannot stay borrowed",
            .thread_borrow => "a reference to a thread-local variable outlives the function that made it",
            .arithmetic_may_overflow => "this arithmetic may overflow",
            .divisor_may_be_zero => "this divisor may be zero",
            .index_may_be_outside => "this index may lie outside",
            .linear_drop => "this value must be used up and is dropped instead",
            .linear_overwrite => "this value must be used up and is overwritten instead",
            .linear_lost => "this value must be used up and is lost on one path",
            .linear_suspend => "this value must be used up before the function suspends",
            .unhandled => "this result must be handled",
            .linear_context => "more than one binding could end this value",
        }),
        .item => {
            const code = if (f.codes.len == 1) f.codes[0] else 0;
            // The evaluator says why after the number.
            if (code == 38 and std.mem.eql(u8, f.reason, "E0038 callback")) return w.writeAll("a method compiled per callback cannot be called through `dyn`. Use a concrete receiver");
            if (code == 80 and f.reason.len > "E0080 ".len) return w.print("this cannot be evaluated: {s}", .{f.reason["E0080 ".len..]});
            // `items/error_set.zig` says what to write.
            if (f.reason.len > "E0121 ".len and (code == 121 or code == 391 and !std.mem.eql(u8, f.reason, "E0391 ConstantCycle"))) return w.writeAll(f.reason["E0121 ".len..]);
            return w.writeAll(rule(code));
        },
        .script, .failed, .cut => return skip(w, f),
    }
}

/// Rules between items, by rustc's number.
fn rule(code: u16) S {
    return switch (code) {
        15 => "a constant cannot call a function that is not `const`",
        34 => "more than one trait gives this item: name the trait",
        46 => "this impl leaves out an item that its trait requires",
        49 => "this method does not have the generic parameters that the trait declares",
        50 => "this method does not have the number of parameters that the trait declares",
        53 => "this method does not have the types that the trait declares",
        72 => "this type contains itself without indirection, so it has no size",
        84 => "an enum without variants cannot have a `repr`",
        106 => "a lifetime is missing here",
        107 => "the wrong number of generic arguments is given",
        109 => "this type takes no generic arguments",
        116 => "an inherent impl must be in the crate that defines the type",
        117 => "neither the trait nor the type of this impl is from this crate",
        118 => "an inherent impl needs a struct, enum, union or trait object of this crate",
        119 => "two impls of this trait overlap",
        121 => "`_` cannot stand for a type in a signature",
        124 => "this field is declared twice",
        128 => "this default uses a parameter that is declared later",
        131 => "`main` cannot have generic parameters",
        185 => "this method takes `self`, but the trait's does not",
        186 => "this method does not take `self`, but the trait's does",
        191 => "this trait object leaves out the value of an associated type",
        197 => "an inherent impl cannot be `unsafe`",
        198 => "a negative impl cannot be `unsafe`",
        199 => "this trait is safe, so its impl cannot be `unsafe`",
        200 => "this trait is `unsafe`, so its impl must be too",
        201 => "this impl defines the same item twice",
        204 => "this type cannot be `Copy`: one of its fields is not",
        391 => "this needs itself before it is known",
        367 => "this destructor can run while compiling, but a field's cannot",
        207 => "this parameter does not appear in the trait, the type or a bound of the impl",
        210 => "this impl of a foreign trait needs a type of this crate before its parameters",
        220 => "there is no associated type with this name",
        221 => "more than one bound gives this associated type: name the trait",
        223 => "this associated type is ambiguous: name the trait",
        224 => "a trait object needs at least one trait",
        225 => "a trait object can have only one trait that is not an auto trait",
        226, 227 => "more than one lifetime bound fits this trait object: write it",
        228 => "the lifetime of this trait object is not known here: write it",
        229 => "an associated type cannot be bound here",
        261 => "this lifetime is not declared",
        276 => "this item asks for more than the trait's",
        277 => "a trait that is required here is not implemented",
        307 => "this type of `self` does not lead to the type of the impl",
        308 => "this does not have the type that is expected here",
        309, 310 => "a type parameter may not live long enough here",
        316 => "`for<..>` cannot be nested in another",
        321 => "this auto trait cannot be implemented for this type",
        322 => "this trait cannot be implemented by hand",
        323 => "the trait has an item with this name, but it is not a constant",
        324 => "the trait has an item with this name, but it is not a method",
        326 => "this constant does not have the type that the trait declares",
        390 => "a primitive type cannot have an inherent impl here",
        403 => "this parameter is declared twice",
        404 => "this is not a trait",
        407 => "the trait has no method with this name",
        411 => "`Self` has no meaning here",
        412 => "there is no type with this name here",
        437 => "the trait has no type with this name",
        438 => "the trait has no constant with this name",
        478 => "a lifetime bound is not met here",
        516 => "`typeof` is reserved and not implemented",
        517 => "this `repr` does not fit this kind of item",
        520 => "this item is not `default`, so it cannot be specialized",
        552 => "this `repr` is not known",
        562 => "`impl Trait` is not allowed here",
        566 => "these `repr` hints conflict",
        573 => "this is not a type",
        580 => "`main` cannot take arguments, be `unsafe` or have another ABI",
        587 => "`packed` and `align` cannot be used together",
        589 => "this alignment is not valid",
        592 => "this item is defined twice for the type",
        600 => "this operator does not take this type",
        601 => "this program has no function `main`",
        643 => "this method and the trait's differ in whether a parameter is `impl Trait`",
        646 => "`main` cannot have a `where` clause",
        658 => "this feature is unstable and needs its `#![feature]`",
        692 => "`transparent` cannot be used with another `repr`",
        703 => "this ABI is not known",
        731 => "a `transparent` enum needs exactly one variant",
        747 => "generic arguments are in the wrong order or of the wrong kind",
        749 => "a negative impl cannot have items",
        751 => "this trait has both a positive and a negative impl for the type",
        752 => "`main` cannot be `async`",
        782 => "a trait object is written with `dyn`",
        785 => "an inherent impl for a trait object needs a trait of this crate",
        801 => "`self` cannot have a type parameter of the method as its type",
        else => "this item breaks a rule of the language",
    };
}

test "project. a constant without a value is told with what its evaluation did" {
    var buffer: [200]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    try sentence(&w, .{ .cause = .item, .state = .wrong, .codes = &.{80}, .reason = "E0080 a division by zero", .at = null });
    try std.testing.expectEqualStrings("this cannot be evaluated: a division by zero", w.buffered());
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
        try sentence(&w, .{ .cause = .{ .typed = .unsatisfied_bound }, .state = .wrong, .reason = "", .at = null, .left = row[0], .right = row[1] });
        try std.testing.expectEqualStrings(row[2], w.buffered());
    }
}

test "project. of one fault that a macro makes several times the same one is shown in every order" {
    const types = [_]S{ "&Map<(T1, T2)>", "&Map<(T1,)>", "&Map<(T1, T2, T3)>", "&Map<(T0,)>" };
    var faults: [types.len]check.Fault = undefined;
    for (&faults, types) |*f, left| f.* = .{ .cause = .{ .typed = .no_method }, .state = .wrong, .reason = "no_method", .at = null, .left = left };
    for (0..types.len) |turn| {
        var lines: [types.len]Line = undefined;
        for (&lines, 0..) |*line, i| line.* = .{ .fault = &faults[(i + turn) % types.len], .file = "a.rs", .spot = null };
        const shown = try sorted(&lines);
        try std.testing.expectEqual(1, shown.len);
        try std.testing.expectEqualStrings("&Map<(T0,)>", shown[0].fault.left);
    }
}

test "project. a head borrow names the temporary and gives the binding" {
    var buffer: [200]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    try sentence(&w, .{ .cause = .{ .flow = .head_temporary }, .state = .wrong, .reason = "", .at = null, .left = "m.lock()" });
    try std.testing.expectEqualStrings("this keeps `m.lock()` for every arm: name it with `let`. Write `let guard = m.lock();` and use `guard` here", w.buffered());
}

test "project. a move through a look parameter names it and explains how to keep it" {
    var buffer: [200]u8 = undefined;
    var w: Io.Writer = .fixed(&buffer);
    var f: check.Fault = .{ .cause = .{ .flow = .borrowed_content }, .state = .wrong, .reason = "", .at = null };
    try sentence(&w, f);
    try std.testing.expectEqualStrings("a value cannot be moved out of a borrow", w.buffered());
    w = .fixed(&buffer);
    f.cause = .{ .flow = .moved };
    try sentence(&w, f);
    try std.testing.expectEqualStrings("this value was moved before", w.buffered());
    w = .fixed(&buffer);
    f.cause = .{ .flow = .borrowed_content };
    f.through = "row";
    f.look_param = true;
    try sentence(&w, f);
    try std.testing.expectEqualStrings("`row` only looks at the value: write `move row: T` in the signature, or `.clone()`", w.buffered());
    w = .fixed(&buffer);
    f.cause = .{ .flow = .moved };
    try sentence(&w, f);
    try std.testing.expectEqualStrings("`row` was moved before", w.buffered());
}

test "project rows share the report's deduplication and code selection" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var rows: Rows = .{ .a = arena.allocator() };
    var out = Io.Writer.Allocating.init(rows.a);
    const f: check.Fault = .{ .cause = .{ .flow = .borrowed_content }, .state = .wrong, .reason = "", .at = null, .certain = true, .codes = &.{507} };
    try writeRows(rows.a, &out.writer, ".", "demo", .{ .faults = &.{ f, f } }, &rows);
    try t.expectEqual(1, rows.items.items.len);
    const row = rows.items.items[0];
    try t.expectEqualStrings("demo", row.crate);
    try t.expectEqualStrings("E0507", row.code);
    try t.expect(row.message.len > 0 and std.mem.indexOf(u8, out.written(), row.message) != null);
}
