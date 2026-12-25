//! One outstanding module at a time. The host commits only after the entry
//! returned zero in a process it can keep. Failed children own all their writes.
const std = @import("std");
const cell = @import("../rust/mono/cell.zig");
const source = @import("../rust/live_source.zig");
const driver = @import("live_build.zig");
const ReplayAudit = @import("caps.zig").ReplayAudit;
const Input = @import("rows.zig").Rows.Input;
const Ask = @import("events.zig").Ask;
const A = std.mem.Allocator;
const S = []const u8;
const Arena = std.heap.ArenaAllocator;
pub const Slot = cell.Slot;
pub const Binding = cell.Binding;
const mem = std.mem;

pub const Report = extern struct {
    ptr: [*]u8,
    capacity: usize,
    len: usize,

    pub fn init(buffer: []u8) Report {
        return .{ .ptr = buffer.ptr, .capacity = buffer.len, .len = 0 };
    }

    pub fn text(r: Report) ?S {
        if (r.len > r.capacity) return null;
        return r.ptr[0..r.len];
    }
};

pub const Fault = struct {
    generated: ?@import("report.zig").Where = null,
    cell: u32,
    offset: ?u32 = null,
    related: ?u32 = null,
    related_offset: ?u32 = null,
    earlier: ?source.Source.Point = null,
    message: S,
    code: ?S = null,
    end: ?u32 = null,
};

pub const Ready = struct {
    layout: driver.Layout,
    replay_audit: ?ReplayAudit = null,
    path: S,
    new_slots: []const Slot,
    bindings: []const Binding,
    shown: ?u32,
    type_name: ?S,
    size: ?usize,

    /// The client owns the wire type. Copy fields, since Zig structs do not
    /// promise field order or a shared representation.
    pub fn slotsFor(r: Ready, comptime WireSlot: type, buffer: []WireSlot) ![]const WireSlot {
        if (r.new_slots.len > buffer.len) return error.TooManyCellSlots;
        const dest = buffer[0..r.new_slots.len];
        for (dest, r.new_slots) |*to, from| to.* = .{ .id = from.id, .size = from.size, .alignment = from.alignment };
        return dest;
    }
};
pub const Proposal = union(enum) { ready: Ready, faults: []const Fault };

const State = struct {
    memory: Arena,
    cells: []const S,
    inputs: []const ?Input = &.{},
    numbers: []const u32 = &.{},
    results: []const ?u32 = &.{},
    transient: []const bool,
    record: cell.Record,
};

pub const Session = struct {
    heat: driver.Heat = .{},
    backing: A,
    io: std.Io,
    /// A private directory for this session. The caller removes it after host exit.
    dir: S,
    cli: bool = false,
    ask: Ask = .{},
    /// Optional repair budget and owned results for the next proposal only.
    rows: ?*@import("rows.zig").Rows = null,
    serial: u64 = 0,
    next_number: ?u32 = null,
    current: ?State = null,
    // Match the host's retained parents. The first parent is the empty session.
    parents: [8]?State = @splat(null),
    depth: usize = 0,
    pending: ?State = null,
    refused: ?Arena = null,
    base: ?*driver.Base = null,

    pub fn deinit(s: *Session) void {
        s.abandon();
        while (s.undo()) {}
        if (s.current) |*state| state.memory.deinit();
        if (s.base) |base| base.close(s.backing);
        s.base = null;
        s.current = null;
    }

    pub fn commit(s: *Session) void {
        const next = s.pending.?;
        if (s.depth == s.parents.len) {
            if (s.parents[0]) |*old| old.memory.deinit();
            for (1..s.parents.len) |i| s.parents[i - 1] = s.parents[i];
            s.depth -= 1;
        }
        s.parents[s.depth] = s.current;
        s.depth += 1;
        s.current = next;
        s.pending = null;
    }

    /// Only after the host confirms that its parent resumed. Never reuse a module path.
    pub fn undo(s: *Session) bool {
        if (s.depth == 0 or s.pending != null) return false;
        s.abandon();
        if (s.current) |*old| old.memory.deinit();
        s.depth -= 1;
        s.current = s.parents[s.depth];
        s.parents[s.depth] = null;
        return true;
    }

    pub fn count(s: *const Session) usize {
        return if (s.current) |state| state.cells.len else 0;
    }

    pub fn number(s: *const Session, index: u32) u32 {
        return s.current.?.numbers[index - 1];
    }

    pub fn cellSource(s: *const Session, index: u32) S {
        const state = s.current.?;
        if (state.inputs[index - 1]) |input| return input.text;
        return state.cells[index - 1];
    }

    pub fn hasBinding(s: *const Session, name: S) bool {
        const state = s.current orelse return false;
        for (state.record.bindings) |b| if (mem.eql(u8, b.name, name)) return true;
        return false;
    }

    pub fn previous(s: *const Session, a: A) !S {
        const state = s.current orelse return "";
        return mem.join(a, "\n", state.cells);
    }

    pub fn abandon(s: *Session) void {
        if (s.pending) |*state| state.memory.deinit();
        if (s.refused) |*arena| arena.deinit();
        s.pending = null;
        s.refused = null;
    }

    /// Ready metadata lives until abandoned or superseded by a commit. Faults
    /// last until the next proposal. No allocation is needed after execution.
    pub fn add(s: *Session, input: S) !Proposal {
        return s.propose(input, null, s.ask, false);
    }

    /// Inspect the cell body before starting its fork. Ordinary cells and
    /// value probes pay nothing for the capability graph.
    pub fn prepareRecording(s: *Session, input: S) !Proposal {
        return s.propose(input, null, s.ask, true);
    }

    /// Only the generated borrow follows __blaze_begin. A probe returns 3
    /// so the host discards its fork even if describe changed interior state.
    pub fn addSample(s: *Session, id: u32, ask: Ask) !Proposal {
        const state = s.current orelse return error.MissingResultBinding;
        const i = mem.indexOfScalar(u32, state.numbers, id) orelse return error.MissingResultBinding;
        const slot = state.results[i] orelse return error.MissingResultBinding;
        var buf: [16]u8 = undefined;
        const name = try std.fmt.bufPrint(&buf, "r{d}", .{id});
        for (state.record.bindings) |b| {
            if (b.id > slot and mem.eql(u8, name, b.name)) return error.MissingResultBinding;
        }
        return s.propose("", id, ask, false);
    }

    fn propose(s: *Session, input: S, probe: ?u32, ask: Ask, recording: bool) !Proposal {
        const assigned = s.next_number;
        s.next_number = null;
        const rows = s.rows;
        s.rows = null;
        if (s.pending != null) return error.CellPending;
        var memory = Arena.init(s.backing);
        errdefer memory.deinit();
        const a = memory.allocator();
        const old = if (s.current) |state| state.cells.len else 0;
        const index = std.math.cast(u32, old + 1) orelse return error.SessionTooLarge;
        if (input.len > 64 << 20) return error.SessionTooLarge;
        const cells = try a.alloc(S, index);
        const inputs = try a.alloc(?Input, index);
        if (s.current) |state| @memcpy(inputs[0..old], state.inputs);
        inputs[old] = if (rows) |r| r.input else null;
        for (inputs) |*entry| {
            if (entry.*) |*written| {
                written.text = try a.dupe(u8, written.text);
            }
        }
        const numbers = try a.alloc(u32, index);
        numbers[old] = assigned orelse index;
        const results = try a.alloc(?u32, index);
        const transient = try a.alloc(bool, index);
        if (s.current) |state| {
            for (state.cells, cells[0..old]) |prev, *dest| dest.* = try a.dupe(u8, prev);
            @memcpy(transient[0..old], state.transient);
            @memcpy(results[0..old], state.results);
            @memcpy(numbers[0..old], state.numbers);
        }
        cells[old] = try a.dupe(u8, input);
        transient[old] = false;
        s.abandon();
        const before: cell.Record = if (s.current) |state| state.record else .{};
        const serial = try std.math.add(u64, s.serial, 1);
        const path = try std.fs.path.join(a, &.{ s.dir, try std.fmt.allocPrint(a, "cell-{d}.dylib", .{serial}) });
        const head = if (s.cli) try cliPrelude(a, ask, probe != null) else prelude;
        while (true) {
            var scratch = Arena.init(s.backing);
            defer scratch.deinit();
            const temp = scratch.allocator();
            const src = (if (s.cli)
                source.body(temp, cells, head, transient, true, numbers, probe)
            else
                source.generateWithTransient(temp, cells, prelude, transient)) catch |err| {
                if (err == error.OutOfMemory) return err;
                const faults = try a.alloc(Fault, 1);
                const why: S = if (err == error.InvalidCellSyntax)
                    try source.syntaxMessage(a, input)
                else if (err == error.ReservedCellName)
                    "Choose a name outside the reserved __blaze_ prefix and __BlazeReport."
                else if (err == error.UnsupportedCellHeader)
                    "Remove the file header or inner attributes from this cell."
                else
                    @errorName(err);
                faults[0] = .{ .cell = index, .message = why };
                s.refused = memory;
                return .{ .faults = faults };
            };
            var plan: cell.Cell = .{ .before = before, .fallible = s.cli };
            var product: @import("../rust/mono/mod.zig").Product = .{ .cell = &plan, .audit_caps = recording };
            if (s.base == null) s.base = try driver.Base.open(s.backing, s.io, s.cli);
            const retry_temporary = !transient[old] and src.result != null;
            const repairs: ?driver.Repairs = if (rows) |dest|
                .{ .rows = dest, .input = input, .src = src, .retry_temporary = retry_temporary }
            else
                null;
            var feedback = driver.Feedback{ .a = a, .heat = &s.heat };
            const errors = try driver.build(
                &s.base.?.lib,
                temp,
                s.backing,
                s.io,
                src.text,
                &product,
                s.dir,
                path,
                s.cli,
                repairs,
                &feedback,
            );
            if (errors.len != 0) {
                if (retry_temporary and errors[0].temporary) {
                    transient[old] = true;
                    continue;
                }
                const faults = try a.alloc(Fault, errors.len);
                for (errors, faults) |e, *fault| {
                    fault.* = try mapFault(a, src, e, index, inputs);
                }
                s.refused = memory;
                return .{ .faults = faults };
            }
            s.serial = serial;
            const record = try plan.after.copy(a);
            var shown: ?u32 = null;
            if (src.result) |name| {
                if (!transient[old]) {
                    for (record.bindings[before.bindings.len..]) |b| {
                        if (mem.eql(u8, b.name, name)) shown = b.id;
                    }
                    if (shown == null) return error.MissingResultBinding;
                }
            }
            const type_name = if (plan.shown_type) |name| try a.dupe(u8, name) else null;
            results[old] = shown;
            s.pending = .{
                .memory = memory,
                .results = results,
                .cells = cells,
                .inputs = inputs,
                .numbers = numbers,
                .transient = transient,
                .record = record,
            };
            const audit = if (recording) ReplayAudit.of(&product, plan.entry) else null;
            return .{ .ready = .{
                .layout = feedback.layout,
                .replay_audit = audit,
                .path = path,
                .new_slots = record.slots[before.slots.len..],
                .bindings = record.bindings,
                .shown = shown,
                .type_name = type_name,
                .size = plan.shown_size,
            } };
        }
    }
};

fn writtenPoint(src: source.Source, pos: u32, inputs: []const ?Input) ?source.Source.Point {
    var point = src.origin(pos) orelse return null;
    if (point.cell <= inputs.len) {
        if (inputs[point.cell - 1]) |input| point.offset = @intCast(input.offset(point.offset) orelse return null);
    }
    return point;
}

fn mapFault(a: A, src: source.Source, e: driver.Fault, current: u32, inputs: []const ?Input) !Fault {
    const primary = if (e.start) |pos| writtenPoint(src, pos, inputs) else null;
    const related = if (e.related) |pos| writtenPoint(src, pos, inputs) else null;
    const here = primary orelse related orelse {
        const where = e.generated orelse if (e.start) |pos| @import("report.zig").Where{
            .file = source.main_file,
            .line = 1 + mem.countScalar(u8, src.text[0..@min(pos, src.text.len)], '\n'),
        } else return .{ .cell = current, .message = try a.dupe(u8, e.message) };
        return .{
            .cell = current,
            .generated = .{ .file = try a.dupe(u8, where.file), .line = where.line },
            .message = try std.fmt.allocPrint(a, "Compiler fault in generated {s}:{d}: {s}", .{
                where.file,
                where.line,
                e.message,
            }),
        };
    };
    var result: Fault = .{
        .cell = here.cell,
        .offset = here.offset,
        .message = try a.dupe(u8, e.message),
        .code = if (e.code) |name| try a.dupe(u8, name) else null,
    };
    if (primary != null) {
        if (e.end) |end| {
            if (end > e.start.?) {
                if (writtenPoint(src, end - 1, inputs)) |last| {
                    if (last.cell == here.cell and last.offset >= here.offset) result.end = last.offset + 1;
                }
            }
        }
        // A new use can extend a loan across an already accepted write.
        // Link that write to the triggering cell and retain the borrow site.
        if (here.cell != current and (related == null or related.?.cell != current)) {
            result.related = current;
            result.earlier = related;
        } else if (related) |other| {
            result.related = other.cell;
            result.related_offset = other.offset;
        }
    }
    return result;
}

test "live faults map the generated result binding or identify a compiler line" {
    const t = std.testing;
    var arena = Arena.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const src = try source.generate(a, &.{"let x = 3; x"}, "fn helper() {}");
    const mapped = try mapFault(a, src, .{ .message = "type", .start = src.starts[0] + src.ranges[0].split }, 1, &.{});
    try t.expectEqual(@as(?u32, 11), mapped.offset);
    const bug = try mapFault(a, src, .{ .message = "bad helper", .start = 3 }, 1, &.{});
    try t.expectEqualStrings("Compiler fault in generated src/main.bl:1: bad helper", bug.message);
    try t.expect(bug.offset == null and bug.generated.?.line == 1);
    const cells = try source.generate(a, &.{ "let mut x = 1;", "let r = &x;", "x = 2;", "*r" }, "");
    const loan = try mapFault(
        a,
        cells,
        .{ .message = "borrowed", .start = cells.starts[2], .related = cells.starts[1] + 8 },
        4,
        &.{},
    );
    try t.expectEqual(3, loan.cell);
    try t.expectEqual(@as(?u32, 4), loan.related);
    try t.expect(loan.related_offset == null);
    try t.expectEqual(source.Source.Point{ .cell = 2, .offset = 8 }, loan.earlier.?);
}

const common =
    \\use blaze_session::report::Report as __BlazeReport;
    \\use blaze_session::*;
    \\fn __blaze_show<T: Describe>(report: *mut __BlazeReport, value: &T) {
    \\    let out = unsafe(ptr) { &mut *report };
    \\    out.show(value, __blaze_ask());
    \\}
    \\fn __blaze_begin() {}
;
const prelude = common ++ "\n" ++
    \\fn __blaze_ask() -> Ask {
    \\    Ask { path: Vec::new(), skip: 0, items: 10, text: 64, depth: 3 }
    \\}
    \\fn __blaze_end() {}
    \\pub unsafe(ptr) extern "C" fn cell(slots: *const *mut u8, report: *mut __BlazeReport) -> u32 {
    \\    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || __blaze_body(slots, report))) {
    \\        Ok(code) => code,
    \\        Err(_) => 1,
    \\    }
    \\}
;

// Only the generated tail sets complete. An explicit return cannot commit
// a prefix whose remaining locals have already been dropped.
const cli_prelude = common ++ "\n" ++
    \\use blaze_rows::prelude::*;
    \\fn __blaze_end(mut complete: bool) -> Result<(), blaze_rows::Error> {
    \\    complete = true;
    \\    Ok(())
    \\}
    \\pub unsafe(ptr) extern "C" fn cell(slots: *const *mut u8, report: *mut __BlazeReport) -> u32 {
    \\    let mut complete = false;
    \\    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| __blaze_body(slots, report, mut complete)));
    \\    let out = unsafe(ptr) { &mut *report };
    \\    let code = out.finish(move result, complete, __blaze_success());
    \\    out.effects(&std::__blaze_effects::take());
    \\    code
    \\}
;

fn cliPrelude(a: A, ask: Ask, probe: bool) !S {
    if (ask.path.len > 4096) return error.SessionTooLarge;
    var buf: std.ArrayList(u8) = .empty;
    try buf.appendSlice(a, cli_prelude);
    try buf.print(a, "\nfn __blaze_success() -> u32 {{ {d} }}\n", .{@as(u32, if (probe) 3 else 0)});
    try buf.appendSlice(a, "fn __blaze_ask() -> Ask { let mut path = Vec::new();\n");
    for (ask.path) |step| switch (step) {
        .Item => |i| try buf.print(a, "path.push(Step::Item({d}u64));\n", .{i}),
        .Field => |name| {
            if (name.len > 64 << 10 or buf.items.len > 64 << 20) return error.SessionTooLarge;
            try buf.appendSlice(a, "path.push(Step::Field(\"");
            // Path components are data, never source tokens.
            var chars = (try std.unicode.Utf8View.init(name)).iterator();
            while (chars.nextCodepoint()) |ch| try buf.print(a, "\\u{{{x}}}", .{ch});
            try buf.appendSlice(a, "\".to_string()));\n");
        },
    };
    try buf.print(a, "Ask {{ path, skip: {d}u64, items: {d}u32, text: {d}u32, depth: {d}u32 }} }}\n", .{
        ask.skip,
        ask.items,
        ask.text,
        ask.depth,
    });
    return buf.items;
}

test "rust.live compiler history stops at the host's oldest parent" {
    const t = std.testing;
    var session: Session = .{ .backing = t.allocator, .io = t.io, .dir = "." };
    defer session.deinit();
    const cells: [10]S = @splat("1");
    for (1..cells.len + 1) |n| {
        session.pending = .{
            .memory = Arena.init(t.allocator),
            .cells = cells[0..n],
            .transient = &.{},
            .record = .{},
        };
        session.commit();
    }
    for (1..9) |n| {
        try t.expect(session.undo());
        try t.expectEqual(cells.len - n, session.count());
    }
    try t.expect(!session.undo());
    const text = try session.previous(t.allocator);
    defer t.allocator.free(text);
    try t.expectEqualStrings("1\n1", text);
}

test "rust.live ask borrows the saved result after the cut and never injects a path" {
    const t = std.testing;
    var arena = Arena.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const hostile = "\"); should_not_run(); //";
    const head = try cliPrelude(a, .{
        .path = &.{ .{ .Field = hostile }, .{ .Item = 4 } },
        .skip = std.math.maxInt(u64),
    }, true);
    try t.expect(mem.find(u8, head, "should_not_run") == null);
    try t.expect(mem.find(u8, head, "Step::Item(4u64)") != null);
    try t.expect(mem.find(u8, head, "18446744073709551615u64") != null);
    const src = try source.body(a, &.{ "side_effect()", "" }, head, &.{}, true, &.{ 7, 8 }, 7);
    const start = mem.find(u8, src.text, "__blaze_begin();") orelse return error.TestUnexpectedResult;
    try t.expect(mem.find(u8, src.text[start..], "side_effect()") == null);
    try t.expect(mem.find(u8, src.text[start..], "__blaze_show(__blaze_report, &r7)") != null);
    try t.expect(src.result == null);
}

test "cell edition checks live templates, sample probes and embedded dependencies" {
    const t = std.testing;
    const base = try driver.Base.open(t.allocator, t.io, true);
    defer base.close(t.allocator);
    for (0..3) |i| {
        var arena = Arena.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const cli = i != 0;
        const probe: ?u32 = if (i == 2) 1 else null;
        const head = if (cli) try cliPrelude(a, .{ .path = &.{.{ .Item = 0 }} }, probe != null) else prelude;
        const src = try source.body(a, &.{ "1u32", if (probe != null) "" else "r1 + 1" }, head, &.{}, cli, &.{}, probe);
        const faults = try driver.build(&base.lib, a, t.allocator, t.io, src.text, null, "", "", cli, null, null);
        for (faults) |fault| std.debug.print("{s}\n", .{fault.message});
        try t.expectEqual(0, faults.len);
    }
    try @import("../rust/flow/drops/audit.zig").expect(.{ .states = 2 });
}
