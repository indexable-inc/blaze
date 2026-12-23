//! One outstanding module at a time. The host commits only after the entry
//! returned zero in a process it can keep. Failed children own all their writes.
const std = @import("std");
const cell = @import("../rust/mono/cell.zig");
const source = @import("../rust/live_source.zig");
const driver = @import("live_build.zig");
const Ask = @import("events.zig").Ask;
const A = std.mem.Allocator;
const S = []const u8;
const Arena = std.heap.ArenaAllocator;
pub const Slot = cell.Slot;
pub const Binding = cell.Binding;

pub const Report = extern struct {
    ptr: [*]u8,
    capacity: usize,
    len: usize,

    pub fn init(buffer: []u8) Report {
        return .{ .ptr = buffer.ptr, .capacity = buffer.len, .len = 0 };
    }

    pub fn text(r: Report) S {
        return r.ptr[0..r.len];
    }
};

pub const Fault = struct {
    generated: ?@import("report.zig").Where = null,
    cell: u32,
    offset: ?u32 = null,
    related: ?u32 = null,
    related_offset: ?u32 = null,
    message: S,
    code: ?S = null,
    end: ?u32 = null,
};

pub const Ready = struct {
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
    numbers: []const u32 = &.{},
    results: []const ?u32 = &.{},
    transient: []const bool,
    record: cell.Record,
};

pub const Session = struct {
    backing: A,
    io: std.Io,
    /// A private directory for this session. The caller removes it after host exit.
    dir: S,
    cli: bool = false,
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
        return s.current.?.cells[index - 1];
    }

    pub fn previous(s: *const Session, a: A) !S {
        const state = s.current orelse return "";
        return std.mem.join(a, "\n", state.cells);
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
        return s.propose(input, null, .{});
    }

    /// Only the generated borrow follows __blaze_begin. A probe returns 3
    /// so the host discards its fork even if describe changed interior state.
    pub fn addSample(s: *Session, id: u32, ask: Ask) !Proposal {
        const state = s.current orelse return error.MissingResultBinding;
        const i = std.mem.indexOfScalar(u32, state.numbers, id) orelse return error.MissingResultBinding;
        const slot = state.results[i] orelse return error.MissingResultBinding;
        var buf: [16]u8 = undefined;
        const name = try std.fmt.bufPrint(&buf, "r{d}", .{id});
        for (state.record.bindings) |b| if (b.id > slot and std.mem.eql(u8, name, b.name)) return error.MissingResultBinding;
        return s.propose("", id, ask);
    }

    fn propose(s: *Session, input: S, probe: ?u32, ask: Ask) !Proposal {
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
            var product: @import("../rust/mono/mod.zig").Product = .{ .cell = &plan };
            if (s.base == null) s.base = try driver.Base.open(s.backing, s.io, s.cli);
            const retry_temporary = !transient[old] and src.result != null;
            const repairs: ?driver.Repairs = if (rows) |dest| .{ .rows = dest, .input = input, .src = src, .retry_temporary = retry_temporary } else null;
            const errors = try driver.build(&s.base.?.lib, temp, s.backing, s.io, src.text, &product, s.dir, path, s.cli, repairs);
            if (errors.len != 0) {
                if (retry_temporary and errors[0].temporary) {
                    transient[old] = true;
                    continue;
                }
                const faults = try a.alloc(Fault, errors.len);
                for (errors, faults) |e, *fault| {
                    fault.* = try mapFault(a, src, e, index);
                }
                s.refused = memory;
                return .{ .faults = faults };
            }
            s.serial = serial;
            const record = try plan.after.copy(a);
            var shown: ?u32 = null;
            if (src.result) |name| if (!transient[old]) {
                for (record.bindings[before.bindings.len..]) |b| {
                    if (std.mem.eql(u8, b.name, name)) shown = b.id;
                }
                if (shown == null) return error.MissingResultBinding;
            };
            const type_name = if (plan.shown_type) |name| try a.dupe(u8, name) else null;
            results[old] = shown;
            s.pending = .{ .memory = memory, .results = results, .cells = cells, .numbers = numbers, .transient = transient, .record = record };
            return .{ .ready = .{ .path = path, .new_slots = record.slots[before.slots.len..], .bindings = record.bindings, .shown = shown, .type_name = type_name, .size = plan.shown_size } };
        }
    }
};

fn mapFault(a: A, src: source.Source, e: driver.Fault, current: u32) !Fault {
    const primary = if (e.start) |pos| src.origin(pos) else null;
    const related = if (e.related) |pos| src.origin(pos) else null;
    const here = primary orelse related orelse {
        const where = e.generated orelse if (e.start) |pos| @import("report.zig").Where{
            .file = source.main_file,
            .line = 1 + std.mem.countScalar(u8, src.text[0..@min(pos, src.text.len)], '\n'),
        } else return .{ .cell = current, .message = try a.dupe(u8, e.message) };
        return .{
            .cell = current,
            .generated = .{ .file = try a.dupe(u8, where.file), .line = where.line },
            .message = try std.fmt.allocPrint(a, "Compiler fault in generated {s}:{d}: {s}", .{ where.file, where.line, e.message }),
        };
    };
    var result: Fault = .{
        .cell = here.cell,
        .offset = here.offset,
        .message = try a.dupe(u8, e.message),
        .code = if (e.code) |name| try a.dupe(u8, name) else null,
    };
    if (primary != null) {
        if (e.end) |end| if (end > e.start.?) {
            if (src.origin(end - 1)) |last| {
                if (last.cell == here.cell and last.offset >= here.offset) result.end = last.offset + 1;
            }
        };
        if (related) |other| {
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
    const mapped = try mapFault(a, src, .{ .message = "type", .start = src.starts[0] + src.ranges[0].split }, 1);
    try t.expectEqual(@as(?u32, 11), mapped.offset);
    const bug = try mapFault(a, src, .{ .message = "bad helper", .start = 3 }, 1);
    try t.expectEqualStrings("Compiler fault in generated src/main.bl:1: bad helper", bug.message);
    try t.expect(bug.offset == null and bug.generated.?.line == 1);
}

// Report is host-owned. It grants exactly capacity writable bytes for this
// call. End formatting on the first short write, even inside a collection.
const common =
    \\#[repr(C)]
    \\pub struct __BlazeReport { ptr: *mut u8, capacity: usize, len: usize }
    \\impl std::fmt::Write for __BlazeReport {
    \\    fn write_str(self: &mut Self, s: &str) -> std::fmt::Result {
    \\        let mut n = s.len().min(self.capacity - self.len);
    \\        while !s.is_char_boundary(n) { n -= 1; }
    \\        if n != 0 {
    \\            unsafe { std::ptr::copy_nonoverlapping(s.as_ptr(), self.ptr.add(self.len), n); }
    \\            self.len += n;
    \\        }
    \\        if n == s.len() { Ok(()) } else { Err(std::fmt::Error) }
    \\    }
    \\}
    \\fn __blaze_begin() {}
;
const prelude = common ++ "\n" ++
    \\fn __blaze_show<T: std::fmt::Debug>(report: *mut __BlazeReport, value: &T) {
    \\    use std::fmt::Write;
    \\    let _ = write!(unsafe { &mut *report }, "{:?}", value);
    \\}
    \\fn __blaze_end() {}
    \\pub unsafe extern "C" fn cell(slots: *const *mut u8, report: *mut __BlazeReport) -> u32 {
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
    \\use blaze_session::{Ask, Describe, Sample, Step};
    \\fn __blaze_show<T: Describe>(report: *mut __BlazeReport, value: &T) {
    \\    let out = unsafe { &mut *report };
    \\    let sample = Describe::describe(value, __blaze_ask());
    \\    if sample.report(mut *out).is_err() { out.len = out.capacity + 1; }
    \\}
    \\fn __blaze_end(mut complete: bool) -> Result<(), blaze_rows::Error> {
    \\    complete = true;
    \\    Ok(())
    \\}
    \\pub unsafe extern "C" fn cell(slots: *const *mut u8, report: *mut __BlazeReport) -> u32 {
    \\    use std::fmt::Write;
    \\    let mut complete = false;
    \\    let code = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| __blaze_body(slots, report, &mut complete))) {
    \\        Ok(Ok(())) => if complete { __blaze_success() } else { 1 },
    \\        Ok(Err(e)) => {
    \\            let out = unsafe { &mut *report };
    \\            if write!(out, "{:?}", e).is_err() { out.len = out.capacity + 1; }
    \\            2
    \\        },
    \\        Err(payload) => {
    \\            let out = unsafe { &mut *report };
    \\            out.len = 0;
    \\            let message = if let Some(text) = payload.downcast_ref::<&str>() { *text }
    \\                else if let Some(text) = payload.downcast_ref::<String>() { text.as_str() }
    \\                else { "" };
    \\            if out.write_str(message).is_err() { out.len = out.capacity + 1; }
    \\            1
    \\        },
    \\    };
    \\    let out = unsafe { &mut *report };
    \\    if out.len <= out.capacity && std::__blaze_effects::finish(out).is_err() { out.len = out.capacity + 1; }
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
    try buf.print(a, "Ask {{ path, skip: {d}u64, items: {d}u32, text: {d}u32, depth: {d}u32 }} }}\n", .{ ask.skip, ask.items, ask.text, ask.depth });
    return buf.items;
}

test "rust.live compiler history stops at the host's oldest parent" {
    const t = std.testing;
    var session: Session = .{ .backing = t.allocator, .io = t.io, .dir = "." };
    defer session.deinit();
    const cells: [10]S = @splat("1");
    for (1..cells.len + 1) |n| {
        session.pending = .{ .memory = Arena.init(t.allocator), .cells = cells[0..n], .transient = &.{}, .record = .{} };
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
    try t.expect(std.mem.find(u8, head, "should_not_run") == null);
    try t.expect(std.mem.find(u8, head, "Step::Item(4u64)") != null);
    try t.expect(std.mem.find(u8, head, "18446744073709551615u64") != null);
    const src = try source.body(a, &.{ "side_effect()", "" }, head, &.{}, true, &.{ 7, 8 }, 7);
    const start = std.mem.find(u8, src.text, "__blaze_begin();") orelse return error.TestUnexpectedResult;
    try t.expect(std.mem.find(u8, src.text[start..], "side_effect()") == null);
    try t.expect(std.mem.find(u8, src.text[start..], "__blaze_show(__blaze_report, &r7)") != null);
    try t.expect(src.result == null);
}
