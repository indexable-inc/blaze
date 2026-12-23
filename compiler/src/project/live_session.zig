//! One outstanding module at a time. The host commits only after the entry
//! returned zero in a process it can keep. Failed children own all their writes.
const std = @import("std");
const cell = @import("../rust/mono/cell.zig");
const source = @import("../rust/live_source.zig");
const driver = @import("live_build.zig");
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
        const transient = try a.alloc(bool, index);
        if (s.current) |state| {
            for (state.cells, cells[0..old]) |prev, *dest| dest.* = try a.dupe(u8, prev);
            @memcpy(transient[0..old], state.transient);
            @memcpy(numbers[0..old], state.numbers);
        }
        cells[old] = try a.dupe(u8, input);
        transient[old] = false;
        s.abandon();
        const before: cell.Record = if (s.current) |state| state.record else .{};
        const serial = try std.math.add(u64, s.serial, 1);
        const path = try std.fs.path.join(a, &.{ s.dir, try std.fmt.allocPrint(a, "cell-{d}.dylib", .{serial}) });
        var render = false;
        while (true) {
            var scratch = Arena.init(s.backing);
            defer scratch.deinit();
            const temp = scratch.allocator();
            const src = (if (s.cli)
                source.body(temp, cells, cli_prelude, transient, true, numbers)
            else
                source.generateWithTransient(temp, cells, prelude, transient)) catch |err| {
                if (err == error.OutOfMemory) return err;
                const faults = try a.alloc(Fault, 1);
                const why: S = if (err == error.InvalidCellSyntax)
                    try source.syntaxMessage(a, input, s.cli)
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
            if (s.base == null) s.base = try driver.Base.open(s.backing, s.io);
            const retry_temporary = !transient[old] and src.result != null;
            const repairs: ?driver.Repairs = if (render) null else if (rows) |dest| .{ .rows = dest, .input = input, .src = src, .retry_temporary = retry_temporary } else null;
            const errors = try driver.build(&s.base.?.lib, temp, s.backing, s.io, src.text, &product, s.dir, path, s.cli, repairs);
            if (errors.len != 0) {
                if (retry_temporary and errors[0].temporary) {
                    transient[old] = true;
                    continue;
                }
                // Some displays consume their input (for example a lazy scan).
                // Try Show only for a fault in the generated Debug call, before
                // executing anything. Keep the statements before the tail.
                if (s.cli and !render and src.result != null and errors.len == 1) {
                    const r = src.ranges[old];
                    const end = src.starts[old] + r.inserted + r.len;
                    if (errors[0].start) |at| {
                        if (at >= end and at < (std.mem.findPos(u8, src.text, end, "__blaze_end(") orelse end)) {
                            cells[old] = try std.fmt.allocPrint(a, "{s}let r{d} = ::blaze_rows::Show::show({{ {s}\n}})?;", .{ input[0..r.split], numbers[old], input[r.split..] });
                            render = true;
                            continue;
                        }
                    }
                }
                const faults = try a.alloc(Fault, errors.len);
                for (errors, faults) |e, *fault| {
                    const here = locate(src, e.start, index);
                    const other = if (here != index) index else locate(src, e.related, index);
                    fault.* = .{
                        .message = try a.dupe(u8, e.message),
                        .cell = here,
                        .code = if (e.code) |name| try a.dupe(u8, name) else null,
                        .end = if (e.end) |pos| src.offset(here - 1, pos) else null,
                        .offset = if (e.start) |pos| src.offset(here - 1, pos) else null,
                        .related = if (other != here) other else null,
                        .related_offset = if (e.related) |pos| src.offset(other - 1, pos) else null,
                    };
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
            s.pending = .{ .memory = memory, .cells = cells, .numbers = numbers, .transient = transient, .record = record };
            return .{ .ready = .{ .path = path, .new_slots = record.slots[before.slots.len..], .bindings = record.bindings, .shown = shown, .type_name = type_name, .size = plan.shown_size } };
        }
    }
};

fn locate(src: source.Source, pos: ?u32, current: u32) u32 {
    const byte = pos orelse return current;
    var i = current;
    while (i > 0) : (i -= 1) if (src.starts[i - 1] <= byte) return i;
    return current;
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
    \\fn __blaze_show<T: std::fmt::Debug>(report: *mut __BlazeReport, value: &T) {
    \\    use std::fmt::Write;
    \\    let out = unsafe { &mut *report };
    \\    if writeln!(out, "{:?}", value).is_err() { out.len = out.capacity + 1; }
    \\}
    \\fn __blaze_end(mut complete: bool) -> Result<(), blaze_rows::Error> {
    \\    complete = true;
    \\    Ok(())
    \\}
    \\pub unsafe extern "C" fn cell(slots: *const *mut u8, report: *mut __BlazeReport) -> u32 {
    \\    let mut complete = false;
    \\    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| __blaze_body(slots, report, &mut complete))) {
    \\        Ok(Ok(())) => if complete { 0 } else { 1 },
    \\        Ok(Err(e)) => { eprintln!("{:?}", e); 1 },
    \\        Err(_) => 1,
    \\    }
    \\}
;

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
