//! Serialize the allocation check's input while the worker still owns it.
//! A checker must decode the bytes itself, including moves outside SSA ranges.
const std = @import("std");
const check = @import("regalloc_check.zig");
const Trace = @import("../ir/explain.zig").Trace;
const W = std.Io.Writer;

fn json(w: *W, v: anytype) !void {
    try std.json.Stringify.value(v, .{}, w);
}

pub fn save(
    t: *Trace,
    in: check.Input,
    decoder: anytype,
    units: anytype,
    cuts: []const u32,
    patches: check.Patches,
) error{OutOfMemory}!void {
    var out: W.Allocating = .init(t.arena.allocator());
    encode(&out.writer, in, decoder, units, cuts, patches) catch return error.OutOfMemory;
    t.machine = out.written();
}

fn encode(w: *W, in: check.Input, decoder: anytype, units: anytype, cuts: []const u32, patches: check.Patches) !void {
    try w.writeAll(",\"homes\":{\"frame\":");
    try json(w, .{
        .entry_sp = in.entry_sp,
        .incoming = in.incoming,
        .gap = in.gap,
        .base = in.frame,
        .body_end = in.body_end,
        .end = in.end,
    });
    try w.writeAll(",\"locations\":");
    try json(w, in.locs);
    try w.writeAll(",\"vectors\":");
    try json(w, in.vectors);
    try w.writeAll(",\"ranges\":[");
    for (in.marks, 0..) |m, k| {
        const end = if (k + 1 < in.marks.len) in.marks[k + 1].pos else in.body_end;
        if (k > 0) try w.writeByte(',');
        try json(w, .{ m.inst, m.pos, end, m.extra });
    }
    try w.writeAll("],\"starts\":");
    try json(w, in.starts);
    try w.writeAll(",\"jumps\":");
    try json(w, in.jumps);
    try w.writeAll(",\"landings\":");
    try json(w, in.landings);
    try w.writeAll(",\"moves\":[");
    var pos: u32 = 0;
    var first = true;
    while (pos < in.end) {
        const step = decoder.decode(pos) orelse break;
        switch (step.kind) {
            .move, .load, .store, .push, .pop => {
                if (!first) try w.writeByte(',');
                first = false;
                try json(w, .{
                    pos,        step.next, step.kind,  step.rd, step.rd2, step.a, step.b, step.base,
                    step.index, step.disp, step.width,
                });
            },
            else => {},
        }
        pos = step.next;
    }
    try w.writeAll("],\"decoded\":");
    try json(w, pos);
    try w.writeAll(",\"relocations\":");
    try json(w, in.patches);
    try w.writeAll(",\"cuts\":");
    try json(w, cuts);
    try w.writeAll(",\"units\":[");
    for (units, 0..) |v, i| {
        if (i != 0) try w.writeByte(',');
        try json(w, v);
    }
    try w.writeAll("]},\"relocations\":");
    try json(w, patches);
}
