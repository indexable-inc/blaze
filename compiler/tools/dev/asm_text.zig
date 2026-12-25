//! The findings of asm_findings.zig as text for a reader, and as rows for a program.
const std = @import("std");
const arm = @import("asm_arm64.zig");
const facts = @import("asm_facts.zig");
const findings = @import("asm_findings.zig");
const flow = @import("asm_flow.zig");
const weighing = @import("asm_weight.zig");
const matching = @import("asm_match.zig");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Finding = findings.Finding;
const Program = flow.Program;
const Report = findings.Report;
const Spot = findings.Spot;
const mem = std.mem;

pub const Writer = struct {
    a: Allocator,
    out: ArrayList(u8) = .empty,
    sides: [2]matching.Side,
    names: [2]S,
    report: Report,

    pub fn say(w: *Writer, comptime format: S, args: anytype) !void {
        try w.out.print(w.a, format, args);
    }

    /// `sum_rows+0x40 (rows.bl:31, 0x100000dac)`.
    pub fn place(w: *Writer, side: usize, insn: u32) !S {
        const p = w.sides[side].p;
        const one = p.insns[insn];
        const function = p.functions[p.functionOf(insn) orelse return w.fmt("0x{x}", .{one.addr})];
        const from = one.addr - p.insns[function.first].addr;
        const name = if (function.names.len > 0) try matching.readable(w.a, function.names[0].name) else null;
        const line = if (one.line > 0) try w.fmt("{s}, ", .{std.fs.path.basename(p.lines[one.line])}) else "";
        const known = name orelse return w.fmt("{s}0x{x}", .{ line, one.addr });
        if (from == 0) return w.fmt("{s} ({s}0x{x})", .{ known, line, one.addr });
        return w.fmt("{s}+0x{x} ({s}0x{x})", .{ known, from, line, one.addr });
    }

    fn fmt(w: *Writer, comptime format: S, args: anytype) !S {
        return std.fmt.allocPrint(w.a, format, args);
    }

    pub fn text(w: *Writer, most: usize) !S {
        try w.totals();
        const total = w.report.cycles[0] - w.report.cycles[1];
        var number: usize = 0;
        var chance: ?Finding = null;
        for (w.report.findings) |finding| {
            if (!w.matters(finding, finding.gap())) continue;
            if (finding.gap() < finding.noise) {
                chance = chance orelse finding;
                continue;
            }
            number += 1;
            if (number <= most) try w.entry(finding, number, total);
        }
        if (number == 0) {
            if (w.report.measured)
                try w.say("\nNo part of A is slower than its partner in B by more than chance.\n", .{})
            else
                try w.say("\nNo loop or function of A with a sure partner looks slower than that partner.\n", .{});
            const known = 1 - @max(shareOf(w.report.alone[0]), shareOf(w.report.alone[1]));
            if (!w.report.measured and known < 0.5) try w.say(
                "But only {d:.0}% of the code by weight has a sure partner. With --run the time tells parts from each other.\n",
                .{100 * known},
            );
            if (chance) |finding| {
                try w.say("The largest difference, which more runs (--runs) may or may not confirm:\n", .{});
                try w.entry(finding, 1, total);
            }
        }
        if (number > most) {
            try w.say("\n{d} smaller findings are left out: --top {d} shows them.\n", .{ number - most, number });
        }
        try w.wins();
        try w.mix();
        try w.alone();
        return w.out.items;
    }

    /// Whether a difference is worth a line.
    fn matters(w: *Writer, finding: Finding, gap: f64) bool {
        // A weight without a run is too weak to hide that a loop is worse than its partner.
        if (!w.report.measured and finding.comparable) return gap >= 0.1 * @max(finding.a, finding.b);
        return gap >= 0.01 * w.report.cycles[0];
    }

    fn totals(w: *Writer) !void {
        const r = w.report;
        const p = [2]*const Program{ w.sides[0].p, w.sides[1].p };
        try w.say("A {s}\nB {s}\n", .{ w.names[0], w.names[1] });
        try w.say("code     {d:.0} KB : {d:.0} KB, {d} : {d} instructions in the file\n", .{
            kb(p[0].image.textSize()), kb(p[1].image.textSize()), p[0].insns.len, p[1].insns.len,
        });
        const ran = r.instructions orelse {
            try w.say(
                \\No --run: every weight below is a guess from loops and calls ({d} items for each loop), and time is
                \\an estimate for {s}. The order can be wrong.
                \\
            , .{ weighing.items_guess, arm.machine });
            return;
        };
        const ratio = r.cycles[0] / r.cycles[1];
        try w.say("cycles   {d:.1}M : {d:.1}M, A takes {d:.2} times as long (+-{d:.1}% : {d:.1}%)\n", .{
            r.cycles[0] / 1e6, r.cycles[1] / 1e6, ratio, 200 * r.spread[0], 200 * r.spread[1],
        });
        const more = ran[0] / ran[1];
        const pace = [2]f64{ ran[0] / r.cycles[0], ran[1] / r.cycles[1] };
        try w.say("run      {d:.1}M : {d:.1}M instructions, {d:.2} times as many, {d:.1} : {d:.1} in a cycle. ", .{
            ran[0] / 1e6, ran[1] / 1e6, more, pace[0], pace[1],
        });
        if (ratio < 1.03) return w.say("A is not slower.\n", .{});
        if (more <= 1.01) return w.say("A runs no more instructions: it waits more.\n", .{});
        const by_count = @min(1, @log(more) / @log(ratio));
        try w.say("{d:.0}% of the gap is more instructions and {d:.0}% slower ones.\n", .{
            100 * by_count, 100 * (1 - by_count),
        });
    }

    fn entry(w: *Writer, finding: Finding, number: usize, total: f64) !void {
        const all = w.report.cycles[0];
        try w.say("\n{d}. ", .{number});
        const loss = 100 * finding.gap() / all;
        const noise = 100 * finding.noise / all;
        if (w.report.measured) {
            // Of a gap that is hardly there everything would be a large share.
            if (total > 0.05 * all) try w.say("{d:.0}% of the gap, ", .{100 * finding.gap() / total});
            try w.say("{d:.1}% (+-{d:.1}) of A's time: ", .{ loss, noise });
        } else if (finding.comparable and finding.b > 0)
            try w.say("est. {d:.1} times as slow: ", .{finding.a / finding.b})
        else
            try w.say("est. {d:.0}% of A's time: ", .{loss});
        try w.subject(finding);
        if (finding.what == .pair and finding.same_code) try w.say(
            " The code is the same up to its registers: it runs more often, or is placed worse, or this is chance.",
            .{},
        ) else if (finding.what == .pair and !finding.comparable) try w.say(
            " Counted with it is code inside or below that has no sure partner of its own:",
            .{},
        );
        try w.say("\n", .{});
        for (0..2) |side| try w.sideOf(finding, side);
        if (finding.model_pace) |model| try w.say(
            "   A waits: the model gives this code {d:.1} instructions in a cycle and the whole program ran {d:.1}. Much of " ++
                "the time is\n   then likely memory that is not in the cache or branches guessed wrong, which no cause below removes.\n",
            .{ model, w.report.instructions.?[0] / all },
        );
        if (w.report.measured and total > 0 and finding.gap() > 1.3 * total) try w.say(
            "   This is more than the whole gap: B does a part of this work elsewhere (see where A is faster), or the match " ++
                "is wrong.\n",
            .{},
        );
        for (finding.causes[0..@min(3, finding.causes.len)], 0..) |cause, i| {
            try w.say("   {s} {s}", .{ if (i == 0) "Likely cause:" else "Also:", cause.text });
            if (cause.most) |spot| {
                try w.say(", {d:.1} of {d:.0} instructions in each {s} of {s}", .{
                    spot.runs(cause.waste.?),
                    spot.turn.instructions,
                    if (spot.loop != null) "turn" else "call",
                    try w.place(0, spot.headOf(w.sides[0].p)),
                });
            }
            try w.say(". Without it A saves ", .{});
            if (cause.high - cause.low < 0.02)
                try w.say("est. {d:.0}% here.\n", .{100 * cause.high})
            else
                try w.say("est. {d:.0}% to {d:.0}% here.\n", .{ 100 * cause.low, 100 * cause.high });
            for (cause.proof) |insn| try w.instruction(0, insn);
        }
        if (finding.what == .pair and !finding.same_code and finding.causes.len == 0) {
            try w.say("   No cause found in the code: look at the hottest instructions.\n", .{});
        }
        try w.agreement(finding);
    }

    fn subject(w: *Writer, finding: Finding) !void {
        switch (finding.what) {
            .purpose => |purpose| try w.say("{s}, {d:.1}M : {d:.1}M cycles.", .{
                purpose.text(), finding.a / 1e6, finding.b / 1e6,
            }),
            .pair => |i| {
                const pair = w.report.matches.pairs[i];
                const loop = w.sides[0].parts[pair.a].isLoop();
                try w.say("the {s} {s}, in B {s} ({d:.0}% sure).", .{
                    if (loop) "loop" else "function",
                    try w.place(0, headOf(w.sides[0], pair.a)),
                    try w.place(1, headOf(w.sides[1], pair.b)),
                    100 * pair.sure,
                });
            },
        }
    }

    fn sideOf(w: *Writer, finding: Finding, side: usize) !void {
        const letter = "AB"[side];
        for (finding.callers[side]) |caller| {
            const p = w.sides[side].p;
            const called = if (p.callAt(p.functions[p.functionOf(caller.insn).?], caller.insn)) |to|
                p.importOf(to)
            else
                null;
            try w.say("   {c} {d:4.1}% from {s}{s}{s}\n", .{
                letter,                                       100 * caller.share, try w.place(side, caller.insn),
                if (called != null) ", which calls " else "", called orelse "",
            });
        }
        for (finding.outside[side], 0..) |one, i| {
            if (i == 0) try w.say("   {c} in ", .{letter});
            try w.say("{s}{s} {d:.1}%", .{ if (i == 0) "" else ", ", one.name, 100 * one.share });
            if (i + 1 == finding.outside[side].len) try w.say("\n", .{});
        }
        for (finding.spots[side]) |spot| {
            const p = w.sides[side].p;
            try w.say("   {c} {d:4.1}% {s} {s}: {s}\n", .{
                letter,
                100 * spot.share,
                if (spot.loop != null) "loop" else "function",
                try w.place(side, spot.facts.headOf(p)),
                try w.describe(spot),
            });
            const hot = spot.hottest orelse continue;
            if (hot.part < 0.2) continue;
            try w.say("          {d:.0}% of its samples stand at", .{100 * hot.part});
            try w.instruction(side, hot.insn);
            // A store waits for nothing but its page.
            if (hot.part > 0.6 and p.insns[hot.insn].kind == .store and spot.facts.turn.cycles >= 3) try w.say(
                "          A store that takes so long is likely the first use of a page, which counts as allocation elsewhere.\n",
                .{},
            );
        }
    }

    /// What one turn, or one call, does.
    fn describe(w: *Writer, spot: Spot) !S {
        const one = spot.facts;
        const unit = if (spot.loop != null) "a turn" else "a call";
        var out: ArrayList(u8) = .empty;
        if (one.step() != null) {
            const each = findings.eachOf(one);
            const items = one.items(each);
            try out.print(w.a, "{d:.0} item{s} of {d} byte{s} {s}, ", .{
                items, if (items == 1) "" else "s", each, if (each == 1) "" else "s", unit,
            });
        }
        if (one.width > 0) try out.print(w.a, "vectors of {d} bytes, ", .{one.width}) else if (spot.loop != null) {
            try out.appendSlice(w.a, "no vectors, ");
        }
        try out.print(w.a, "{d:.0} instructions, est. {d:.1} cycles {s}", .{
            one.turn.instructions,
            one.turn.cycles,
            unit,
        });
        if (one.step() != null) try out.print(w.a, " and {d:.2} an item", .{
            one.turn.cycles / one.items(findings.eachOf(one)),
        });
        try out.appendSlice(w.a, if (one.turn.chain > one.turn.ports)
            " (a chain of results)"
        else
            try w.fmt(" ({s})", .{limitOf(one.turn.busiest)}));
        const kinds = [_]struct { facts.Count, S }{
            .{ .check, "check" },     .{ .stack, "stack use" }, .{ .call, "call" },
            .{ .divide, "division" }, .{ .load, "load" },       .{ .store, "store" },
        };
        for (kinds) |kind| {
            const n = one.counts.get(kind[0]);
            if (n >= 0.5) try out.print(w.a, ", {d:.0} {s}{s}", .{ n, kind[1], if (n < 1.5) "" else "s" });
        }
        return out.items;
    }

    /// Whether the estimate says what the clock says.
    fn agreement(w: *Writer, finding: Finding) !void {
        if (!w.report.measured or !finding.comparable or finding.b == 0) return;
        const x = finding.spots[0][0].facts;
        const y = finding.spots[1][0].facts;
        if (y.turn.cycles == 0) return;
        const each: u32 = @min(findings.eachOf(x), findings.eachOf(y));
        const both = x.step() != null and y.step() != null;
        const one = x.turn.cycles / if (both) x.items(each) else 1;
        const other = y.turn.cycles / if (both) y.items(each) else 1;
        const said = one / other;
        const was = finding.a / finding.b;
        try w.say("   Measured {d:.1} times as slow, estimated {d:.1}{s}\n", .{
            was, said,
            if (@max(said / was, was / said) > 1.5)
                ". They disagree: a miss in the cache, a branch guessed wrong, or more turns than the partner has."
            else
                ".",
        });
    }

    fn instruction(w: *Writer, side: usize, insn: u32) !void {
        const one = w.sides[side].p.insns[insn];
        try w.say("          0x{x}  {s} {s}\n", .{ one.addr, one.op, one.args });
    }

    fn wins(w: *Writer) !void {
        var i = w.report.findings.len;
        var said: usize = 0;
        while (i > 0 and said < 3) {
            i -= 1;
            const finding = w.report.findings[i];
            // Without a run only two loops themselves say anything.
            if (!w.report.measured and !finding.comparable) continue;
            if (-finding.gap() < finding.noise or !w.matters(finding, -finding.gap())) continue;
            if (said == 0) try w.say("\nWhere A is faster:\n", .{});
            said += 1;
            if (w.report.measured)
                try w.say("   {d:.1}% of A's time: ", .{-100 * finding.gap() / w.report.cycles[0]})
            else
                try w.say("   est. {d:.1} times as fast: ", .{finding.b / finding.a});
            try w.subject(finding);
            try w.say("\n", .{});
        }
    }

    /// This needs no partners, so it holds for all of the code.
    fn mix(w: *Writer) !void {
        const m = w.report.mix;
        if (m[0].all == 0 or m[1].all == 0) return;
        const unit: S = if (w.report.instructions != null) "M" else "";
        const by: f64 = if (w.report.instructions != null) 1e6 else m[0].all / 100;
        try w.say("\nInstructions by kind over the whole run (est. from {s}), the most in excess first:\n", .{
            if (w.report.measured) "samples" else "the guess, in percent of A's",
        });
        const Row = struct { name: S, a: f64, b: f64 };
        var rows: ArrayList(Row) = .empty;
        for (std.enums.values(facts.Waste)) |waste| {
            try rows.append(w.a, .{ .name = waste.text(), .a = m[0].waste.get(waste), .b = m[1].waste.get(waste) });
        }
        const counts = [_]struct { facts.Count, S }{
            .{ .load, "loads" },         .{ .store, "stores" },             .{ .branch, "branches" },
            .{ .select, "selects" },     .{ .call, "calls" },               .{ .divide, "divisions" },
            .{ .vector, "vector work" }, .{ .multiply, "multiplications" },
        };
        for (counts) |kind| {
            try rows.append(w.a, .{ .name = kind[1], .a = m[0].counts.get(kind[0]), .b = m[1].counts.get(kind[0]) });
        }
        mem.sort(Row, rows.items, {}, struct {
            fn before(_: void, x: Row, y: Row) bool {
                return x.a - x.b > y.a - y.b;
            }
        }.before);
        try w.say("   {d:8.1}{s} : {d:8.1}{s}  all of the program's own code\n", .{
            m[0].all / by,
            unit,
            m[1].all / by,
            unit,
        });
        for (rows.items) |row| {
            if (@max(row.a, row.b) < 0.01 * @max(m[0].all, m[1].all)) continue;
            try w.say("   {d:8.1}{s} : {d:8.1}{s}  {s}\n", .{ row.a / by, unit, row.b / by, unit, row.name });
        }
    }

    fn alone(w: *Writer) !void {
        for (0..2) |side| {
            const spots = w.report.alone[side];
            if (spots.len == 0) continue;
            try w.say("\nWithout a sure partner: {d:.0}% of {c}'s time, counted above for the pair around it.\n", .{
                100 * shareOf(spots), "AB"[side],
            });
            for (spots[0..@min(spots.len, 8)]) |spot| {
                const p = w.sides[side].p;
                try w.say("   {d:4.1}% {s} {s}{s}\n", .{
                    100 * spot.share,
                    if (spot.loop != null) "loop" else "function",
                    try w.place(side, spot.facts.headOf(p)),
                    if (side == 0) try w.nearest(spot) else "",
                });
            }
        }
    }

    pub fn json(w: *Writer) !S {
        const r = w.report;
        const total = r.cycles[0] - r.cycles[1];
        var rows: ArrayList(JsonFinding) = .empty;
        for (r.findings) |finding| try rows.append(w.a, .{
            .what = switch (finding.what) {
                .purpose => |purpose| purpose.text(),
                .pair => |i| try w.fmt("{s} | {s}", .{
                    try w.place(0, headOf(w.sides[0], r.matches.pairs[i].a)),
                    try w.place(1, headOf(w.sides[1], r.matches.pairs[i].b)),
                }),
            },
            .share_of_gap = if (total > 0) finding.gap() / total else null,
            .share_of_a = finding.gap() / r.cycles[0],
            .noise = finding.noise / r.cycles[0],
            .sure = finding.sure,
            .same_code = finding.same_code,
            .model_pace = finding.model_pace,
            .cycles = .{ finding.a, finding.b },
            .places = .{ try w.jsonPlaces(0, finding.spots[0]), try w.jsonPlaces(1, finding.spots[1]) },
            .causes = try w.jsonCauses(finding.causes),
        });
        const whole = .{
            .measured = r.measured,
            .programs = w.names,
            .cycles = r.cycles,
            .instructions = r.instructions,
            .findings = rows.items,
            .kinds = try w.jsonKinds(),
            .without_partner = .{ try w.jsonPlaces(0, r.alone[0]), try w.jsonPlaces(1, r.alone[1]) },
        };
        return w.fmt("{s}\n", .{try std.json.Stringify.valueAlloc(w.a, whole, .{ .whitespace = .indent_1 })});
    }

    fn jsonKinds(w: *Writer) ![]const JsonKind {
        var out: ArrayList(JsonKind) = .empty;
        const m = w.report.mix;
        for (std.enums.values(facts.Waste)) |waste| {
            const both = [2]f64{ m[0].waste.get(waste), m[1].waste.get(waste) };
            try out.append(w.a, .{ .kind = @tagName(waste), .instructions = both });
        }
        for (std.enums.values(facts.Count)) |count| {
            const both = [2]f64{ m[0].counts.get(count), m[1].counts.get(count) };
            try out.append(w.a, .{ .kind = @tagName(count), .instructions = both });
        }
        return out.items;
    }

    fn jsonPlaces(w: *Writer, side: usize, spots: []const Spot) ![]const JsonPlace {
        const out = try w.a.alloc(JsonPlace, spots.len);
        for (out, spots) |*to, spot| to.* = .{
            .place = try w.place(side, spot.facts.headOf(w.sides[side].p)),
            .share = spot.share,
            .cycles_a_turn = spot.facts.turn.cycles,
            .instructions_a_turn = spot.facts.turn.instructions,
            .bytes_a_turn = if (spot.facts.step()) |stream| stream.stride else null,
            .vector_bytes = spot.facts.width,
        };
        return out;
    }

    fn jsonCauses(w: *Writer, causes: []const findings.Cause) ![]const JsonCause {
        const out = try w.a.alloc(JsonCause, causes.len);
        for (out, causes) |*to, cause| {
            const proof = try w.a.alloc(S, cause.proof.len);
            for (proof, cause.proof) |*line, i| {
                const insn = w.sides[0].p.insns[i];
                line.* = try w.fmt("0x{x} {s} {s}", .{ insn.addr, insn.op, insn.args });
            }
            to.* = .{ .text = cause.text, .saves_low = cause.low, .saves_high = cause.high, .proof = proof };
        }
        return out;
    }

    fn nearest(w: *Writer, spot: Spot) !S {
        const near = w.report.matches.near[w.sides[0].partOf(spot.function, spot.loop)] orelse return "";
        if (near.sure < 0.1) return "";
        return w.fmt(", perhaps {s} ({d:.0}%)", .{ try w.place(1, headOf(w.sides[1], near.b)), 100 * near.sure });
    }
};

fn kb(bytes: u64) f64 {
    return @as(f64, @floatFromInt(bytes)) / 1024;
}

pub fn headOf(side: matching.Side, index: u32) u32 {
    const part = side.parts[index];
    const function = side.p.functions[part.function];
    if (!part.isLoop()) return function.first;
    return function.blocks[function.loops[part.loops[0]].head].first;
}

fn limitOf(unit: arm.Unit) S {
    return switch (unit) {
        .width => "as many as the core decodes",
        .integer, .flag => "integer units are full",
        .multiply => "multipliers are full",
        .divide, .float_divide => "the divider is full",
        .load => "loads are full",
        .store => "stores are full",
        .vector => "vector units are full",
        .to_vector, .to_integer => "moves between integer and vector registers",
        .branch, .taken => "branches",
        .single => "one of a kind of unit",
    };
}

/// One finding, with addresses in place of indexes.
const JsonPlace = struct {
    place: S,
    share: f64,
    cycles_a_turn: f32,
    instructions_a_turn: f32,
    bytes_a_turn: ?u32,
    vector_bytes: u8,
};
const JsonKind = struct { kind: S, instructions: [2]f64 };
const JsonCause = struct { text: S, saves_low: f64, saves_high: f64, proof: []const S };
const JsonFinding = struct {
    what: S,
    share_of_gap: ?f64,
    share_of_a: f64,
    noise: f64,
    sure: f64,
    same_code: bool,
    /// Set where the model is far faster than the program: then the time is in waiting.
    model_pace: ?f64,
    cycles: [2]f64,
    places: [2][]const JsonPlace,
    causes: []const JsonCause,
};

fn shareOf(spots: []const Spot) f64 {
    var sum: f64 = 0;
    for (spots) |spot| sum += spot.share;
    return sum;
}
