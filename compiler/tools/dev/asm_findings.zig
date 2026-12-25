//! Where two programs that do the same differ in quality, the biggest difference first.
//!
//! All time goes into findings that do not overlap: functions of the system by what they do, which are sure to be the
//! same on both sides, and the regions that asm_match.zig paired. Code without a partner counts for the nearest pair
//! around it, by loops and by calls. So a function that one side inlined and the other calls falls into the same
//! region on both sides, and nothing is left out.
const std = @import("std");
const arm = @import("asm_arm64.zig");
const facts = @import("asm_facts.zig");
const flow = @import("asm_flow.zig");
const matching = @import("asm_match.zig");
const same = @import("asm_same.zig").same;
const weighing = @import("asm_weight.zig");
const S = []const u8;
const Allocator = std.mem.Allocator;
const ArrayList = std.ArrayList;
const Facts = facts.Facts;
const Program = flow.Program;
const Side = matching.Side;
const Waste = facts.Waste;
const assert = std.debug.assert;
const mem = std.mem;
const testing = std.testing;
const AutoArrayHashMapUnmanaged = std.AutoArrayHashMapUnmanaged;
const enums = std.enums;
const fmt = std.fmt;

/// Findings and places below this share of a program's time are left out.
const share_min = 0.005;
const share_guess_min = 1e-5;
/// Of a cause: below this part of the region it is not one.
const cause_min = 0.03;
const spots_shown = 3;
const proof_max = 6;
/// A call and its return, the frame, and what the caller must keep.
const call_instructions = 10;
/// The model has every value at hand and every branch guessed. A region where it is so many times as fast as the whole
/// program waits for something that the code does not show.
const waits_min = 2.5;
/// Instructions in a turn up to which the chain through turns is believed: in a longer one guessed branches cut it, and
/// nothing here knows where.
const tight_max = 64;

pub const Input = struct {
    side: Side,
    weights: weighing.Weights,
    /// Measured, or null.
    cycles: ?f64,
    instructions: ?f64,
    /// The standard error of the cycles, as a share of them.
    spread: f64 = 0,
};

/// What functions of the system do. The two programs may come to different ones for the same purpose.
pub const Purpose = enum {
    allocation,
    copy,
    compare,
    clear,
    memory_pages,
    other_system,

    pub fn text(purpose: Purpose) S {
        return switch (purpose) {
            .allocation => "allocating and freeing memory",
            .copy => "copying memory (memmove)",
            .compare => "comparing memory (memcmp)",
            .clear => "clearing memory (memset)",
            .memory_pages => "getting pages from the system",
            .other_system => "other functions of the system",
        };
    }

    fn of(name: S) Purpose {
        const words = [_]struct { S, Purpose }{
            .{ "memmove", .copy },                  .{ "memcpy", .copy },          .{ "memcmp", .compare },
            .{ "bcmp", .compare },                  .{ "memset", .clear },         .{ "bzero", .clear },
            .{ "madvise", .memory_pages },          .{ "mach_vm", .memory_pages }, .{ "mach_msg", .memory_pages },
            .{ "kernelrpc", .memory_pages },        .{ "mmap", .memory_pages },    .{ "munmap", .memory_pages },
            .{ "xzm", .allocation },                .{ "malloc", .allocation },    .{ "calloc", .allocation },
            .{ "free", .allocation },               .{ "nano", .allocation },      .{ "szone", .allocation },
            .{ "tiny", .allocation },               .{ "mfm", .allocation },       .{ "Malloc", .allocation },
            // The allocator asks for the time, and in these programs little else does.
            .{ "mach_absolute_time", .allocation },
        };
        for (words) |word| if (mem.find(u8, name, word[0]) != null) return word[1];
        return .other_system;
    }
};

/// A place in one program where time goes.
pub const Spot = struct {
    function: u32,
    loop: ?u32,
    /// Of the program's time, in this loop or function alone.
    share: f64,
    facts: Facts,
    /// Where most samples in it are, and which part of its samples: `null` without a run.
    hottest: ?struct { insn: u32, part: f32 },
};

pub const Cause = struct {
    text: S,
    waste: ?Waste = null,
    /// The place that has the most of the waste.
    most: ?Facts = null,
    /// The part of the region's time that would go. The first is what the model of the core says, which sees work
    /// done side by side as free. The second is the share of its instructions.
    low: f64,
    high: f64,
    proof: []const u32 = &.{},
};

pub const Finding = struct {
    what: union(enum) {
        purpose: Purpose,
        /// An index into the pairs.
        pair: u32,
    },
    /// Cycles, or the static estimate.
    a: f64,
    b: f64,
    /// Of 100 differences by chance 95 are smaller, by the number of samples and by how runs differ.
    noise: f64,
    sure: f64,
    spots: [2][]const Spot = .{ &.{}, &.{} },
    /// For functions of the system: the places that call them most.
    callers: [2][]const Caller = .{ &.{}, &.{} },
    outside: [2][]const Named = .{ &.{}, &.{} },
    causes: []Cause = &.{},
    /// Both hottest places are the pair itself, so that a turn or an item of the one is one of the other.
    comparable: bool = false,
    /// The code is the same but for its registers.
    same_code: bool = false,
    /// Instructions in a cycle that the model gives A's side, where the whole program is far from that.
    model_pace: ?f64 = null,

    pub fn gap(finding: Finding) f64 {
        return finding.a - finding.b;
    }
};

pub const Caller = struct { insn: u32, share: f64 };

/// A function of the system.
pub const Named = struct { name: S, share: f64 };

/// Instructions that a program runs, by what they are for.
pub const Mix = struct {
    all: f64 = 0,
    waste: enums.EnumArray(Waste, f64) = .initFill(0),
    counts: enums.EnumArray(facts.Count, f64) = .initFill(0),

    fn add(mix: *Mix, one: Facts, instructions: f64) void {
        if (one.turn.instructions == 0) return;
        mix.all += instructions;
        const turns = instructions / one.turn.instructions;
        for (enums.values(Waste)) |waste| mix.waste.getPtr(waste).* += turns * one.runs(waste);
        for (enums.values(facts.Count)) |kind| mix.counts.getPtr(kind).* += turns * one.counts.get(kind);
    }

    fn scale(mix: *Mix, by: f64) void {
        mix.all *= by;
        for (enums.values(Waste)) |waste| mix.waste.getPtr(waste).* *= by;
        for (enums.values(facts.Count)) |kind| mix.counts.getPtr(kind).* *= by;
    }
};

pub const Report = struct {
    measured: bool,
    cycles: [2]f64,
    instructions: ?[2]f64,
    spread: [2]f64,
    /// The larger loss first.
    findings: []const Finding,
    mix: [2]Mix,
    matches: matching.Matches,
    /// Places with time but no partner of their own.
    alone: [2][]const Spot,
};

const Place = struct { function: u32, loop: ?u32 };

const Team = struct {
    a: Allocator,
    side: Side,
    weights: weighing.Weights,
    /// Of the whole program.
    cycles: f64,
    /// Measured instructions in a cycle of the whole program.
    pace: ?f64,
    known: std.AutoHashMapUnmanaged(Place, Facts) = .empty,
    blocks: std.AutoHashMapUnmanaged(u32, []const f32) = .empty,

    fn seen(team: *Team, function: u32) !?[]const f32 {
        if (!team.weights.measured) return null;
        const entry = try team.blocks.getOrPut(team.a, function);
        if (!entry.found_existing) entry.value_ptr.* = try team.weights.blocks(team.a, team.side.p.*, function);
        return entry.value_ptr.*;
    }

    fn factsAt(team: *Team, place: Place) !Facts {
        if (team.known.get(place)) |known| return known;
        const found = try facts.factsOf(team.a, team.side.p, place.function, place.loop, try team.seen(place.function));
        try team.known.put(team.a, place, found);
        return found;
    }

    /// Instructions for this share of the time, if it runs as fast as the estimate.
    fn instructionsIn(team: *Team, place: Place, share: f64) !f64 {
        const turn = (try team.factsAt(place)).turn;
        if (turn.cycles == 0) return 0;
        return share * team.cycles * turn.instructions / turn.cycles;
    }
};

/// What one side does in one finding.
const Region = struct {
    share: f64 = 0,
    places: AutoArrayHashMapUnmanaged(Place, f64) = .empty,
    callers: AutoArrayHashMapUnmanaged(u32, f64) = .empty,
    /// Functions of the system.
    outside: std.StringArrayHashMapUnmanaged(f64) = .empty,
    /// Its share of all samples, by the run that they are from.
    by_run: []f64 = &.{},

    fn add(region: *Region, a: Allocator, team: *const Team, stack: weighing.Stack) !void {
        const share = stack.weight / team.weights.total;
        region.share += share;
        if (team.weights.runs.len == 0) return;
        if (region.by_run.len == 0) {
            region.by_run = try a.alloc(f64, team.weights.runs.len);
            @memset(region.by_run, 0);
        }
        region.by_run[stack.run] += share;
    }
};

const Regions = struct {
    purposes: enums.EnumArray(Purpose, Region),
    pairs: []Region,
    all: AutoArrayHashMapUnmanaged(Place, f64) = .empty,
};

pub fn analyse(a: Allocator, inputs: [2]Input, options: matching.Options) !Report {
    const measured = inputs[0].weights.measured;
    assert(measured == inputs[1].weights.measured);
    var teams: [2]Team = undefined;
    for (&teams, inputs) |*team, input| team.* = .{
        .a = a,
        .side = input.side,
        .weights = input.weights,
        .cycles = input.cycles orelse input.weights.total,
        .pace = if (input.instructions) |ran| ran / input.cycles.? else null,
    };
    var matched = options;
    if (measured) matched.heat = .{
        .a = try inputs[0].weights.heat(a, inputs[0].side),
        .b = try inputs[1].weights.heat(a, inputs[1].side),
        .ratio = @floatCast(teams[0].cycles / teams[1].cycles),
    };
    const matches = try matching.match(a, inputs[0].side, inputs[1].side, matched);
    var regions: [2]Regions = undefined;
    for (&regions, &teams, [2][]const ?u32{ matches.a, matches.b }) |*to, *team, pairs| {
        to.* = try divide(a, team, pairs, matches.pairs.len);
    }
    var report: Report = .{
        .measured = measured,
        .cycles = .{ teams[0].cycles, teams[1].cycles },
        .instructions = if (inputs[0].instructions) |one| .{ one, inputs[1].instructions.? } else null,
        .spread = .{ inputs[0].spread, inputs[1].spread },
        .findings = &.{},
        .mix = .{ .{}, .{} },
        .matches = matches,
        .alone = .{ &.{}, &.{} },
    };
    report.findings = try findings(a, &teams, &regions, matches, report);
    for (&report.mix, &teams, regions, 0..) |*mix, *team, region, i| {
        mix.* = try mixOf(team, region.all);
        const own = mix.all;
        const outside = outsideShare(region);
        // The model says how instructions divide over kinds, the counter how many there are.
        if (report.instructions) |all| if (own > 0) mix.scale(all[i] * (1 - outside) / own);
    }
    for (&report.alone, &teams, regions, [2][]const ?u32{ matches.a, matches.b }) |*to, *team, region, pairs| {
        to.* = try aloneIn(a, team, region.all, pairs);
    }
    return report;
}

fn outsideShare(region: Regions) f64 {
    var sum: f64 = 0;
    for (enums.values(Purpose)) |purpose| sum += region.purposes.get(purpose).share;
    return @min(0.99, sum);
}

fn bump(a: Allocator, map: anytype, key: anytype, by: f64) !void {
    const entry = try map.getOrPut(a, key);
    if (!entry.found_existing) entry.value_ptr.* = 0;
    entry.value_ptr.* += by;
}

/// Gives each stack to one finding.
fn divide(a: Allocator, team: *Team, pairs: []const ?u32, count: usize) !Regions {
    const list = try a.alloc(Region, count);
    @memset(list, .{});
    var out: Regions = .{ .purposes = .initFill(.{}), .pairs = list };
    if (team.weights.total == 0) return out;
    for (team.weights.stacks) |stack| {
        const share = stack.weight / team.weights.total;
        if (stack.outside) |name| {
            const region = out.purposes.getPtr(.of(name));
            try region.add(a, team, stack);
            try bump(a, &region.outside, name, share);
            if (stack.places.len > 0) try bump(a, &region.callers, stack.places[0].insn, share);
            continue;
        }
        if (stack.places.len == 0) continue;
        const top = stack.places[0];
        const place: Place = .{ .function = team.side.parts[top.part].function, .loop = top.loop };
        try bump(a, &out.all, place, share);
        const region = &list[nearest(team.side, stack.places, pairs) orelse continue];
        try region.add(a, team, stack);
        try bump(a, &region.places, place, share);
    }
    return out;
}

/// The first pair on the way out of loops and up the calls.
fn nearest(side: Side, places: []const weighing.Place, pairs: []const ?u32) ?u32 {
    for (places) |place| {
        var at: ?u32 = place.part;
        while (at) |part| : (at = side.around(part)) if (pairs[part]) |pair| return pair;
    }
    return null;
}

fn instructionsOf(team: *Team, region: Region) !f64 {
    var sum: f64 = 0;
    var it = region.places.iterator();
    while (it.next()) |entry| sum += try team.instructionsIn(entry.key_ptr.*, entry.value_ptr.*);
    return sum;
}

fn mixOf(team: *Team, places: AutoArrayHashMapUnmanaged(Place, f64)) !Mix {
    var mix: Mix = .{};
    var it = places.iterator();
    while (it.next()) |entry| {
        if (entry.value_ptr.* < 0.5 * share_min) continue;
        const instructions = try team.instructionsIn(entry.key_ptr.*, entry.value_ptr.*);
        mix.add(try team.factsAt(entry.key_ptr.*), instructions);
    }
    return mix;
}

fn findings(
    a: Allocator,
    teams: *[2]Team,
    regions: *[2]Regions,
    matches: matching.Matches,
    report: Report,
) ![]const Finding {
    var out: ArrayList(Finding) = .empty;
    for (enums.values(Purpose)) |purpose| {
        const one = regions[0].purposes.get(purpose);
        const other = regions[1].purposes.get(purpose);
        if (@max(one.share, other.share) < share_min) continue;
        try out.append(a, .{
            .what = .{ .purpose = purpose },
            .a = one.share * report.cycles[0],
            .b = other.share * report.cycles[1],
            .noise = noiseOf(teams, .{ one, other }, report),
            .sure = 1,
            .callers = .{ try callersOf(a, teams[0].side.p, one), try callersOf(a, teams[1].side.p, other) },
            .outside = .{ try namedOf(a, one), try namedOf(a, other) },
        });
    }
    for (matches.pairs, 0..) |pair, i| {
        const one = regions[0].pairs[i];
        const other = regions[1].pairs[i];
        // Without a run the share says little, and the two loops themselves say which is the better one.
        const least: f64 = if (!report.measured and teams[0].side.parts[pair.a].isLoop())
            share_guess_min
        else
            share_min;
        if (@max(one.share, other.share) < least) continue;
        var finding: Finding = .{
            .what = .{ .pair = @intCast(i) },
            .a = one.share * report.cycles[0],
            .b = other.share * report.cycles[1],
            .noise = noiseOf(teams, .{ one, other }, report),
            .sure = pair.sure,
            .spots = .{ try spotsOf(a, &teams[0], one.places, least), try spotsOf(a, &teams[1], other.places, least) },
        };
        finding.same_code = try same(a, teams[0].side, pair.a, teams[1].side, pair.b);
        finding.comparable = isOwn(teams[0], finding.spots[0], pair.a) and isOwn(teams[1], finding.spots[1], pair.b);
        if (!report.measured) byItems(&finding);
        if (!finding.same_code) finding.causes = try causesOf(a, teams, one, other, finding, pair);
        try waits(&teams[0], one, &finding);
        try out.append(a, finding);
    }
    mem.sort(Finding, out.items, {}, struct {
        fn before(_: void, x: Finding, y: Finding) bool {
            // Only without a run: there the weights are weak, and a difference between two loops that do the same for
            // each item stands without them.
            const one = x.noise == 0 and x.comparable and x.gap() > 0;
            const other = y.noise == 0 and y.comparable and y.gap() > 0;
            if (one != other) return one;
            return x.gap() > y.gap();
        }
    }.before);
    return out.items;
}

/// Notes where the model is far too fast for this program.
fn waits(team: *Team, region: Region, finding: *Finding) !void {
    const pace = team.pace orelse return;
    if (region.share == 0) return;
    const model = try instructionsOf(team, region) / (region.share * team.cycles);
    if (model <= waits_min * pace) return;
    finding.model_pace = model;
    // What the model counts is only a part of this time, and so is what it would save.
    for (finding.causes) |*cause| cause.low *= pace / model;
}

/// Without a run both loops of a pair are taken to handle the same bytes.
fn byItems(finding: *Finding) void {
    if (!finding.comparable) return;
    const x = finding.spots[0][0].facts;
    const y = finding.spots[1][0].facts;
    const one = x.step() orelse return;
    const other = y.step() orelse return;
    if (x.turn.cycles == 0) return;
    const per_byte = [2]f64{
        x.turn.cycles / @as(f64, @floatFromInt(one.stride)),
        y.turn.cycles / @as(f64, @floatFromInt(other.stride)),
    };
    finding.b = finding.a * per_byte[1] / per_byte[0];
}

fn isOwn(team: Team, spots: []const Spot, part: u32) bool {
    if (spots.len == 0) return false;
    return team.side.partOf(spots[0].function, spots[0].loop) == part;
}

/// 95 of 100 such differences by chance are smaller: of a share counted from samples, and of the cycles from run to
/// run.
fn noiseOf(teams: *const [2]Team, regions: [2]Region, report: Report) f64 {
    if (!report.measured) return 0;
    var sum: f64 = 0;
    for (teams, regions, report.cycles, report.spread) |team, region, cycles, spread| {
        const by_count = @sqrt(region.share * (1 - region.share) / team.weights.total);
        const share = cycles * @max(by_count, betweenRuns(region, team.weights));
        const by_run = cycles * region.share * spread;
        sum += share * share + by_run * by_run;
    }
    const least = @min(teams[0].weights.runs.len, teams[1].weights.runs.len);
    if (least < 2) return 2 * @sqrt(sum);
    // Student's 95%: from few runs the spread itself is not well known.
    return (2 + 4.7 / std.math.pow(f64, @floatFromInt(least - 1), 1.2)) * @sqrt(sum);
}

/// The standard error of a region's share by how it differs from run to run.
fn betweenRuns(region: Region, weights: weighing.Weights) f64 {
    const count: f64 = @floatFromInt(region.by_run.len);
    if (region.by_run.len < 2) return 0;
    var sum: f64 = 0;
    for (region.by_run, weights.runs) |part, all| {
        // Without this run's length: how much of the run the region took, against the mean.
        const off = part * weights.total - region.share * all;
        sum += off * off;
    }
    return @sqrt(sum * count / (count - 1)) / weights.total;
}

fn namedOf(a: Allocator, region: Region) ![]const Named {
    var out: ArrayList(Named) = .empty;
    var it = region.outside.iterator();
    while (it.next()) |entry| try out.append(a, .{ .name = entry.key_ptr.*, .share = entry.value_ptr.* });
    mem.sort(Named, out.items, {}, struct {
        fn before(_: void, x: Named, y: Named) bool {
            return x.share > y.share;
        }
    }.before);
    return out.items[0..@min(out.items.len, spots_shown)];
}

fn callersOf(a: Allocator, p: *const Program, region: Region) ![]const Caller {
    // Calls in one function count together, at the busiest of them.
    var by_function: AutoArrayHashMapUnmanaged(u32, struct { insn: u32, most: f64, sum: f64 }) = .empty;
    var it = region.callers.iterator();
    while (it.next()) |entry| {
        const function = p.functionOf(entry.key_ptr.*) orelse continue;
        const known = try by_function.getOrPut(a, function);
        if (!known.found_existing) known.value_ptr.* = .{ .insn = 0, .most = 0, .sum = 0 };
        known.value_ptr.sum += entry.value_ptr.*;
        if (entry.value_ptr.* <= known.value_ptr.most) continue;
        known.value_ptr.most = entry.value_ptr.*;
        known.value_ptr.insn = entry.key_ptr.*;
    }
    var out: ArrayList(Caller) = .empty;
    for (by_function.values()) |one| try out.append(a, .{ .insn = one.insn, .share = one.sum });
    mem.sort(Caller, out.items, {}, struct {
        fn before(_: void, x: Caller, y: Caller) bool {
            return x.share > y.share;
        }
    }.before);
    return out.items[0..@min(out.items.len, spots_shown)];
}

fn spotsOf(
    a: Allocator,
    team: *Team,
    places: AutoArrayHashMapUnmanaged(Place, f64),
    least: f64,
) ![]const Spot {
    var out: ArrayList(Spot) = .empty;
    var it = places.iterator();
    while (it.next()) |entry| {
        if (entry.value_ptr.* < least) continue;
        try out.append(a, .{
            .function = entry.key_ptr.function,
            .loop = entry.key_ptr.loop,
            .share = entry.value_ptr.*,
            .facts = try team.factsAt(entry.key_ptr.*),
            .hottest = null,
        });
    }
    mem.sort(Spot, out.items, {}, struct {
        fn before(_: void, x: Spot, y: Spot) bool {
            return x.share > y.share;
        }
    }.before);
    const shown = out.items[0..@min(out.items.len, spots_shown)];
    if (team.weights.measured) for (shown) |*spot| try hottestOf(a, team, spot);
    return shown;
}

fn hottestOf(a: Allocator, team: *Team, spot: *Spot) !void {
    var hits: AutoArrayHashMapUnmanaged(u32, f64) = .empty;
    var sum: f64 = 0;
    for (team.weights.stacks) |stack| {
        if (stack.places.len == 0 or stack.outside != null) continue;
        const top = stack.places[0];
        if (team.side.parts[top.part].function != spot.function or top.loop != spot.loop) continue;
        try bump(a, &hits, top.insn, 1);
        sum += 1;
    }
    var most: f64 = 0;
    for (hits.keys(), hits.values()) |insn, count| {
        if (count > most) {
            most = count;
            spot.hottest = .{ .insn = insn, .part = @floatCast(count / sum) };
        }
    }
}

fn aloneIn(
    a: Allocator,
    team: *Team,
    places: AutoArrayHashMapUnmanaged(Place, f64),
    pairs: []const ?u32,
) ![]const Spot {
    var left: AutoArrayHashMapUnmanaged(Place, f64) = .empty;
    var it = places.iterator();
    while (it.next()) |entry| {
        const place = entry.key_ptr.*;
        if (pairs[team.side.partOf(place.function, place.loop)] != null) continue;
        try left.put(a, place, entry.value_ptr.*);
    }
    var all: ArrayList(Spot) = .empty;
    it = left.iterator();
    while (it.next()) |entry| if (entry.value_ptr.* >= share_min) try all.append(a, .{
        .function = entry.key_ptr.function,
        .loop = entry.key_ptr.loop,
        .share = entry.value_ptr.*,
        .facts = try team.factsAt(entry.key_ptr.*),
        .hottest = null,
    });
    mem.sort(Spot, all.items, {}, struct {
        fn before(_: void, x: Spot, y: Spot) bool {
            return x.share > y.share;
        }
    }.before);
    return all.items;
}

/// What A does in the region that B does not, with what each would save.
fn causesOf(
    a: Allocator,
    teams: *[2]Team,
    one: Region,
    other: Region,
    finding: Finding,
    pair: matching.Pair,
) ![]Cause {
    if (finding.spots[0].len == 0) return &.{};
    var out: ArrayList(Cause) = .empty;
    if (finding.spots[1].len > 0) {
        const x = finding.spots[0][0].facts;
        const y = finding.spots[1][0].facts;
        try shapes(a, teams[0].side.p, x, y, finding.comparable, &out);
    }
    try calls(a, teams, one, pair, &out);
    const mix = [2]Mix{ try mixOf(&teams[0], one.places), try mixOf(&teams[1], other.places) };
    for (enums.values(Waste)) |waste| {
        const here = mix[0].waste.get(waste);
        const there = mix[1].waste.get(waste);
        if (mix[0].all == 0 or here <= there) continue;
        const excess = (here - there) / mix[0].all;
        if (excess < 0.3 * cause_min) continue;
        const cost = try costOf(a, &teams[0], one, waste);
        // Only so much of it as the other side does not have.
        const low = cost.saved * (here - there) / here;
        if (@max(low, excess) < cause_min) continue;
        try out.append(a, .{
            .waste = waste,
            .most = cost.most,
            .text = waste.text(),
            .low = low,
            .high = @max(low, excess),
            .proof = first(cost.most.waste.get(waste)),
        });
    }
    mem.sort(Cause, out.items, {}, struct {
        fn before(_: void, p: Cause, q: Cause) bool {
            return p.low + p.high > q.low + q.high;
        }
    }.before);
    return out.items;
}

fn first(list: []const u32) []const u32 {
    return list[0..@min(list.len, proof_max)];
}

/// The part of a region's time that a waste costs by the model, and the place that has the most of it.
fn costOf(a: Allocator, team: *Team, region: Region, waste: Waste) !struct { saved: f64, most: Facts } {
    var saved: f64 = 0;
    var most: ?Facts = null;
    var many: f64 = 0;
    var it = region.places.iterator();
    while (it.next()) |entry| {
        if (entry.value_ptr.* < 0.5 * share_min) continue;
        const place = try team.factsAt(entry.key_ptr.*);
        if (place.runs(waste) == 0 or place.turn.cycles == 0) continue;
        const less = try place.without(a, team.side.p, place.waste.get(waste));
        saved += entry.value_ptr.* * @max(0, 1 - less.cycles / place.turn.cycles);
        const ran = try team.instructionsIn(
            entry.key_ptr.*,
            entry.value_ptr.*,
        ) * place.runs(waste) / place.turn.instructions;
        if (ran <= many) continue;
        many = ran;
        most = place;
    }
    return .{ .saved = saved / region.share, .most = most.? };
}

/// Differences in how the hottest loops are built.
fn shapes(a: Allocator, p: *const Program, x: Facts, y: Facts, comparable: bool, out: *ArrayList(Cause)) !void {
    if (x.loop == null or y.loop == null) return;
    if (x.width == 0 and y.width > 0) {
        if (perItem(x, y)) |saved| {
            const why = try blocker(a, p, x);
            try out.append(a, .{
                .text = try fmt.allocPrint(a, "B works on {d} bytes at once with vectors and A on one item. {s}", .{
                    y.width, why.text,
                }),
                .low = if (why.may_end_early) 0 else saved,
                .high = saved,
                .proof = why.proof,
            });
        }
    }
    if (x.counts.get(.divide) > y.counts.get(.divide)) {
        const by = if (x.divides_by) |n|
            try fmt.allocPrint(a, " by the constant {d}, which a multiplication can do", .{n})
        else
            "";
        const proof = try find(a, p, x, isDivision);
        const less = try x.without(a, p, proof);
        const saved = @max(0, 1 - less.cycles / x.turn.cycles);
        if (saved > cause_min) try out.append(a, .{
            .text = try fmt.allocPrint(a, "a real division in each turn{s}", .{by}),
            .low = saved,
            .high = saved,
            .proof = proof,
        });
    }
    const explained = out.items.len > 0 or hasWaste(x, x.turn.links);
    const tight = x.turn.instructions <= tight_max and x.turn.chain > 1.2 * x.turn.ports;
    const slower = perItemCycles(x, y) > 1.2 * perItemCycles(y, x);
    if (comparable and tight and slower and !explained) {
        const high = 1 - perItemCycles(y, x) / perItemCycles(x, y);
        try out.append(a, .{
            .text = try fmt.allocPrint(
                a,
                "each turn waits {d:.1} cycles for a chain of results through the last turn",
                .{
                    x.turn.chain,
                },
            ),
            .low = @min(high, 1 - x.turn.ports / x.turn.cycles),
            .high = high,
            .proof = first(x.turn.links),
        });
    }
    if (comparable and x.width == y.width) {
        if (x.step()) |one| {
            if (y.step()) |two| {
                if (two.stride >= 2 * one.stride) if (perItem(x, y)) |saved| try out.append(a, .{
                    .text = try fmt.allocPrint(a, "B handles {d} bytes in a turn and A {d}", .{
                        two.stride,
                        one.stride,
                    }),
                    .low = saved,
                    .high = saved,
                });
            }
        }
    }
}

/// Functions that A calls in each turn of a loop and B has in the loop itself.
fn calls(a: Allocator, teams: *[2]Team, one: Region, pair: matching.Pair, out: *ArrayList(Cause)) !void {
    const x = try pairFacts(&teams[0], pair.a) orelse return;
    const y = try pairFacts(&teams[1], pair.b) orelse return;
    const more = x.counts.get(.call) - y.counts.get(.call);
    if (more < 0.5) return;
    const p = teams[0].side.p;
    const function = p.functions[x.function];
    var proof: ArrayList(u32) = .empty;
    var below: f64 = 0;
    for (function.calls) |call| {
        const block = Program.blockOf(function, call.at).?;
        if (x.shares.of(block) == 0 or call.to != .function) continue;
        const callee: Place = .{ .function = call.to.function, .loop = null };
        // Only what no other pair took: a function that both sides call is a pair of its own.
        if (!one.places.contains(callee)) continue;
        try proof.append(a, call.at);
        below += (try teams[0].factsAt(callee)).turn.instructions;
    }
    if (proof.items.len == 0) return;
    const part = @min(0.9, more * call_instructions / @max(1, x.turn.instructions + below));
    try out.append(a, .{
        .text = try fmt.allocPrint(a, "A calls {d:.1} functions in each turn and B {d:.1}, so B has them inlined", .{
            x.counts.get(.call), y.counts.get(.call),
        }),
        .low = 0,
        .high = part,
        .proof = first(proof.items),
    });
}

/// Of the pair itself, if it is a loop.
fn pairFacts(team: *Team, index: u32) !?Facts {
    const part = team.side.parts[index];
    if (!part.isLoop()) return null;
    return try team.factsAt(.{ .function = part.function, .loop = part.loops[0] });
}

fn hasWaste(x: Facts, insns: []const u32) bool {
    for (enums.values(Waste)) |waste| {
        for (insns) |insn| if (mem.findScalar(u32, x.waste.get(waste), insn) != null) return true;
    }
    return false;
}

/// Cycles for each item, where an item has the same size on both sides.
fn perItemCycles(x: Facts, y: Facts) f64 {
    const bytes: u32 = @min(eachOf(x), eachOf(y));
    return x.turn.cycles / x.items(bytes);
}

/// Bytes of one item of what the loop walks over.
pub fn eachOf(x: Facts) u32 {
    if (x.lane > 0) return x.lane;
    const stream = x.step() orelse return 1;
    return @max(1, stream.each);
}

/// The part of the time that A would save at B's cost for an item.
fn perItem(x: Facts, y: Facts) ?f64 {
    if (x.step() == null or y.step() == null) return null;
    const saved = 1 - perItemCycles(y, x) / perItemCycles(x, y);
    return if (saved > cause_min) saved else null;
}

const Why = struct {
    text: S,
    proof: []const u32 = &.{},
    /// So that it may turn less often than a loop that goes to the end.
    may_end_early: bool = false,
};

/// What in a loop keeps a compiler from using vectors.
fn blocker(a: Allocator, p: *const Program, x: Facts) !Why {
    const function = p.functions[x.function];
    for ([_]Waste{ .bounds_check, .overflow_check, .other_check }) |waste| {
        const list = x.waste.get(waste);
        if (list.len > 0) return .{
            .text = try fmt.allocPrint(a, "What stops A: {s} inside the loop, a way out in each turn", .{waste.text()}),
            .proof = first(list),
        };
    }
    if (x.counts.get(.call) > 0) return .{ .text = "What stops A: a call inside the loop" };
    var exits: ArrayList(u32) = .empty;
    const loop = function.loops[x.loop.?];
    for (loop.blocks) |block| {
        for (function.blocks[block].next) |to| {
            if (!loop.holds(to)) try exits.append(a, function.blocks[block].end - 1);
        }
    }
    if (exits.items.len > 1) return .{
        .text = "What stops A: more than one way out of the loop. It may stop before the end, and then it does less than B",
        .proof = first(exits.items),
        .may_end_early = true,
    };
    const floats = try find(a, p, x, isFloatSum);
    if (floats.len > 0) return .{
        .text = "What stops A: a sum of floating-point numbers, which must keep its order",
        .proof = floats,
    };
    if (x.waste.get(.stack).len > 0) return .{
        .text = "What stops A: the sum or the counter is kept on the stack",
        .proof = first(x.waste.get(.stack)),
    };
    return .{ .text = "Nothing in the loop forbids it", .proof = first(x.turn.links) };
}

fn isFloatSum(insn: arm.Insn) bool {
    return insn.is("fadd") or insn.is("fmadd");
}

fn isDivision(insn: arm.Insn) bool {
    return insn.cost.unit == .divide or insn.cost.unit == .float_divide;
}

fn find(a: Allocator, p: *const Program, x: Facts, wanted: *const fn (arm.Insn) bool) ![]const u32 {
    var out: ArrayList(u32) = .empty;
    const function = p.functions[x.function];
    for (x.shares.blocks) |block| {
        for (function.blocks[block].first..function.blocks[block].end) |i| {
            if (wanted(p.insns[i])) try out.append(a, @intCast(i));
        }
    }
    return first(out.items);
}

test "a share that differs from run to run is less sure than the number of samples says" {
    const weights: weighing.Weights = .{
        .stacks = &.{},
        .total = 4000,
        .measured = true,
        .runs = &.{ 1000, 1000, 2000 },
    };
    // 10% of each run, however long it was.
    var steady = [_]f64{ 0.025, 0.025, 0.05 };
    try testing.expectApproxEqAbs(0, betweenRuns(.{ .share = 0.1, .by_run = &steady }, weights), 1e-9);
    // 16%, 4% and 10%: 60 samples too many and 60 too few.
    var moving = [_]f64{ 0.04, 0.01, 0.05 };
    try testing.expectApproxEqAbs(0.026, betweenRuns(.{ .share = 0.1, .by_run = &moving }, weights), 0.0001);
}
