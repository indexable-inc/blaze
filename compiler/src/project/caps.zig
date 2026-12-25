//! A package ceiling rejects code. It never grants runtime access.
const std = @import("std");
const session = @import("../rust/session.zig");
const Product = @import("../rust/mono/mod.zig").Product;
const symbols = @import("../rust/mono/effects/symbols.zig");
const S = []const u8;
const mem = std.mem;
const testing = std.testing;
const mask: u16 = symbols.Set.initMany(&symbols.capabilities).bits.mask;
/// The package calls what it was handed. The package that made it has what that can do.
const given = @import("../rust/mono/effects/mod.zig").given_call;

/// Conservative evidence for a recording header. A known host operation
/// also needs an answer provider. No effect row proves that one was installed.
pub const ReplayAudit = struct {
    host: symbols.Set = .empty,
    unknown: bool = false,

    pub fn warning(audit: ReplayAudit, a: mem.Allocator) !?S {
        var text: std.ArrayList(u8) = .empty;
        defer text.deinit(a);
        for (symbols.capabilities) |effect| {
            if (!audit.host.contains(effect)) continue;
            if (text.items.len != 0) try text.appendSlice(a, ", ");
            try text.appendSlice(a, @tagName(effect));
        }
        if (audit.unknown) {
            if (text.items.len != 0) try text.appendSlice(a, ", ");
            try text.appendSlice(a, "foreign or unresolved calls");
        }
        if (text.items.len == 0) return null;
        return try std.fmt.allocPrint(
            a,
            "Replay cannot verify coverage of {s}. Only answers through a recorded provider can be played back.",
            .{text.items},
        );
    }

    pub fn of(product: *const Product, body: session.Def) ReplayAudit {
        if (product.owners.len != product.capabilities.len) return .{ .unknown = true };
        var seen = false;
        var bits: u16 = 0;
        for (product.owners, product.capabilities) |owner, effects| {
            if (owner != body) continue;
            seen = true;
            bits |= effects;
        }
        var result: ReplayAudit = .{ .unknown = !seen or bits & ~mask != 0 };
        for (symbols.capabilities) |effect| if (bits & bit(effect) != 0) result.host.insert(effect);
        return result;
    }
};

test "session replay separates reachable host effects, opaque calls and missing evidence" {
    const Def = session.Def;
    const body: Def = .{ .crate = 1, .index = 1 };
    const other: Def = .{ .crate = 1, .index = 2 };
    var product = Product{ .owners = &.{ body, other, body } };
    try testing.expect(ReplayAudit.of(&product, body).unknown);
    product.capabilities = &.{ bit(.clock), bit(.network), bit(.files) };
    const audit = ReplayAudit.of(&product, body);
    try testing.expect(!audit.unknown);
    try testing.expect(audit.host.contains(.clock) and audit.host.contains(.files));
    try testing.expect(!audit.host.contains(.network));
    const message = (try audit.warning(testing.allocator)).?;
    defer testing.allocator.free(message);
    try testing.expect(mem.indexOf(u8, message, "files, clock") != null);
    product.capabilities = &.{ 0, 0, 1 << 15 };
    try testing.expect(ReplayAudit.of(&product, body).unknown);
    // An earlier cell may have made what this one calls.
    product.capabilities = &.{ 0, 0, given };
    try testing.expect(ReplayAudit.of(&product, body).unknown);
    try testing.expect(ReplayAudit.of(&product, Def.none).unknown);
}

pub const Limit = struct { package: S, allowed: u16 };

fn bit(effect: symbols.Effect) u16 {
    return symbols.Set.initOne(effect).bits.mask;
}

pub fn touches(a: mem.Allocator, evidence: []const u16) ![]const S {
    var used: u16 = 0;
    for (evidence) |bits| used |= bits;
    var names: std.ArrayList(S) = .empty;
    for (symbols.capabilities) |effect| {
        if (used & bit(effect) != 0) try names.append(a, @tagName(effect));
    }
    if (evidence.len == 0 or used & ~mask != 0) try names.append(a, "unknown");
    return names.items;
}

pub fn parse(text: S) ?Limit {
    const cut = mem.indexOfScalar(u8, text, '=') orelse return null;
    const name = text[0..cut];
    if (name.len == 0 or name[0] == '-') return null;
    for (name) |c| if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_') return null;
    return .{ .package = name, .allowed = parseList(text[cut + 1 ..]) orelse return null };
}

pub fn parseList(list: S) ?u16 {
    if (mem.eql(u8, list, "none")) return 0;
    var allowed: u16 = 0;
    var parts = mem.splitScalar(u8, list, ',');
    while (parts.next()) |word| {
        const effect = std.meta.stringToEnum(symbols.Effect, word) orelse return null;
        const flag = bit(effect);
        if (mask & flag == 0 or allowed & flag != 0) return null;
        allowed |= flag;
    }
    return allowed;
}

pub const Policy = struct {
    limits: []const Limit,
    plan: *const session.Plan,
    root: usize,
    default: ?u16 = null,

    pub fn check(policy: Policy, a: mem.Allocator, product: *const Product, w: *std.Io.Writer) !bool {
        if (policy.limits.len == 0 and policy.default == null) return true;
        if (product.owners.len != product.capabilities.len or product.owners.len == 0) {
            try w.writeAll("missing package capability evidence, refusing to run\n");
            return false;
        }
        // A unit can have many instances. Group once before matching every version of a package.
        const used = try a.alloc(?u16, session.most_crates + 1);
        defer a.free(used);
        @memset(used, null);
        for (product.owners, product.capabilities) |owner, caps| {
            used[owner.crate] = (used[owner.crate] orelse 0) | caps;
        }
        var named: std.StringArrayHashMapUnmanaged(struct { allowed: u16, found: bool = false }) = .empty;
        defer named.deinit(a);
        for (policy.limits) |limit| try named.put(a, limit.package, .{ .allowed = limit.allowed });
        const root = policy.plan.units[policy.root].package;
        for (policy.plan.built, policy.plan.units, 0..) |maybe, unit, index| {
            const crate = maybe orelse continue;
            const id = @backingInt(crate.options.id);
            if (id >= session.most_crates) return error.InvalidCrateOrder;
            // Only linked instances count. A library used by both a script and the program can have host=true.
            const actual = used[id] orelse continue;
            const pkg = unit.package;
            const allowed = if (named.getPtr(pkg.name)) |limit| blk: {
                limit.found = true;
                break :blk limit.allowed;
            } else blk: {
                // The binary and its sibling library share a manifest. Another version can share their name.
                if (index == policy.root or (root.dir.len != 0 and mem.eql(u8, root.dir, pkg.dir))) continue;
                break :blk policy.default orelse continue;
            };
            const denied = actual & ~(allowed & mask) & ~given;
            if (denied == 0) continue;
            try w.print("package {s}@{s} exceeds its capability limit:", .{ pkg.name, pkg.version });
            for (symbols.capabilities) |effect| if (denied & bit(effect) != 0) try w.print(" {s}", .{@tagName(effect)});
            if (denied & ~mask != 0) try w.writeAll(" unknown");
            for (product.owners, product.capabilities, 0..) |owner, caps, i| {
                if (owner.crate != id or caps & denied == 0) continue;
                if (i < product.module.functions.items.len and product.module.functions.items[i].name.len != 0) {
                    try w.print(" (reachable from {s})", .{product.module.functions.items[i].name});
                }
                break;
            }
            try w.writeByte('\n');
            return false;
        }
        for (named.keys(), named.values()) |name, limit| {
            if (limit.found) continue;
            try w.print("no linked functions for package '{s}', check its Cargo package name\n", .{name});
            return false;
        }
        return true;
    }
};

test "pkgs: package capability ceilings accept only distinct named host effects or none" {
    const t = testing;
    try t.expectEqual(0, parse("a-b_2=none").?.allowed);
    try t.expectEqual(mask, parse("a=files,network,clock,environment,process,random").?.allowed);
    for ([_]S{
        "",            "=files",        "a=",    "a=none,clock", "a=random,", "a=unknown",
        "a=allocates", "a=files,files", "a=all", "a/b=clock",
    }) |bad| {
        try t.expect(parse(bad) == null);
    }
}

test "pkgs: package limits cover every linked version and reject unknown or missing evidence" {
    const t = testing;
    const Crate = @import("../rust/names/crate.zig").Crate;
    var first: Crate = undefined;
    var second: Crate = undefined;
    first.options.id = @fromBackingInt(5);
    second.options.id = @fromBackingInt(8);
    var units: [2]@import("../rust/package/mod.zig").Unit = undefined;
    units[0].package = .{ .name = "demo", .version = "1" };
    units[1].package = .{ .name = "demo", .version = "2" };
    var built = [_]?*const Crate{ &first, &second };
    const plan = session.Plan{ .units = &units, .built = &built, .needed = &.{}, .ns = &.{}, .instructions = &.{} };
    const policy = Policy{ .limits = &.{parse("demo=files").?}, .plan = &plan, .root = 0 };
    var out: std.Io.Writer.Allocating = .init(t.allocator);
    defer out.deinit();
    var product = Product{ .owners = &.{
        .{ .index = 0, .crate = 5 },
        .{ .index = 0, .crate = 8 },
        .{ .index = 1, .crate = 8 },
    } };
    try t.expect(!try policy.check(t.allocator, &product, &out.writer));
    product.capabilities = &.{ 0, bit(.files), 0 };
    try t.expect(try policy.check(t.allocator, &product, &out.writer));
    // To call what it was handed is no capability of its own. Whoever made that has it.
    product.capabilities = &.{ 0, bit(.files), given };
    try t.expect(try policy.check(t.allocator, &product, &out.writer));
    product.capabilities = &.{ 0, bit(.files), bit(.network) };
    try t.expect(!try policy.check(t.allocator, &product, &out.writer));
    try t.expect(mem.indexOf(u8, out.written(), "demo@2") != null);
    try t.expect(mem.indexOf(u8, out.written(), "network") != null);
    product.capabilities = &.{ 0, 0, 1 << 15 };
    try t.expect(!try policy.check(t.allocator, &product, &out.writer));
    try t.expect(mem.indexOf(u8, out.written(), "unknown") != null);
    const default = Policy{ .limits = &.{}, .plan = &plan, .root = 0, .default = 0 };
    try t.expect(!try default.check(t.allocator, &product, &out.writer));
    // A same-named dependency is still limited. A sibling library from the root manifest is exempt.
    units[0].package.dir = "root";
    units[1].package.dir = "other";
    units[1].host = true;
    product.capabilities = &.{ bit(.process), bit(.files), 0 };
    try t.expect(!try default.check(t.allocator, &product, &out.writer));
    units[1].package = units[0].package;
    try t.expect(try default.check(t.allocator, &product, &out.writer));
    try t.expect(!try policy.check(t.allocator, &product, &out.writer));
    const unmatched = Policy{ .limits = &.{parse("other=none").?}, .plan = &plan, .root = 0 };
    try t.expect(!try unmatched.check(t.allocator, &product, &out.writer));
}
