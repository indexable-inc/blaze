//! Prefix type constructors, digits for parameters. A rule is its head
//! followed by its obligations, at most two, each after a space.
const std = @import("std");
const ids = @import("../../ids.zig");
const defs = @import("../../names/defs.zig");
const q = @import("../query.zig");
const ty = @import("../ty.zig");
const match = @import("../match.zig");
const infer = @import("../infer.zig");
const root = @import("root.zig");
const Def = ids.Def;
const T = ty.Term;
const debug = std.debug;
const mem = std.mem;
const testing = std.testing;

pub fn id(c: u8) Def {
    return .fromRaw(c);
}

const params = [_]q.Generics.Param{
    .{ .name = .empty, .def = id('0'), .sort = .ty },
    .{ .name = .empty, .def = id('1'), .sort = .ty },
};

fn gens(n: usize) q.Generics {
    return .{ .parent = null, .start = 0, .own = params[0..n], .has_self = false, .late_regions = 0 };
}

const Row = struct {
    g: q.Generics = gens(0),
    tr: q.Trait = .{ .items = &.{}, .flags = .{} },
    im: ?q.Impl = null,
    private_to: ?ids.Crate = null,
    lang: ?q.LangItem = null,
    bound: [2]T = .{ .err, .err },
    value: ?T = null,
    sig: ?q.Signature = null,
};
pub const World = struct {
    ts: ty.Types,
    rows: [192]Row = @splat(.{}),
    end: u8 = 128,

    pub fn init(_: mem.Allocator, ts: ty.Types) World {
        return .{ .ts = ts };
    }

    pub fn deinit(_: *World) void {}

    pub fn setup(w: *World) !void {
        for ("ABCDEFGHIJKLMNOPQRSTUVWXYZ") |c| {
            w.rows[c].g = gens(if (contains("FGBNUQHR", c)) 2 else 1);
            w.rows[c].g.has_self = true;
        }
        for ("ISCLNTUDP", [_]q.LangItem{
            .iterator, .sized,        .copy, .clone, .@"fn", .tuple_trait, .unsize,
            .destruct, .fn_ptr_trait,
        }) |c, l| {
            w.rows[c].lang = l;
        }
        w.rows['A'].tr.flags.auto = true;
        w.rows['Q'].lang = .fn_once;
        w.rows['Q'].tr.items = &.{comptime id('=')};
        w.rows['='].lang = .fn_once_output;
        w.rows['='].g = gens(2);
        w.rows['E'].lang = .future_trait;
        w.rows['H'].lang = .async_fn;
        w.rows['R'].lang = .coroutine;
        w.rows['V'].lang = .freeze;
        w.rows['V'].tr.flags.auto = true;
        w.rows['Y'].bound[0] = try w.goal("X0");
        w.rows['Z'].bound[0] = try w.goal("Y0");
        w.rows['J'].tr.items = &.{comptime id('@')};
        w.rows['@'].g = gens(1);
        w.rows['@'].bound[0] = try w.goal("I%0");
        w.rows['m'].g = gens(1);
        w.rows['!'].value = try w.parse("&r");
        w.rows['#'].value = try w.parse("0");
        w.rows['$'].value = try w.parse("0");
        for ("hkj") |c| {
            const input = try w.parse(if (c == 'k') "'x" else "x");
            const tys = try w.ts.list(&.{ .of(.ty, input), .of(.ty, if (c == 'j') try w.parse("p") else .bool) });
            w.rows[c].sig = .{
                .regions = @intFromBool(c == 'k'),
                .sig = try w.ts.make(.{ .sig = .{ .tys = tys, .flags = .{}, .abi = .empty } }),
                .constness = .not,
                .has_self = false,
            };
        }
        for ([_][]const u8{
            "Ii",  "Im0 I0", "J0 I0", "F00",   "Fbi",      "G01 F10",
            "B00", "Bbi",    "O0 L0", "Lb",    "N&01 N01", "-An",
            "Xb",  "Yb",     "Zb",    "W0 W0",
        }) |rule| try w.add(rule);
    }

    fn contains(text: []const u8, c: u8) bool {
        return mem.indexOfScalar(u8, text, c) != null;
    }

    pub fn add(w: *World, rule: []const u8) !void {
        const r = &w.rows[w.end];
        var it = mem.tokenizeScalar(u8, rule, ' ');
        const h = w.ts.get(try w.goal(it.next().?)).is_trait;
        r.im = .{
            .trait = .{
                .def = h.trait,
                .args = h.args,
                .polarity = h.polarity,
                .constness = h.constness,
                .any_lifetimes = try @import("../outlives.zig").takesAny(w.ts, h.args),
            },
            .self = w.ts.items(h.args)[0].term(),
            .items = if (h.trait == id('J')) &.{comptime id('$')} else &.{},
            .has_defaults = false,
        };
        for (&r.bound) |*b| b.* = try w.goal(it.next() orelse break);
        if (it.next() != null) return error.BadRule;
        r.g = gens(if (contains(rule, '1')) 2 else if (contains(rule, '0')) 1 else 0);
        w.end += 1;
    }

    fn read(w: *World, src: *[]const u8) anyerror!T {
        const c = src.*[0];
        src.* = src.*[1..];
        const ts = w.ts;
        return switch (c) {
            '0', '1' => ts.make(.{ .param = .{ .index = c - '0', .name = .empty } }),
            'x' => .i32,
            'y' => .bool,
            's' => .prim(.str),
            'u' => .unit,
            'v' => .never,
            'i', 'n', 'r', 'b' => ts.make(.{ .adt = .{ .def = id(c), .args = .no_args } }),
            'm' => ts.make(.{ .adt = .{ .def = id(c), .args = try w.single(src) } }),
            '%' => ts.make(.{ .alias = .{ .kind = .projection, .def = id('@'), .args = try w.single(src) } }),
            't' => ts.make(.{ .tuple = .{ .elems = try w.single(src) } }),
            'a' => ts.make(.{ .slice = .{ .elem = try w.read(src) } }),
            'g', 'p', 'c' => ts.make(.{ .coroutine = .{ .def = id(c), .args = .no_args } }),
            'l' => ts.make(.{ .array = .{
                .elem = try w.read(src),
                .len = try ts.make(.{ .ct_int = .{ .ty = .usize, .w0 = 4, .w1 = 0, .w2 = 0, .w3 = 0 } }),
            } }),
            'h', 'k', 'j' => ts.make(.{ .closure = .{ .def = id(c), .args = .no_args } }),
            'f' => ts.make(.{ .fn_ptr = .{ .regions = 0, .sig = w.rows['h'].sig.?.sig } }),
            '&', '*', '\'' => ts.make(.{ .ref = .{
                .ty = try w.read(src),
                .region = if (c == '\'') try ts.make(.{ .re_bound = .{ .depth = 0, .index = 0 } }) else .re_erased,
                .mutability = if (c == '*') .mut else .not,
            } }),
            'd' => blk: {
                const p = try ts.make(.{ .exists_trait = .{ .trait = id(src.*[0]), .args = .no_args } });
                src.* = src.*[1..];
                break :blk ts.make(.{ .dynamic = .{
                    .regions = 0,
                    .preds = try ts.list(&.{.of(.ty, p)}),
                    .region = .re_erased,
                } });
            },
            else => error.BadType,
        };
    }

    fn single(w: *World, src: *[]const u8) !T {
        return w.ts.list(&.{.of(.ty, try w.read(src))});
    }

    pub fn parse(w: *World, text: []const u8) !T {
        var src = text;
        const out = try w.read(&src);
        if (src.len != 0) return error.BadType;
        return out;
    }

    pub fn goal(w: *World, text: []const u8) !T {
        const condition: ty.Constness = switch (text[0]) {
            '+' => .const_,
            '?' => .maybe,
            else => .not,
        };
        const pos: usize = @intFromBool(text[0] == '-' or condition != .not);
        const c = text[pos];
        var src = text[pos + 1 ..];
        if (src[0] == ' ') src = src[1..];
        const regions: u32 = @intFromBool(contains(src, '\''));
        if (c == '=') {
            const self = try w.read(&src);
            const input = try w.read(&src);
            const args = try w.ts.list(&.{ .of(.ty, self), .of(.ty, input) });
            return w.ts.make(.{ .is_projection = .{
                .regions = regions,
                .def = id(c),
                .args = args,
                .term = .of(.ty, try w.parse(src)),
            } });
        }
        if (c == '@') {
            const args = try w.single(&src);
            return w.ts.make(.{ .is_projection = .{
                .regions = regions,
                .def = id(c),
                .args = args,
                .term = .of(.ty, try w.parse(src)),
            } });
        }
        const first = ty.Arg.of(.ty, try w.read(&src));
        const args = if (src.len == 0)
            try w.ts.list(&.{first})
        else
            try w.ts.list(&.{ first, .of(.ty, try w.parse(src)) });
        return w.ts.make(.{ .is_trait = .{
            .regions = regions,
            .trait = id(c),
            .args = args,
            .polarity = if (text[0] == '-') .negative else .positive,
            .constness = condition,
        } });
    }

    pub fn lang(w: *World, comptime l: q.LangItem) ?Def {
        for (&w.rows, 0..) |*r, i| if (r.lang == l) return id(@intCast(i));
        return null;
    }

    pub fn langOf(w: *World, d: Def) ?q.LangItem {
        return w.rows[d.index].lang;
    }

    pub fn trait(w: *World, d: Def) q.Error!*const q.Trait {
        return &w.rows[d.index].tr;
    }

    pub fn impl(w: *World, d: Def) q.Error!*const q.Impl {
        return &w.rows[d.index].im.?;
    }

    pub fn generics(w: *World, d: Def) q.Error!*const q.Generics {
        return &w.rows[d.index].g;
    }

    pub fn predicates(w: *World, d: Def) q.Error![]const T {
        const b = &w.rows[d.index].bound;
        return b[0 .. mem.indexOfScalar(T, b, .err) orelse b.len];
    }

    pub const superPredicates = predicates;
    pub const itemBounds = predicates;

    pub fn typeOf(w: *World, d: Def) q.Error!T {
        return w.rows[d.index].value orelse error.Reported;
    }

    pub fn signature(w: *World, d: Def) q.Error!q.Signature {
        return w.rows[d.index].sig orelse error.Reported;
    }

    pub fn callable(w: *World, d: Def) q.Error!q.Callable {
        return .{ .kind = .fn_, .signature = try w.signature(d), .captures = .no_args };
    }

    pub fn coroutine(_: *World, d: Def) q.Error!q.Coroutine {
        return .{ .kind = switch (d.index) {
            'g' => .gen,
            'p' => .future,
            'c' => .plain,
            else => return error.Reported,
        }, .resume_ty = .unit, .yield_ty = .i32, .output = .bool };
    }

    pub fn revealed(_: *World, _: Def) q.Error!T {
        return error.Reported;
    }

    pub fn held(_: *World, _: Def) q.Error!ty.List {
        return .no_args;
    }

    pub fn parent(_: *World, d: Def) ?Def {
        return if (d == id('@')) id('J') else if (d == id('=')) id('Q') else null;
    }

    pub fn name(_: *World, d: Def) ids.Symbol {
        return @fromBackingInt(if (d == id('$')) @as(u32, '@') else d.raw());
    }

    pub fn kind(_: *World, d: Def) defs.Kind {
        return switch (d.index) {
            '$', '@', '=' => .assoc_type,
            'A'...'Z' => .trait,
            'h', 'k', 'j' => .closure,
            128...191 => .impl,
            else => .struct_,
        };
    }

    fn record(comptime c: u8, comptime fields: []const Def) q.Adt {
        return .{
            .kind = .struct_,
            .variants = &.{.{
                .def = id(c),
                .constructor = null,
                .shape = .tuple,
                .fields = fields,
                .discriminant = .previous_plus_one,
            }},
            .repr = .{},
        };
    }

    const recursive = record('r', &.{id('!')});
    const adapter = record('m', &.{id('#')});
    const unit = record('i', &.{});

    pub fn adt(_: *World, d: Def) q.Error!*const q.Adt {
        return switch (d.index) {
            'r' => &recursive,
            'm' => &adapter,
            'i', 'n', 'b' => &unit,
            else => error.Reported,
        };
    }

    pub const Iterator = struct {
        w: *World,
        home: ?ids.Crate,
        tr: Def,
        key: q.SelfKey,
        i: u8 = 128,
        want: match.Shape = .{},
        pub fn learn(_: *Iterator, _: match.Shape) void {}

        pub fn next(it: *Iterator) ?Def {
            while (it.i < it.w.end) {
                const i = it.i;
                it.i += 1;
                if (it.home) |home| {
                    if (it.w.rows[i].private_to) |owner| {
                        if (owner != home) continue;
                    }
                }
                const im = it.w.rows[i].im.?;
                if (im.trait.?.def != it.tr) continue;
                const key = q.SelfKey.of(it.w.ts, im.self);
                if (key == .any or it.key == .any or std.meta.eql(key, it.key)) return id(i);
            }
            return null;
        }
    };

    pub fn implsOf(w: *World, home: ?ids.Crate, tr: Def, key: q.SelfKey) Iterator {
        return .{ .w = w, .home = home, .tr = tr, .key = key };
    }
};

test "rust.types cached impl selection respects the viewing crate and codegen in either order" {
    const a = testing.allocator;
    var global: ty.Global = undefined;
    try global.init(a);
    defer global.deinit();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = &global, .local = &local };
    var w = World.init(a, ts);
    defer w.deinit();
    try w.setup();
    const upstream: ids.Crate = @fromBackingInt(0);
    const downstream: ids.Crate = @fromBackingInt(1);
    const concrete = w.end;
    try w.add("Mi");
    w.rows[concrete].private_to = downstream;
    const args = ts.field(try w.goal("Mi"), .is_trait, .args);
    for ([_]?ids.Crate{ null, downstream }) |visible| {
        var cache: root.Cache = .{};
        for ([_]?ids.Crate{ upstream, visible, upstream }) |home| {
            var table = infer.Table.codegen(a, ts);
            defer table.deinit();
            table.home = home;
            var solver = root.Solver(*World).init(&w, &table, &cache, .no_args);
            const chosen = try solver.selectImpl(id('M'), args);
            try testing.expectEqual(home != upstream, chosen != null);
            if (chosen) |instance| try testing.expectEqual(id(concrete), instance.def);
        }
    }
}

test "rust.types trait rules, projections, objects, higher ranked calls and recursive auto traits" {
    const a = testing.allocator;
    const global = try a.create(ty.Global);
    defer a.destroy(global);
    try global.init(a);
    defer global.deinit();
    const local = try a.create(ty.Types.Local);
    defer a.destroy(local);
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = global, .local = local };
    var w = World.init(a, ts);
    defer w.deinit();
    try w.setup();
    w.rows['M'].lang = .drop;
    try w.add("Mb");
    try w.add("+Mi");
    try w.add("+K0 ?D0");
    var cache: root.Cache = .{};
    var table = infer.Table.init(a, ts, null);
    defer table.deinit();
    var count: usize = 0;
    const Group = struct { env: []const u8 = "", yes: []const u8 = "", no: []const u8 = "" };
    for ([_]Group{
        .{
            .yes = "Ii Imi Immi Immmi Immmmmmmmmmi Ji Jmi Jmmi Jmmmi Jmmmmmmmmmmi @i%i @mim%i @ii @mimi @mmimmi",
            .no = "Ib Imb Immb Immmb Immmmmmmmmmb Jb Jmb Jmmb Jmmmb Jmmmmmmmmmmb @i%mi @mi%i @ib @mii @immi",
        },
        .{
            .yes = "Fii Fbi Fbb Fxx Fyy Fmimi F&x&x Gii Gib Gbb Gxx Gyy Gmimi G&x&x",
            .no = "Fib Fix Fxy Fyx Fmii Fimi F&xx Gbi Gix Gxy Gyx Gmii Gimi G&xx",
        },
        .{
            .yes = "Bii Bbi Bbb Bxx Byy Bmimi B&x&x Ob Ox Oy Otx O&x Of Oh Ok",
            .no = "Bib Bix Bxy Byx Bmii Bimi B&xx Oi On Or Omi Oti O*x Oax",
        },
        .{
            .yes = "Nhtx N&htx N&&htx N&&&htx Nftx N&ftx Nkt'x",
            .no = "Nhty N&hty N&&hty N&&&hty Nfty N&fty Nkt'y Nhu Nitx",
        },
        .{
            .yes = "Ai Ar A&r Amr Ammr Atmr A&mr A*mr Aax A&x A*y Ah Ak Af",
            .no = "An A&n A*n Amn Ammn Atmn A&mn A*mn Aan At&n",
        },
        .{
            .yes = "Sx Sy Si Sr Smi Su Stx Sty S&x S*x S&ax S&s S&dX Sh Sk Sf",
            .no = "Ss Sax Say SdX SdY SdZ",
        },
        .{
            .yes = "Cx Cy Cu Ctx Cty Cttx C&x C&i C&s Cf Ch Ck Lx Ly Lu Ltx Lty Lttx L&x L&i L&s Lf Lh Lk",
            .no = "Ci Cb Cti C*x C*i Cax Cs Li Lti L*x L*i Lax Ls",
        },
        .{
            .yes = "Tu Ttx Tty Tti Tttx Tt&x Pf Dx Dy Di Db Dr Dtx D&x Df",
            .no = "Tx Ty Ti T&x Tf Th Px Py Pi Pu Ptx P&f Ph Pk",
        },
        .{
            .yes = "Xb Yb Zb XdX XdY XdZ YdY YdZ ZdZ UdZdX UdZdY UdYdX",
            .no = "Xi Yi Zi YdX ZdX ZdY UdXdZ UdYdZ",
        },
        .{
            .yes = "Ig Ep Rcu Hjtx Qhtx Qkt'x =htxy =kt'xy Ulxax Ulyay Clx Llx Vx Vr",
            .no = "Ip Eg Rcx Hhtx Hjty Qhty Qkt'y =htxx =kt'xx Ulxay Ulyax Cli Lli",
        },
        .{
            .yes = "Kb Kmb +Kx +Ki +Kmi +Dtx +Dl&b +D*b +Dr",
            .no = "+Kb +Kmb +Dtb +Dlb +Dmb +Db",
        },
        .{ .env = "?D0", .yes = "?K0 ?Dm0 K0", .no = "+K0 +Dm0" },
        .{ .env = "Z0", .yes = "Z0 Y0 X0" },
        .{ .env = "I0", .yes = "I0 Im0 J0 Jm0 @00" },
        .{ .env = "J0", .yes = "I%0" },
        .{ .env = "Fi0", .yes = "Fi0 G0i Fii" },
    }) |g| {
        const env = if (g.env.len == 0) T.no_args else try ts.list(&.{.of(.ty, try w.goal(g.env))});
        var s = root.Solver(*World).init(&w, &table, &cache, env);
        for ([_][]const u8{ g.yes, g.no }, 0..) |line, i| {
            var it = mem.tokenizeScalar(u8, line, ' ');
            while (it.next()) |text| {
                const expected: @FieldType(root.Result, "status") = if (i == 0) .yes else .no;
                const goal = try w.goal(text);
                const answer = s.prove(goal) catch |err| {
                    debug.print("goal {s} under {s}\n", .{ text, g.env });
                    return err;
                };
                if (answer.status != expected) debug.print("goal {s} under {s}\n", .{ text, g.env });
                try testing.expectEqual(expected, answer.status);
                count += 1;
            }
        }
    }
    try testing.expectEqual(294, count);
    const before = table.bounds.builds;
    const env = try ts.list(&.{ .of(.ty, try w.goal("Z0")), .of(.ty, try w.goal("I0")) });
    for ([_][]const u8{ "Z0", "Y0", "X0", "I0" }) |text| {
        var fresh = root.Solver(*World).init(&w, &table, &cache, env);
        try testing.expect((try fresh.prove(try w.goal(text))).status == .yes);
    }
    try testing.expectEqual(before + 1, table.bounds.builds);
    const ranked = try ts.list(&.{.of(.ty, try w.goal("Z'0"))});
    var probe = root.Solver(*World).init(&w, &table, &cache, ranked);
    try testing.expect((try probe.prove(try w.goal("X'0"))).status == .yes);
    try testing.expect((try probe.prove(try w.goal("Y'0"))).status == .yes);
    try testing.expect((try probe.prove(try w.goal("X0"))).status == .no);
    try testing.expectEqual(before + 2, table.bounds.builds);
}

test "rust.types an answer found inside a cycle is the one that its goal has alone" {
    const a = testing.allocator;
    // `no` names the traits whose goals fail.
    const Case = struct {
        rules: []const []const u8,
        holds: bool = false,
        env: []const u8 = "",
        goals: [3][]const u8,
        no: []const u8 = "",
    };
    for ([_]Case{
        // `Ki` asks for `Mi` again, which has no answer there. Then the bound proves `Mi`, and so `Ki`.
        .{ .rules = &.{ "M0 K0", "K0 M0" }, .env = "Mi", .goals = .{ "Mi", "Ki", "Mi" } },
        .{ .rules = &.{ "M0 K0", "K0 Q0", "Q0 M0" }, .env = "Mi", .goals = .{ "Mi", "Ki", "Qi" } },
        .{ .rules = &.{ "M0 K0", "K0 Q0", "Q0 M0" }, .env = "Ki", .goals = .{ "Mi", "Ki", "Qi" } },
        // While `Ki` is open, nothing says that the negative impl applies, so `Mi` holds. Alone, the bound says it.
        .{ .rules = &.{ "K0 M0", "-M0 K0", "M0" }, .env = "Ki", .goals = .{ "Ki", "Mi", "Ki" }, .no = "M" },
        // `Kb` holds while `Mb` is open, and `Mb` fails by its second bound.
        .{ .rules = &.{ "M0 K0 I0", "K0 M0" }, .holds = true, .goals = .{ "Mb", "Kb", "Mb" }, .no = "MKQ" },
        .{ .rules = &.{ "M0 K0 I0", "K0 Q0", "Q0 M0" }, .holds = true, .goals = .{ "Mb", "Kb", "Qb" }, .no = "MKQ" },
        .{ .rules = &.{ "M0 K0", "K0 Q0 I0", "Q0 M0" }, .holds = true, .goals = .{ "Mb", "Kb", "Qb" }, .no = "MKQ" },
        .{ .rules = &.{ "M0 K0 I0", "K0 Q0", "Q0 M0" }, .holds = true, .goals = .{ "Mi", "Ki", "Qi" } },
    }) |case| {
        for ([_][3]u8{ .{ 0, 1, 2 }, .{ 0, 2, 1 }, .{ 1, 0, 2 }, .{ 1, 2, 0 }, .{ 2, 0, 1 }, .{ 2, 1, 0 } }) |order| {
            const global = try a.create(ty.Global);
            defer a.destroy(global);
            try global.init(a);
            defer global.deinit();
            const local = try a.create(ty.Types.Local);
            defer a.destroy(local);
            try local.init(a);
            defer local.deinit();
            const ts: ty.Types = .{ .global = global, .local = local };
            var w = World.init(a, ts);
            try w.setup();
            w.rows['Q'] = .{ .g = w.rows['M'].g };
            if (case.holds) {
                for ("MKQ") |c| {
                    w.rows[c].tr.flags.coinductive = true;
                }
            }
            for (case.rules) |rule| try w.add(rule);
            var cache: root.Cache = .{};
            var table = infer.Table.init(a, ts, null);
            defer table.deinit();
            const env = if (case.env.len == 0) T.no_args else try ts.list(&.{.of(.ty, try w.goal(case.env))});
            for (order) |i| {
                var s = root.Solver(*World).init(&w, &table, &cache, env);
                const status = (try s.prove(try w.goal(case.goals[i]))).status;
                const expected: @TypeOf(status) = if (World.contains(case.no, case.goals[i][0])) .no else .yes;
                if (status != expected) {
                    debug.print("{s} under {s}, order {any}\n", .{ case.goals[i], case.env, order });
                }
                try testing.expectEqual(expected, status);
            }
        }
    }
}

// BLAZE_TEST_JOBS=1 zig build test -j2 -Doptimize=ReleaseFast -Dfilter='rust.types adapter'
test "rust.types adapter chain throughput and recursion limits" {
    const a = testing.allocator;
    var global: ty.Global = undefined;
    try global.init(a);
    defer global.deinit();
    var local: ty.Types.Local = undefined;
    try local.init(a);
    defer local.deinit();
    const ts: ty.Types = .{ .global = &global, .local = &local };
    var w = World.init(a, ts);
    defer w.deinit();
    try w.setup();
    const blanket = w.end;
    try w.add("M0");
    w.rows[blanket].im.?.has_defaults = true;
    w.rows['M'].tr.flags.specialization = true;
    const concrete = w.end;
    try w.add("Mi");
    var cache: root.Cache = .{};
    var table = infer.Table.init(a, ts, null);
    defer table.deinit();
    var s = root.Solver(*World).init(&w, &table, &cache, .no_args);
    const adapters = "mmmmmmmmmmmmmmmmmmmm";
    const text = "I" ++ adapters ++ "i";
    const goal20 = try w.goal(text);
    s.goal_limit = 3;
    try testing.expect((try s.prove(goal20)).status == .overflow);
    s.goal_limit = 8192;
    const start = now();
    try testing.expect((try s.prove(goal20)).status == .yes);
    const cold = now() - start;
    if (@import("builtin").mode == .fast) {
        const n = 1000000;
        const begin = now();
        for (0..n) |_| try testing.expect((try s.prove(goal20)).status == .yes);
        const elapsed = now() - begin;
        const rounds = 10000;
        const parse_start = now();
        for (0..rounds) |_| {
            cache = .{};
            try testing.expect((try s.prove(try w.goal(text))).status == .yes);
        }
        const ns = now() - parse_start;
        const rate = @as(f64, rounds * text.len * 1000) / @as(f64, @floatFromInt(ns));
        debug.print("synthetic adapter parse + cache reset + solve bytes={d} ns={d} {d:.2} MB/s per core\n", .{
            rounds * text.len,
            ns,
            rate,
        });
        debug.print("adapter bytes={d} cold_ns={d} cached_ns={d} samples={d}\n", .{ text.len, cold, elapsed, n });
    }
    try testing.expect((try s.prove(try w.goal("Wi"))).status == .ambiguous);
    s.limit = 128;
    // Of a deeper chain nothing is known, whatever its end is.
    const hundred = adapters ++ adapters ++ adapters ++ adapters ++ adapters;
    try testing.expect((try s.prove(try w.goal("I" ++ hundred ++ adapters ++ adapters ++ "b"))).status == .overflow);
    try testing.expect((try s.prove(try w.goal("I" ++ hundred ++ "b"))).status == .no);
    s.limit = 200;
    try testing.expect((try s.prove(try w.goal("I" ++ hundred ++ adapters ++ adapters ++ "b"))).status == .no);
    s.limit = 20;
    try testing.expect((try s.prove(try w.goal("I" ++ adapters ++ adapters ++ "0"))).status == .overflow);
    s.limit = 128;
    const actual = try s.selectImpl(id('M'), ts.field(try w.goal("Mi"), .is_trait, .args));
    try testing.expectEqual(id(concrete), actual.?.def);
    var nested = try w.parse("t%m%i");
    const rows = table.rows.len;
    try testing.expect((try s.normalize(&nested)).status == .yes);
    try testing.expectEqual(try w.parse("tmi"), nested);
    try testing.expectEqual(rows, table.rows.len);
    try testing.expectEqual(0, table.obligations.items.len);
    const builds = cache.normalizations.load(.monotonic);
    var again = try w.parse("t%m%i");
    var other = root.Solver(*World).init(&w, &table, &cache, .no_args);
    try testing.expect((try other.normalize(&again)).status == .yes);
    try testing.expectEqual(nested, again);
    try testing.expectEqual(builds, cache.normalizations.load(.monotonic));
    // A finished closure's proof is kept, in either size of cache. One that this table still infers is asked again
    // when the closure learns something.
    for ([_]struct { bool, bool, usize }{ .{ false, false, 1 }, .{ true, false, 1 }, .{ true, true, 2 } }) |case| {
        const wide, const open, const asked = case;
        var kept: root.Cache = .{};
        if (wide) kept.wide = try .create(table.a);
        defer if (kept.wide) |w2| table.a.destroy(w2);
        s.cache = &kept;
        defer s.cache = &cache;
        if (open) try table.setClosure(id('h'), try w.callable(id('h')));
        defer _ = table.closures.remove(id('h'));
        for (0..2) |_| {
            for (0..2) |_| try testing.expectEqual(.yes, (try s.prove(try w.goal("Ch"))).status);
            if (open) try table.setClosure(id('h'), try w.callable(id('h')));
        }
        try testing.expectEqual(asked, kept.evaluations.load(.monotonic));
    }
    const x = try table.fresh(.ty, .general);
    // Even an only impl does not choose a type for its variable (E0283).
    try testing.expect((try s.require(id('X'), x)).status == .ambiguous);
    try testing.expectEqual(x, try table.resolve(x));
    const y = try table.fresh(.ty, .general);
    try testing.expect((try s.require(id('I'), y)).status == .ambiguous);
    try testing.expectEqual(y, try table.resolve(y));
    w.rows['Z'].lang = .arbitrary_int;
    const narrow = try ts.make(.{ .arbitrary_int = .{ .value = .{ .bits = 24, .signed = true } } });
    const borrowed = try ts.make(.{ .ref = .{ .ty = y, .region = .re_static, .mutability = .not } });
    inline for ([_]T{ narrow, .i32, borrowed, y }, .{ .yes, .no, .no, .ambiguous }) |subject, expected| {
        try testing.expectEqual(expected, (try s.require(id('Z'), subject)).status);
    }
    const assumed = try w.goal("X0");
    s.env = try ts.list(&.{.of(.ty, assumed)});
    try testing.expect((try s.prove(assumed)).status == .yes);
    s.env = .no_args;
    try testing.expect((try s.prove(assumed)).status == .no);
    const param = try ts.make(.{ .ct_param = .{ .index = 0, .name = .empty } });
    const declared = try ts.make(.{ .const_has_type = .{ .value = param, .ty = .usize } });
    s.env = try ts.list(&.{.of(.ty, declared)});
    try testing.expect((try s.prove(declared)).status == .yes);
    const wrong = try ts.make(.{ .const_has_type = .{ .value = param, .ty = .bool } });
    try testing.expect((try s.prove(wrong)).status == .no);
    s.env = .no_args;
    try testing.expectError(error.ConstTypeUnavailable, s.prove(declared));
    const constant = id('7');
    w.rows[constant.index].value = .usize;
    const delayed = try ts.make(.{ .ct_unevaluated = .{ .def = constant, .args = .no_args } });
    const check = try ts.make(.{ .const_has_type = .{ .value = delayed, .ty = .usize } });
    try testing.expect((try s.prove(check)).status == .yes);
    const failed = try s.prove(try w.goal("Jmb"));
    try testing.expectEqual(try w.goal("Ib"), failed.failed.?);
}

fn now() i128 {
    return std.Io.Timestamp.now(testing.io, .boot).nanoseconds;
}
