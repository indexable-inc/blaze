const std = @import("std");
const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const ids = @import("../ids.zig");
const Def = ids.Def;

/// The lifetimes that the inputs of a function write or elide, for what its output elides. One that only a type's
/// value shows is not among them: neither those of `Self`, nor of `Self::X`, nor of an alias. Nor is one inside
/// a function pointer or `Fn(..)`, or bound by a `for<..>`.
pub const Said = struct {
    only: ?ty.Region = null,
    several: bool = false,

    pub fn output(s: Said) ?ty.Region {
        return if (s.several) null else s.only;
    }

    pub fn add(s: *Said, q: anytype, r: ty.Region, depth: u32) !void {
        var at = r;
        switch (q.types.get(r)) {
            .re_bound => |b| {
                if (b.depth < depth) return;
                at = try q.types.make(.{ .re_bound = .{ .depth = b.depth - depth, .index = b.index } });
            },
            .re_param, .re_static => {},
            else => return,
        }
        s.several = s.several or (s.only != null and s.only.? != at);
        s.only = at;
    }
};

/// The lifetimes of a `for<..>`. A macro under it is lowered from another buffer than the one that names them.
pub const Binder = struct {
    names: tree.List = .{},
    buffer: ids.Buffer = @fromBackingInt(0),
    /// The number of the first name. Those of a supertrait's `for<..>` can lie between it and what this joins.
    first: u32 = 0,
    /// The one that this extends, at the same depth: a binder in a bound on an associated type joins the one around
    /// that bound. It lives in the caller's frame.
    joins: ?*const Binder = null,

    pub fn of(q: anytype, d: Def, names: tree.List) Binder {
        return if (names.len == 0) .{} else .{ .names = names, .buffer = q.bufferOf(d) };
    }

    /// The number of the lifetime `name`, here or in what this joins.
    pub fn find(b: *const Binder, q: anytype, d: Def, name: ids.Symbol) query.Error!?u32 {
        var at: ?*const Binder = b;
        while (at) |binder| : (at = binder.joins) {
            if (binder.names.len == 0) continue;
            const src = q.src(d, .{ .buffer = binder.buffer, .node = .none });
            for (src.tree.list(binder.names), binder.first..) |param, i| {
                if (src.tree.tag(param) != .param_lifetime) return q.fail(d, "non-region binder");
                if (src.tokens.text.at(@backingInt(src.tree.as(.param_lifetime, param).name)) == name)
                    return @intCast(i);
            }
        }
        return null;
    }
};

pub const Context = struct {
    regions: u32 = 0,
    input: bool = false,
    /// The next of the parameters that lifetimes left out in an impl's header, or in an argument's bounds, stand for.
    impl_region: ?*u32 = null,
    /// In an impl's header and what an `async fn` with a body takes, a path has to show the lifetimes it leaves out.
    shown: bool = false,
    /// In a bound, a default or a constant parameter's type: `&` and `'_` are refused as such there, not as missing.
    named: bool = false,
    output: ?ty.Region = null,
    /// Set when the output leaves a lifetime out that only the body says, as a closure's always does.
    unsaid: ?*bool = null,
    object: ?ty.Region = null,
    binder: Binder = .{},
    depth: u32 = 0,
    /// Outside the nearest trait object or `fn` pointer, one binder further out.
    around: ?*Context = null,
    /// An elided lifetime does not come from `around`, as in the output of `Fn(..)` and `fn(..)`.
    /// Otherwise it does: `&mut dyn Iterator<Item = &T>` elides both alike.
    shut: bool = false,
    /// Where to note each lifetime, and how many binders lie between.
    said: ?*Said = null,
    said_depth: u32 = 0,
    generics: ?*const query.Generics = null,
    /// Where `_` gets its variable. A declaration has none.
    holes: ?*@import("../types/infer.zig").Table = null,
    /// The `_` that stands for the errors of a function, which read as `!` until its body says them.
    errors: tree.Index = .none,

    /// The context of a `where` clause under `for<names..>`. None of its `bounds` can have a `for<..>` too.
    pub fn clause(q: anytype, d: Def, names: tree.List, bounds: tree.List) query.Error!Context {
        if (names.len != 0) {
            const t = &q.source(d).tree;
            for (t.list(bounds)) |n| {
                if (t.tag(n) == .bound_trait and t.as(.bound_trait, n).binder.len != 0) return q.failAt(d, n, "E0316");
            }
        }
        return .{ .regions = names.len, .binder = .of(q, d, names), .named = true };
    }

    /// The context under the `for<names..>` of a bound, which joins the one of `base`. It points into `base`.
    pub fn under(base: *const Context, q: anytype, d: Def, names: tree.List) query.Error!Context {
        var c = base.*;
        if (names.len == 0) return c;
        std.debug.assert(base.regions >= base.binder.first + base.binder.names.len);
        c.binder = .{ .names = names, .buffer = q.bufferOf(d), .first = base.regions, .joins = &base.binder };
        c.regions = std.math.add(u32, base.regions, names.len) catch return q.gap(d, "region count overflow");
        return c;
    }

    pub fn hole(c: Context, q: anytype, d: Def, n: tree.Index, sort: ty.Sort) query.Error!ty.Term {
        const table = c.holes orelse
            return if (q.source(d).tokens.editionAt(@backingInt(q.source(d).tree.token(n))).isBlaze())
                q.failAt(
                    d,
                    n,
                    "E0121 `_` can stand only for the errors of a function that returns `Result<T, _>`: write the type",
                )
            else
                q.fail(d, "E0121");
        return table.fresh(sort, .general) catch |err| switch (err) {
            error.OutOfMemory => error.OutOfMemory,
            else => q.failed(d, err),
        };
    }
};
