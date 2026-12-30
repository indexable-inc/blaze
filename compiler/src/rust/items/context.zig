const tree = @import("../syntax/tree.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const ids = @import("../ids.zig");
const Def = ids.Def;

/// The lifetimes that the inputs of a function write or elide, for what its output elides. One that only a type's
/// value shows is not among them: neither those of `Self`, nor of `Self::X`, nor of an alias. Nor is one inside
/// a function pointer or `Fn(..)`, or bound by a `for<..>`.
pub const Said = union(enum) {
    none,
    unique: ty.Region,
    ambiguous,

    pub fn output(s: Said) ?ty.Region {
        return if (s == .unique) s.unique else null;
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
        switch (s.*) {
            .none => s.* = .{ .unique = at },
            .unique => |previous| if (previous != at) {
                s.* = .ambiguous;
            },
            .ambiguous => {},
        }
    }
};

/// The references of a receiver with `Self` in them, as in `Pin<&mut Self>` and `&Box<Self>`.
pub const SelfBorrow = struct {
    /// How often the type has named `Self` so far: `receiver.namesSelf`.
    mentions: u32 = 0,
    lent: Said = .none,

    /// Notes such a reference with the lifetime `r`, `depth` binders inside of the signature.
    pub fn lend(b: *SelfBorrow, q: anytype, r: ty.Region, depth: u32) !void {
        const region = q.types.get(r);
        if (region == .re_bound and region.re_bound.depth < depth) b.lent = .ambiguous;
        try b.lent.add(q, r, depth);
    }
};

/// The lifetimes of a `for<..>`. A macro under it is lowered from another buffer than the one that names them.
pub const Binder = struct {
    names: tree.List = .{},
    buffer: ids.Buffer = @fromBackingInt(0),

    pub fn of(q: anytype, d: Def, names: tree.List) Binder {
        return if (names.len == 0) .{} else .{ .names = names, .buffer = q.bufferOf(d) };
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
    /// Set in the type of a receiver.
    receiver: ?*SelfBorrow = null,
    generics: ?*const query.Generics = null,
    /// Where `_` gets its variable. A declaration has none.
    holes: ?*@import("../types/infer.zig").Table = null,
    /// The `_` that stands for the errors of a function, which read as `!` until its body says them.
    errors: tree.Index = .none,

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
