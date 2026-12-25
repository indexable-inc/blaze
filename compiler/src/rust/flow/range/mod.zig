//! Rules of the blaze edition that leave no silent fault: `syntax/hazard.zig` names what
//! `unsafe` allows, `body/passes/arms.zig` keeps enum matches complete, `prove.zig` takes out the
//! checks of arithmetic and indexing that cannot fail, and refuses the others where a panic is
//! not allowed. Old editions keep their meaning, and an optimized build of one keeps no check that
//! cannot fail.
const std = @import("std");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../graph.zig");
const hir = @import("../../body/hir.zig");
const written = @import("../../body/written.zig");
const effects = @import("../../items/effects.zig");

const row = @import("../../effect.zig");
const range = @import("prove.zig");
const root = @import("root");

fn subscripts(b: *const g.Body) u64 {
    var count: u64 = 0;
    for (b.blocks) |block| {
        const term = block.terminator;
        if (term == .assert and term.assert.message == .bounds and term.assert.message.bounds.site == .subscript) {
            count += 1;
        }
    }
    return count;
}

/// Whether the flow graph of `owner` is always proved.
pub fn proves(q: anytype, owner: ids.Def, edition: ids.Edition) bool {
    return edition.isBlaze() and follows(q, owner);
}

/// Whether a proof can walk the flow graph of `owner`, in any edition. A condition that it settles is a fact in all of
/// them: an older one keeps its checks, and what those establish is known after them.
pub fn follows(q: anytype, owner: ids.Def) bool {
    if (comptime !written.known(@TypeOf(q))) return false;
    return q.kind(owner) == .fn_ or q.kind(owner) == .assoc_fn;
}

/// Whether an optimized build takes out the checks of an older edition that cannot fail. Nothing is refused there: what
/// is not proved keeps its check, and what the proof does not know leaves the graph as it was. No option of a build
/// turns it off, because the library keeps these graphs: a compiler built with `-Dkeep-bounds` keeps the subscripts.
///
/// What the proof takes from the source, and why it holds in an edition with fewer rules:
/// - A condition on the way, or a check that stays before it. The code tests it.
/// - The result of an operation, if it fits. A sum that may wrap, a shift that may pass the width and the negation of
///   the least number say nothing, because an older edition has no check there.
/// - `#[blaze::ensures]` of a function in the same crate, if its body proves it. One that was only tried says nothing.
/// - A length with a name. The function called tests at its start that its arguments are equally long, and what it says
///   of its result counts only from a crate of the blaze edition, where its body proves it.
/// - What a type promises: the width of a number, 0 or 1 for `bool`, a length that fits `isize::MAX` bytes behind a
///   reference, no other way to what `&mut` leads to, no change behind `&` outside of an `UnsafeCell`. The type and
///   borrow checks of every edition prove these for safe code. Unsafe code that breaks one is undefined in Rust too.
/// - What the core library means by a range's `next`, `into_iter`, a slice's `len` and `from` between numbers. No other
///   crate can write those for these types.
/// It takes nothing from `assert_unchecked`, which costs nothing in return, or from `unreachable_unchecked`, which
/// stops. What it cannot follow it does not name: a raw pointer, a union, a cell. A write through one ends what was
/// known of every place whose address was taken.
fn spares(q: anytype, owner: ids.Def) bool {
    return follows(q, owner) and !q.db.crates.inReuseKey()[owner.crate].options.overflow;
}

pub const Observations = range.Observations;
pub const Clause = range.Clause;

/// The graph without the checks that cannot fail, or the first that may.
pub fn guard(
    a: std.mem.Allocator,
    ts: ty.Types,
    q: anytype,
    owner: ids.Def,
    edition: ids.Edition,
    b: *const g.Body,
    observations: ?*Observations,
) !range.Result {
    if (comptime !written.known(@TypeOf(q))) return .{ .body = b.* };
    const asked = observations != null and observations.?.clauses.len != 0;
    const strict = proves(q, owner, edition);
    if (!strict and !asked and !follows(q, owner)) return .{ .body = b.* };
    const contract = try effects.contract(q, owner, false);
    const panics = (contract.allowed | contract.trusted) & row.bit(.panic) != 0;
    // Older editions keep their meaning, but a promise not to panic needs the proof in each. What is not proved keeps
    // its check there, and the effects refuse it.
    const promised = !strict and !panics and follows(q, owner);
    if (!strict and !asked and !promised and !spares(q, owner)) {
        if (@hasDecl(root, "countBounds") and root.count_bounds) {
            const n = subscripts(b);
            root.countBounds(n, n);
        }
        return .{ .body = b.* };
    }
    // Most functions have no check, and then an older edition has nothing to gain.
    if (!strict and !asked) for (b.blocks) |block| {
        if (block.terminator == .assert) break;
    } else return .{ .body = b.* };
    const Source = struct {
        q: @TypeOf(q),
        owner: ids.Def,
        inferred: bool,
        /// The proof may ask for the types of fields and the variants of enums. An older crate has functions that its
        /// types wait for, and gains nothing worth a cycle.
        items: bool,
        /// How many steps the proof may take in all. The steps of one question have a limit, but there can be a
        /// question for each statement and round, with each fact so far to look at. Counted, so every machine decides
        /// the same.
        work: u64,

        pub fn needsSlot(s: @This(), o: hir.Origin) bool {
            return s.inferred and written.edition(s.q, s.owner, o) == .blaze2027;
        }

        pub fn at(s: @This(), o: hir.Origin) bool {
            return written.blaze(s.q, s.owner, o);
        }
    };
    const item = q.node(owner);
    const source = Source{
        .q = q,
        .owner = owner,
        .items = strict or promised,
        // The rules of the blaze edition ask for an answer. In an older one without a promise it is a gain, and has to
        // be cheap.
        .work = if (strict or asked or promised)
            std.math.maxInt(u64)
        else
            20_000 + 64 * @as(u64, b.blocks.len + b.statements.len),
        .inferred = item == .item_fn and item.item_fn.effects.start == item.item_fn.effects.end,
    };
    const result = range.prove(a, ts, q, b, source, panics, observations) catch |err|
        return if (strict or asked or promised or err == error.OutOfMemory) err else .{ .body = b.* };
    if (@hasDecl(root, "countBounds") and root.count_bounds and result == .body) {
        root.countBounds(subscripts(b), subscripts(&result.body));
    }
    return result;
}

/// The declared upper bound, before trusting any unchecked promise.
pub fn allowance(a: std.mem.Allocator, q: anytype, d: ids.Def) ![]const []const u8 {
    const limit = try effects.contract(q, d, false);
    var names: std.ArrayList([]const u8) = .empty;
    for (std.enums.values(row.Effect)) |e| {
        if (limit.allowed & row.bit(e) != 0) try names.append(a, row.word(e));
    }
    return names.items;
}
