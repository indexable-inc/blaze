//! The passes by name. Each leaves a valid function that does the same, so a build may go without any of them, and
//! halving the list finds the one that makes a program wrong: `blaze build --opt speed --without facts,loads`.
//! Tests read the names from BLAZE_WITHOUT. What the others need to hold together, such as removing dead code, has no
//! name here.
const std = @import("std");
const builtin = @import("builtin");

pub const Pass = enum {
    // The front end, before there is a function: `rust/code/handover.zig` and `rust/code/frame.zig`.
    /// A call makes its result in its destination and gives away the place of an argument. Without it both are copied.
    handover,
    /// Two locals in memory have one place.
    shared_places,
    // One function.
    /// A function that is one search for a byte, for targets that take no vectors as values.
    whole_search,
    diamonds,
    aligned_slots,
    /// A local that calls borrow now and then is values between them.
    lent,
    slots,
    /// A field that a loop changes in every turn is a value while the loop runs.
    loop_fields,
    /// Two phis that are equal because each other pair of them is become one.
    twins,
    halves,
    /// A word of a slot that some take by parts is one value.
    slot_words,
    loads,
    /// A load goes back past writes that cannot change its bytes.
    disjoint,
    facts,
    threading,
    /// Ways that meet twice in a row meet once.
    joins,
    sinking,
    wanted_bits,
    /// A loop of a few turns, whose number is known, is written out.
    short_loops,
    /// Compact loops with a loop-invariant branch are cloned into specialized arms.
    loop_unswitch,
    /// Counted-loop `mul(iv, stride)` expressions become additive loop-carried induction PHIs.
    ivsr,
    /// The turns of a loop that do not touch each other are done several at once.
    loop_lanes,
    /// Straight-line adjacent scalar stores and their expression trees are combined into vector operations.
    slp,
    /// Several tests of what is left, one behind the other, are one test for all of it.
    one_test,
    divisions,
    hoisting,
    /// `vector_rules`: what is known of vectors, above all of masks.
    masks,
    /// `first_lane`: the number of the first lane that a mask has, by the bits of a word.
    first_lanes,
    // A module.
    reach,
    settled,
    evaluation,
    devirt,
    inlining,
    internal_abi,
    transfers,
    tail_cycles,
    gather,
    /// Read through a short-lived, unmodified copy of local bytes.
    temporary,
    /// A copy of a few bytes to where there is room for 32 writes all 32.
    short_copies,
    /// Takes out the branches that only say what the front end proved. Without it they stay as checks.
    proofs,
    /// Coalesces stack_alloc slots with provably disjoint lifetimes after alias-based IR passes finish.
    stack_coloring,
    // A function that is about to be emitted.
    rotations,
    /// A mask as part of the operation that makes the word.
    low_parts,
    /// Whether a running sum wraps, asked of the operand that ends there.
    carries,
    loop_search,
    /// One of many small constants is a bit of a mask.
    sets,
    rotation,
    /// One branch asks two questions, where a target compares under a condition.
    joined_branches,
    /// The exchange of bytes that a target has one instruction for.
    byte_order,
    renames,
    register_wishes,
    /// `vector_homes`: a choice by a mask as one instruction.
    picks,
    /// `vector_homes`: a vector of a constant is made where it is read.
    late_constants,
    /// `vector_homes`: a vector that lives across a call has a register where no call is.
    vector_splits,
    /// `codegen/splits.zig`: a word that has no register for its whole life has one where it is read often.
    splits,
    /// Schedule two adjacent loads before allocating their destination registers.
    paired_loads,
};

pub const Set = std.EnumSet(Pass);

/// Set before the first function is optimized, and not changed while workers run. It is part of every key under which
/// optimized code is kept, and of the one for instances.
pub var left_out: Set = .empty;

/// Null when a name is not one of a pass.
pub fn parse(names: []const u8) ?Set {
    var set: Set = .empty;
    var words = std.mem.splitScalar(u8, names, ',');
    while (words.next()) |word| set.insert(std.meta.stringToEnum(Pass, word) orelse return null);
    return set;
}

pub fn runs(pass: Pass) bool {
    return !leftOut().contains(pass);
}

pub fn key() u64 {
    comptime std.debug.assert(std.enums.values(Pass).len <= 64);
    return leftOut().bits.mask;
}

fn leftOut() Set {
    if (builtin.is_test and builtin.os.tag != .windows) {
        if (std.testing.environ.getPosix("BLAZE_WITHOUT")) |names| {
            return parse(names) orelse @panic("BLAZE_WITHOUT names something that is no pass");
        }
    }
    return left_out;
}

test "passes are left out by name, and a wrong name is no silent whole build" {
    const t = std.testing;
    const two = parse("facts,loads").?;
    try t.expect(two.contains(.facts) and two.contains(.loads) and two.count() == 2);
    try t.expectEqual(null, parse("facts,"));
    try t.expectEqual(null, parse("fact"));
    try t.expectEqual(null, parse(""));
}
