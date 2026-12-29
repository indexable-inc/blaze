//! What code costs, and how much of it a pass may make. Every limit that is a choice and not a proof is here.
const ssa = @import("../ssa/mod.zig");

/// Bodies above this are not walked with facts.
pub const flow_insts = 32768;

/// Whether an instruction or its operand can hold the constant, so that no register is spent on it.
pub fn immediate(c: u64) bool {
    return c <= 0xffff;
}

/// How many blocks the search for the words of stack slots may visit, for each instruction and edge.
pub const slot_words = 32;

/// For each possible whole-slot move we check every use and path of the function.
pub const stack_moves = 16;

/// How many branches down a value may go in one run.
pub const sink_steps = 8;

/// Whether a computation is as cheap to keep possible below the branch on `condition` as its result is to hold.
/// What reads the condition gets simpler there.
pub fn sinks(f: *const ssa.Function, x: ssa.Inst, condition: ssa.ValueId) bool {
    const asked = f.original(condition);
    if (asked < f.insts.len) {
        const c = f.insts.get(asked);
        // Keep `sub(a, b)` beside its borrow check so codegen reuses `sub`'s carry flag instead of emitting `cmp`.
        if (x.op == .sub and x.ty == .u64) {
            if ((c.op == .cmp_ult or c.op == .subs_b) and c.lhs == x.lhs and c.rhs == x.rhs) return false;
            if (c.op == .cmp_ule and c.lhs == x.rhs and c.rhs == x.lhs) return false;
        }
        // Keep `mul(a, b)` beside `umulh(a, b) != 0` so x86-64 can fuse both into a single `mul` + `jo`.
        if (x.op == .mul and x.ty == .u64 and (c.op == .cmp_ne or c.op == .cmp_eq)) {
            for ([_][2]ssa.ValueId{ .{ c.lhs, c.rhs }, .{ c.rhs, c.lhs } }) |pair| {
                if (pair[0] < f.insts.len and pair[1] < f.insts.len and
                    f.insts.items(.op)[pair[1]] == .const_u64 and f.constValueAt(pair[1]) == 0 and
                    f.insts.items(.op)[pair[0]] == .umulh)
                {
                    const hi = f.insts.get(pair[0]);
                    if ((hi.lhs == x.lhs and hi.rhs == x.rhs) or (hi.lhs == x.rhs and hi.rhs == x.lhs)) return false;
                }
            }
        }
    }
    var held: usize = 0;
    var inputs = x.directOperands();
    var last: ssa.ValueId = ssa.NONE;
    while (inputs.next()) |input| {
        if (input.value < f.insts.len and f.original(input.value) == asked) return true;
        if (input.value == last or input.value >= f.insts.len or f.insts.items(.op)[input.value] == .const_u64) {
            continue;
        }
        last = input.value;
        held += 1;
    }
    return held <= 1;
}

/// How much of a block is copied to save one branch, besides phis and constants. `threaded_insts` counts what is left
/// to compute on the way that gets the copy, and `threaded_most` everything.
pub const threaded_insts = 8;
pub const threaded_most = 24;

/// How many instructions the copies of one run may add: an eighth, and in a small function what one block needs.
pub fn threadGrowth(insts: usize) usize {
    return @max(64, insts / 8);
}

/// How many turns of a loop with checks run before one branch asks about all of them, how much one turn may compute,
/// and how many loops of a function get this.
pub const checked_turns = 4;
pub const checked_insts = 32;
pub const checked_loops = 16;

/// How long a question at the top of a loop is when each turn ends with a copy of it, and how many loops a round takes.
pub const rotated_insts = 8;
pub const rotated_loops = 64;

/// How long the turns of a loop are when they are written out, all together and with a call counted as several, and how
/// many turns and blocks it may have. Only the blocks that a turn can come to count.
pub const short_loop_insts = 160;
/// When turns make indexed writes direct, fields of a local can become registers as well.
pub const short_local_insts = 512;
pub const short_loop_turns = 16;
pub const short_loop_blocks = 64;
pub const short_loop_call = 8;

/// How much all loops of a function may grow in one run.
pub fn shortLoopGrowth(insts: usize) usize {
    return @max(short_local_insts, insts / 2);
}

/// How many comparisons one byte may take: a value, a span, or a value that the program computes. A set of more spans
/// is looked up in two tables, which take six operations whatever the set is.
pub const searched_tests = 5;

/// Each search takes about 90 instructions.
pub const searched_loops = 8;
