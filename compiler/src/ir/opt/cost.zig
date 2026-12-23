//! What code costs, and how much of it a pass may make. Every limit that is a choice and not a proof is here.
const ssa = @import("../ssa/mod.zig");

/// Bodies above this are not walked with facts.
pub const flow_insts = 32768;

/// Whether an instruction or its operand can hold the constant, so that no register is spent on it.
pub fn immediate(c: u64) bool {
    return c <= 0xffff;
}

/// How many branches down a value may go in one run.
pub const sink_steps = 8;

/// Whether a computation is as cheap to keep possible below the branch on `condition` as its result is to hold.
/// What reads the condition gets simpler there.
pub fn sinks(f: *const ssa.Function, x: ssa.Inst, condition: ssa.ValueId) bool {
    var held: usize = 0;
    var inputs = x.directOperands();
    var last: ssa.ValueId = ssa.NONE;
    while (inputs.next()) |input| {
        if (input.value == condition) return true;
        if (input.value == last or input.value >= f.insts.len or f.insts.items(.op)[input.value] == .const_u64) continue;
        last = input.value;
        held += 1;
    }
    return held <= 1;
}

/// How much of a block is copied to save one branch, besides phis and constants.
pub const threaded_insts = 8;

/// How many instructions the copies of one run may add: an eighth, and in a small function what one block needs.
pub fn threadGrowth(insts: usize) usize {
    return @max(64, insts / 8);
}

/// How long a question at the top of a loop is when each turn ends with a copy of it, and how many loops a round takes.
pub const rotated_insts = 8;
pub const rotated_loops = 64;

/// A loop that looks for a byte takes this many turns before vector code goes ahead of it. A run that ends within them
/// pays a comparison before its first turn and nothing for a turn.
pub const searched_first = 8;

/// How many comparisons one byte may take: a value, a span, or a value that the program computes.
pub const searched_tests = 3;

/// A loop that more than half of all bytes stop, such as one over digits or the letters of a name, ends soon.
pub const searched_stops = 128;

/// Each search takes about 90 instructions.
pub const searched_loops = 8;
