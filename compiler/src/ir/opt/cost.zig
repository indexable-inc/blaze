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

/// How many turns of a loop with checks run before one branch asks about all of them, how much one turn may compute,
/// and how many loops of a function get this.
pub const checked_turns = 4;
pub const checked_insts = 32;
pub const checked_loops = 16;

/// How long a question at the top of a loop is when each turn ends with a copy of it, and how many loops a round takes.
pub const rotated_insts = 8;
pub const rotated_loops = 64;

/// A loop that looks for a byte takes this many turns before vector code goes ahead of it. A run that ends within them
/// pays four operations before its first turn and nothing for a turn. So a number, a key or white space of up to 16
/// bytes, and the byte that ends it, is read as before. Vectors from the first byte on are slower there: what they
/// save is less than what it takes to fill their registers and to find the place in the mask.
pub const searched_first = 17;

/// How many comparisons one byte may take: a value, a span, or a value that the program computes.
pub const searched_tests = 3;

/// A loop that more than half of all bytes stop, such as one over digits or the letters of a name, ends soon.
pub const searched_stops = 128;

/// Each search takes about 90 instructions.
pub const searched_loops = 8;
