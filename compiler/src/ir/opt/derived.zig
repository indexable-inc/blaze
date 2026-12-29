//! Which values may be an address of some object, and what the function does with such an address.
//!
//! A caller names up to 64 objects by a bit at their value. The bits then go to all that is computed from it. A
//! comparison tells one bit of an address, and what is loaded is no address of the object unless somebody stored that,
//! which counts as keeping it. Everything else that is computed from an address may be one.
const std = @import("std");
const ssa = @import("../ssa/mod.zig");
const Attrs = ssa.Attributes;

pub const Mask = u64;

/// Objects whose address is somewhere when the function is done with it, and those that are written by way of one.
pub const Fate = struct { kept: Mask = 0, written: Mask = 0 };

/// Functions of the C library that only touch the objects they are given.
pub const Library = enum {
    memcpy,
    memmove,
    memset,
    memcmp,
    bcmp,
    strlen,

    pub fn isReadOnly(self: Library) bool {
        return switch (self) {
            .memcmp, .bcmp, .strlen => true,
            .memcpy, .memmove, .memset => false,
        };
    }

    pub fn returnsDst(self: Library) bool {
        return !self.isReadOnly();
    }

    pub fn readsSrc(self: Library) bool {
        return switch (self) {
            .memcpy, .memmove, .memcmp, .bcmp => true,
            .memset, .strlen => false,
        };
    }

    pub fn writesDst(self: Library) bool {
        return !self.isReadOnly();
    }
};

pub fn library(module: ?*const ssa.Module, f: *const ssa.Function, i: usize) ?Library {
    const m = module orelse return null;
    if (f.insts.items(.op)[i] != .call_indirect or f.insts.items(.ty)[i].isPair()) return null;
    const callee = f.insts.items(.aux)[i];
    if (callee >= f.insts.len or f.insts.items(.op)[callee] != .extern_addr) return null;
    const sym_idx = f.insts.items(.lhs)[callee];
    if (sym_idx >= m.extern_syms.items.len) return null;
    const kind = std.meta.stringToEnum(Library, m.extern_syms.items[sym_idx]) orelse return null;
    const args = f.callArgsOf(i).len;
    // `short_copies.zig` says what the fourth is.
    return switch (kind) {
        .memcpy => if (args == 3 or args == 4) kind else null,
        .memmove, .memset, .memcmp, .bcmp => if (args == 3) kind else null,
        .strlen => if (args == 1) kind else null,
    };
}

/// Whether the result of `op` may be an address if an operand is, and nothing else happens to that.
pub fn forwards(op: ssa.Op) bool {
    return switch (op) {
        .phi,
        .copy,
        .reinterpret,
        .select,
        .gep,
        .add,
        .sub,
        .mul,
        .umulh,
        .smulh,
        .adds_c,
        .subs_b,
        .bit_and,
        .bit_or,
        .bit_xor,
        .shl,
        .lsr,
        .asr,
        .ror,
        .ror32,
        .udiv,
        .sdiv,
        .urem,
        => true,
        else => false,
    };
}

pub fn compares(op: ssa.Op) bool {
    return switch (op) {
        .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .branch => true,
        else => false,
    };
}

pub fn accesses(op: ssa.Op) bool {
    return switch (op) {
        .load8, .load16, .load32, .load64, .load128, .store8, .store16, .store32, .store64, .store128 => true,
        else => false,
    };
}

/// `from` has the bit of each object at its value, and zero elsewhere.
pub fn spread(f: *const ssa.Function, module: ?*const ssa.Module, from: []Mask) void {
    var changed = true;
    while (changed) {
        changed = false;
        for (f.insts.items(.op), 0..) |op, i| {
            var mask = from[i];
            if (forwards(op)) {
                var inputs = f.operands(i);
                while (inputs.next()) |input| mask |= from[input.value];
            } else if (op == .call_indirect) {
                if (library(module, f, i)) |kind| {
                    // The others give back the first address.
                    if (kind.returnsDst()) mask |= from[f.callArgsOf(i)[0]];
                }
            }
            changed = changed or mask != from[i];
            from[i] = mask;
        }
    }
}

/// `from` after `spread`.
pub fn fate(f: *const ssa.Function, module: ?*const ssa.Module, facts: ssa.CalleeFacts, from: []const Mask) Fate {
    var out: Fate = .{};
    for (f.insts.items(.op), 0..) |op, i| {
        if (forwards(op) or compares(op)) continue;
        if (accesses(op)) {
            if (!op.isStore()) continue;
            out.kept |= from[f.insts.items(.rhs)[i]];
            out.written |= from[f.insts.items(.lhs)[i]];
            continue;
        }
        if (library(module, f, i)) |kind| {
            if (kind.writesDst()) out.written |= from[f.callArgsOf(i)[0]];
            continue;
        }
        var inputs = f.operands(i);
        var k: usize = 0;
        while (inputs.next()) |input| : (k += 1) {
            if (op != .call or !Attrs.takes(facts, .lent, f, i, k)) out.kept |= from[input.value];
            if (op != .call or !Attrs.takes(facts, .unwritten, f, i, k)) out.written |= from[input.value];
        }
    }
    return out;
}
