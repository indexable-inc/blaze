//! Whether code only moves registers or asks the processor what it is, by the bytes of its instructions.
const std = @import("std");

/// What code reads beyond memory, the system and its own jumps, none of which it touches. Null where an instruction is
/// not `cpuid`, `xgetbv` or one that changes only general registers from others: `mov`, `xchg`, `or` and `shl`, which
/// the texts around those two need. Bytes that are not in this list are refused, whatever they do.
pub fn reads(code: []const u8) ?enum { registers, processor } {
    var asks = false;
    var i: usize = 0;
    while (i < code.len) {
        const rex: u8 = if (code[i] & 0xf0 == 0x40) code[i] else 0;
        i += @intFromBool(rex != 0);
        const rest = code[i..];
        if (rex == 0) {
            if (for ([_][]const u8{ "\x0f\xa2", "\x0f\x01\xd0" }) |known| {
                if (std.mem.startsWith(u8, rest, known)) break known.len;
            } else null) |n| {
                asks = true;
                i += n;
                continue;
            }
        }
        if (rest.len == 0) return null;
        // `xchg` with rax has its register in the first byte.
        if (rest[0] & 0xf8 == 0x90) {
            if (stack(rest[0], rex)) return null;
            i += 1;
            continue;
        }
        if (rest.len < 2) return null;
        const modrm = rest[1];
        // Every other form has an address.
        if (modrm < 0xc0 or stack(modrm, rex)) return null;
        i += switch (rest[0]) {
            0x87, 0x89, 0x8b, 0x09, 0x0b => if (stack(modrm >> 3, rex >> 2)) return null else 2,
            0xc1 => if (modrm >> 3 & 7 != 4 or rest.len < 3) return null else 3,
            else => return null,
        };
    }
    if (code.len == 0) return null;
    return if (asks) .processor else .registers;
}

/// Whether the low three bits of `field`, and the low one of `high` as the fourth, name rsp.
fn stack(field: u8, high: u8) bool {
    return field & 7 == 4 and high & 1 == 0;
}

test "codegen.x86_64 code that only moves registers or asks the processor is known by its instructions" {
    const asmr = @import("../assembler.zig");
    const x86 = @import("asm.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    for ([_]struct { @TypeOf(reads("")), []const u8 }{
        .{ .processor, "cpuid" },
        .{ .processor, "xgetbv" },
        .{ .processor, "mov r10, rbx\ncpuid\nxchg r10, rbx" },
        .{ .processor, "mov esi, ebx\ncpuid\nxchg esi, ebx" },
        .{ .processor, "xgetbv\nshl rdx, 32\nor rax, rdx" },
        .{ .processor, "cpuid\nxchg rax, r12\nmov r12, rsi" },
        .{ .registers, "shl eax, 3" },
        .{ .registers, "mov r10, rbx\nxchg r10, rax\nor eax, ebx" },
        .{ null, "" },
        .{ null, "syscall" },
        .{ null, "cpuid\nsyscall" },
        .{ null, "int 0x80" },
        .{ null, "rdtsc" },
        .{ null, "rdtscp" },
        .{ null, "in al, dx" },
        .{ null, "cpuid\nmov [r10], eax" },
        .{ null, "cpuid\nmov eax, [r10]" },
        .{ null, "xchg [r10], rax" },
        .{ null, "mov rsp, rax\ncpuid" },
        .{ null, "xchg rax, rsp" },
        .{ null, "or rsp, rax" },
        .{ null, "shl rsp, 4" },
        .{ null, "sar rdx, 4" },
        .{ null, "cpuid\n2: jmp 2b" },
        .{ null, "call rax" },
        .{ null, "xsetbv" },
        .{ null, "wbinvd" },
        // Bytes that nobody named, and one instruction cut short.
        .{ null, ".byte 0x0f" },
        .{ null, ".byte 0x66, 0x0f, 0xa2" },
        .{ null, "cpuid\n.byte 0x0f, 0x01" },
        .{ null, "cpuid\n.byte 0x48" },
        .{ null, "cpuid\n.byte 0xc1, 0xe2" },
    }) |row| {
        errdefer std.debug.print("{s}\n", .{row[1]});
        var o: asmr.Output = .{ .a = arena.allocator() };
        var t: x86.Target = .{};
        try asmr.assemble(&o, row[1], x86.Target.comments, &t);
        try o.finish();
        try std.testing.expectEqual(row[0], reads(o.bytes.items));
    }
}
