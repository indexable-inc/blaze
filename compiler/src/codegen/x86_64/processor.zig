//! Whether code only asks the processor what it is, by the bytes of its instructions.
const std = @import("std");

/// Whether every instruction of `code` is `cpuid`, `xgetbv` or one that changes only general registers from others: `mov`, `xchg`, `or`
/// and `shl`, which the texts around those two need. None of them reads or writes memory, enters the system or jumps,
/// so the code does no io. Bytes that are not in this list are refused, whatever they do.
pub fn asks(code: []const u8) bool {
    var i: usize = 0;
    while (i < code.len) {
        const rex: u8 = if (code[i] & 0xf0 == 0x40) code[i] else 0;
        i += @intFromBool(rex != 0);
        const rest = code[i..];
        if (rex == 0) {
            if (for ([_][]const u8{ "\x0f\xa2", "\x0f\x01\xd0" }) |known| {
                if (std.mem.startsWith(u8, rest, known)) break known.len;
            } else null) |n| {
                i += n;
                continue;
            }
        }
        if (rest.len == 0) return false;
        // `xchg` with rax has its register in the first byte.
        if (rest[0] & 0xf8 == 0x90) {
            if (stack(rest[0], rex)) return false;
            i += 1;
            continue;
        }
        if (rest.len < 2) return false;
        const modrm = rest[1];
        // Every other form has an address.
        if (modrm < 0xc0 or stack(modrm, rex)) return false;
        i += switch (rest[0]) {
            0x87, 0x89, 0x8b, 0x09, 0x0b => if (stack(modrm >> 3, rex >> 2)) return false else 2,
            0xc1 => if (modrm >> 3 & 7 != 4 or rest.len < 3) return false else 3,
            else => return false,
        };
    }
    return code.len != 0;
}

/// Whether the low three bits of `field`, and the low one of `high` as the fourth, name rsp.
fn stack(field: u8, high: u8) bool {
    return field & 7 == 4 and high & 1 == 0;
}

test "codegen.x86_64 code that only asks the processor is known by its instructions" {
    const asmr = @import("../assembler.zig");
    const x86 = @import("asm.zig");
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    for ([_]struct { bool, []const u8 }{
        .{ true, "cpuid" },
        .{ true, "xgetbv" },
        .{ true, "mov r10, rbx\ncpuid\nxchg r10, rbx" },
        .{ true, "mov esi, ebx\ncpuid\nxchg esi, ebx" },
        .{ true, "xgetbv\nshl rdx, 32\nor rax, rdx" },
        .{ true, "cpuid\nxchg rax, r12\nmov r12, rsi" },
        .{ false, "" },
        .{ false, "syscall" },
        .{ false, "cpuid\nsyscall" },
        .{ false, "int 0x80" },
        .{ false, "rdtsc" },
        .{ false, "rdtscp" },
        .{ false, "in al, dx" },
        .{ false, "cpuid\nmov [r10], eax" },
        .{ false, "cpuid\nmov eax, [r10]" },
        .{ false, "xchg [r10], rax" },
        .{ false, "mov rsp, rax\ncpuid" },
        .{ false, "xchg rax, rsp" },
        .{ false, "or rsp, rax" },
        .{ false, "shl rsp, 4" },
        .{ false, "sar rdx, 4" },
        .{ false, "cpuid\n2: jmp 2b" },
        .{ false, "call rax" },
        .{ false, "xsetbv" },
        .{ false, "wbinvd" },
        // Bytes that nobody named, and one instruction cut short.
        .{ false, ".byte 0x0f" },
        .{ false, ".byte 0x66, 0x0f, 0xa2" },
        .{ false, "cpuid\n.byte 0x0f, 0x01" },
        .{ false, "cpuid\n.byte 0x48" },
        .{ false, "cpuid\n.byte 0xc1, 0xe2" },
    }) |row| {
        errdefer std.debug.print("{s}\n", .{row[1]});
        var o: asmr.Output = .{ .a = arena.allocator() };
        var t: x86.Target = .{};
        try asmr.assemble(&o, row[1], x86.Target.comments, &t);
        try o.finish();
        try std.testing.expectEqual(row[0], asks(o.bytes.items));
    }
}
