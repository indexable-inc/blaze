//! Thread-locals in a Mach-O image. Code calls through a three-word descriptor, which the loader
//! rewrites: {its own function, a key, where the thread-local lies in the thread's block}.
//!
//! The loader takes the block from `malloc`, so a section's alignment is not kept: only 16 bytes hold.
//! For more, the block is a pointer and slack around an aligned block of our own, and code calls
//! through our descriptors {`code`, the one that the loader knows, offset}. The site is the same.
const std = @import("std");
const enc = @import("aarch64.zig").enc;
const ssa = @import("../ir/ssa/mod.zig");
const wire = @import("macho_layout.zig");
const descriptor_size = wire.ThreadSections.descriptor_size;

pub const bootstrap = "_tlv_bootstrap";
/// After the descriptor's address in x0. The function changes x0, x16, x17 and x30, and vectors from 16 up.
pub const call = [2]u32{ 0xF9400010, enc.blr(16) }; // ldr x16, [x0]

/// A word that the loader fills. `at` counts from the start of the data segment.
pub const Slot = struct {
    at: u64,
    /// In the loader's form, without the distance to the next one.
    value: u64,

    pub const is_bind = @as(u64, 1) << 63;

    pub fn bind(import: u64) u64 {
        return is_bind | import;
    }
};

pub const Plan = struct {
    threads: ssa.Threads,
    template: u32,
    /// Our own descriptors and code, because `malloc` does not align enough.
    aligned: bool,

    pub fn of(threads: ssa.Threads, globals_len: usize) error{InvalidThreadLocal}!?Plan {
        if (threads.offsets.len == 0) return null;
        if (threads.offsets.len > 1 << 24) return error.InvalidThreadLocal;
        return .{
            .threads = threads,
            .template = try threads.template(globals_len),
            .aligned = threads.alignment > 16,
        };
    }

    pub fn sections(p: Plan) wire.ThreadSections {
        const count: u32 = @intCast(p.threads.offsets.len);
        if (p.aligned) {
            return .{
                .descriptors = count + 1,
                .loaded = 1,
                .template = 0,
                .zeros = @as(u64, p.threads.size) + p.slack(),
            };
        }
        // The loader ignores a block without a size.
        const zeros = p.threads.size - p.template;
        return .{
            .descriptors = count,
            .loaded = count,
            .template = p.template,
            .zeros = if (p.threads.size == 0) 8 else zeros,
        };
    }

    fn slack(p: Plan) u32 {
        return 8 + p.threads.alignment - 1;
    }

    /// Where the descriptor of a thread-local lies behind the imported addresses.
    pub fn descriptor(p: Plan, number: u32) error{InvalidThreadLocal}!u64 {
        _ = try p.threads.offset(number);
        return (@as(u64, number) + @intFromBool(p.aligned)) * descriptor_size;
    }

    pub fn slotCount(p: Plan) usize {
        return if (p.aligned) 1 + 2 * p.threads.offsets.len else p.threads.offsets.len;
    }

    /// `links`: the segment's first pages, with `imports` addresses in front and the loader's function last among them.
    /// `code` and `segment` are offsets in the image.
    pub fn writeDescriptors(p: Plan, links: []u8, slots: []Slot, imports: usize, code: u64, segment: u64) void {
        const first = imports * 8;
        const loader = Slot.bind(imports - 1);
        if (p.aligned) slots[0] = .{ .at = first, .value = loader };
        for (p.threads.offsets, 0..) |offset, k| {
            const at = first + (k + @intFromBool(p.aligned)) * descriptor_size;
            std.mem.writeInt(u64, links[at + 16 ..][0..8], offset, .little);
            if (p.aligned) {
                slots[1 + 2 * k] = .{ .at = at, .value = code };
                slots[2 + 2 * k] = .{ .at = at + 8, .value = segment + first };
            } else slots[k] = .{ .at = at, .value = loader };
        }
    }

    const code_words = 27;

    pub fn codeSize(p: Plan) usize {
        return if (p.aligned) code_words * 4 else 0;
    }

    /// The function of our own descriptors. It keeps what the loader's keeps.
    pub fn writeCode(p: Plan, out: []u8, address: u64, globals: u64) error{AdrpOutOfRange}!void {
        if (!p.aligned) return;
        const shift: u6 = @intCast(@ctz(p.threads.alignment));
        const from = globals + p.threads.at;
        const pages = std.math.cast(
            i21,
            @as(i64, @intCast(from >> 12)) - @as(i64, @intCast((address + 16 * 4) >> 12)),
        ) orelse return error.AdrpOutOfRange;
        const words = [code_words]u32{
            0xA9BF7BE0, // stp x0, x30, [sp, #-16]!
            0xF9400400, // ldr x0, [x0, #8]
            call[0],
            call[1],
            0xF9400011, // ldr x17, [x0]
            enc.cbz(17, 5),
            0xA8C17BF0, // ready: ldp x16, x30, [sp], #16
            0xF9400A10, // ldr x16, [x16, #16]
            enc.addRegLsl(0, 17, 16, 0),
            enc.RET,
            // The thread's first use.
            enc.addImm(17, 0, @truncate(p.slack()), false),
            enc.addImm(17, 17, @intCast(p.slack() >> 12), true),
            enc.lsrImm(17, 17, shift),
            enc.lslImm(17, 17, shift),
            0xF9000011, // str x17, [x0]
            0xA9BF0BE1, // stp x1, x2, [sp, #-16]!
            enc.adrp(0, pages),
            enc.addImm(0, 0, @truncate(from), false),
            enc.movz(1, @truncate(p.template), 0),
            enc.movk(1, @truncate(p.template >> 16), 1),
            enc.cbz(1, 5), // copy: eight bytes at a time, the last ones first
            0xD1002021, // sub x1, x1, #8
            enc.ldrRegShift(2, 0, 1, false),
            enc.strRegShift(2, 17, 1, false),
            enc.b(-4), // copy
            0xA8C10BE1, // ldp x1, x2, [sp], #16
            enc.b(-20), // ready
        };
        for (words, 0..) |word, k| std.mem.writeInt(u32, out[k * 4 ..][0..4], word, .little);
    }
};
