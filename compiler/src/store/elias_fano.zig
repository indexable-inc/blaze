//! Blocked Elias–Fano for nondecreasing u32 offsets.
//! Each block has its own origin and low width so one long line cannot
//! inflate the rest of a file. A directory entry seeks directly to a block.
//! The high bitmap fits in eight words even for a gap of 2^32 - 1.
const std = @import("std");
const Allocator = std.mem.Allocator;
const block_size = 256;
const header_bits = 5;

const Entry = struct {
    base: u32,
    start: u32,
};

const Layout = struct {
    width: u5,
    low_words: usize,
    high_words: usize,

    fn of(values: []const u32) Layout {
        const span = values[values.len - 1] - values[0];
        // span >> width < 256, so the final one is at most 255 + 255.
        const width: u5 = @intCast(32 - @clz(span / block_size));
        return .{
            .width = width,
            .low_words = lowWords(values.len, width),
            .high_words = wordsFor(values.len + (span >> width)),
        };
    }

    fn wordsFor(bits: usize) usize {
        return (bits + 63) / 64;
    }

    fn lowWords(count: usize, width: u5) usize {
        return wordsFor(header_bits + count * width);
    }
};

pub const EliasFano = struct {
    len: usize,
    directory: []const Entry,
    words: []const u64,

    pub fn encode(alloc: Allocator, values: []const u32) error{ NotMonotone, TooManyOffsets, OutOfMemory }!EliasFano {
        // At most 105 words per 256 values, including the width header.
        // A u32 length thus bounds every directory offset to u32.
        if (values.len > std.math.maxInt(u32)) return error.TooManyOffsets;
        if (!std.sort.isSorted(u32, values, {}, std.sort.asc(u32))) return error.NotMonotone;

        const directory = try alloc.alloc(Entry, (values.len + block_size - 1) / block_size);
        errdefer alloc.free(directory);
        var total: usize = 0;
        var blocks = std.mem.window(u32, values, block_size, block_size);
        for (directory) |*entry| {
            const block = blocks.next().?;
            const layout = Layout.of(block);
            entry.* = .{ .base = block[0], .start = @intCast(total) };
            total += layout.low_words + layout.high_words;
        }
        const words = try alloc.alloc(u64, total);
        @memset(words, 0);
        blocks.reset();
        for (directory) |entry| {
            const block = blocks.next().?;
            const layout = Layout.of(block);
            const low = words[entry.start..][0..layout.low_words];
            const high = words[entry.start + layout.low_words ..][0..layout.high_words];
            low[0] = layout.width;
            for (block, 0..) |value, i| {
                const delta = value - entry.base;
                putLow(low, i, layout.width, delta);
                // Adding i makes even repeated quotients strictly increasing.
                const bit = i + (delta >> layout.width);
                high[bit / 64] |= @as(u64, 1) << @truncate(bit);
            }
        }
        return .{ .len = values.len, .directory = directory, .words = words };
    }

    pub fn deinit(self: *EliasFano, alloc: Allocator) void {
        alloc.free(self.words);
        alloc.free(self.directory);
        self.* = undefined;
    }

    pub fn sizeBytes(self: EliasFano) usize {
        return @sizeOf(EliasFano) + self.directory.len * @sizeOf(Entry) + self.words.len * @sizeOf(u64);
    }

    pub fn get(self: *const EliasFano, index: usize) ?u32 {
        if (index >= self.len) return null;
        const entry = self.directory[index / block_size];
        const i = index % block_size;
        const count = @min(block_size, self.len - (index - i));
        const words = self.words[entry.start..];
        const width: u5 = @truncate(words[0]);
        const split = Layout.lowWords(count, width);
        const quotient: u32 = @intCast(select1(words[split..], i) - i);
        return entry.base + ((quotient << width) | readLow(words[0..split], i, width));
    }
};

fn mask(width: u5) u64 {
    return (@as(u64, 1) << width) - 1;
}

fn putLow(words: []u64, i: usize, width: u5, delta: u32) void {
    const bit = header_bits + i * width;
    const shift: u6 = @truncate(bit);
    const value = delta & mask(width);
    words[bit / 64] |= value << shift;
    if (@as(usize, shift) + width > 64) words[bit / 64 + 1] |= value >> -%shift;
}

fn readLow(words: []const u64, i: usize, width: u5) u32 {
    const bit = header_bits + i * width;
    const shift: u6 = @truncate(bit);
    var value = words[bit / 64] >> shift;
    if (@as(usize, shift) + width > 64) value |= words[bit / 64 + 1] << -%shift;
    return @intCast(value & mask(width));
}

/// Zero-based rank within one block. The encoder sets exactly one bit per
/// offset, so a valid rank always resolves before the next block.
fn select1(high: []const u64, rank: usize) usize {
    var left = rank;
    for (0..8) |j| {
        var word = high[j];
        const ones = @popCount(word);
        if (left >= ones) {
            left -= ones;
            continue;
        }
        var position = j * 64;
        // Narrow to one byte, then clear at most seven lower ones.
        inline for (.{ 32, 16, 8 }) |half| {
            const lower = @popCount(word & ((@as(u64, 1) << half) - 1));
            if (left >= lower) {
                left -= lower;
                word >>= half;
                position += half;
            }
        }
        while (left != 0) : (left -= 1) word &= word - 1;
        return position + @ctz(word);
    }
    unreachable;
}
