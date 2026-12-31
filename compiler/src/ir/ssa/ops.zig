//! Opcode semantics and operand layout for columnar SSA.
const std = @import("std");
const assert = std.debug.assert;
pub const IrType = enum(u8) {
    void = 0,
    i1 = 1,
    u8 = 2,
    u32 = 3,
    u64 = 4,
    ptr = 5,

    u16 = 6,
    f32 = 7,
    f64 = 8,
    u8x8,
    u8x16,
    u16x4,
    u16x8,
    u32x2,
    u32x4,
    u64x1,
    u64x2,
    f32x2,
    f32x4,
    f64x1,
    f64x2,
    // Result only. ret reads two words from its stack object. The first
    // call operand is the destination stack object, never a physical arg.
    pair64,
    pair_ff,
    pair_if,
    pair_fi,
    /// Both words in the first vector register: a 128-bit float.
    pair_quad,
    /// Three or four floats, each at the low end of a vector register and of a word of the stack object.
    floats3,
    floats4,
    /// The words of a 128-bit float argument, always next to each other. The low one takes
    /// the next vector register, the high one the upper half of the same register.
    quad_lo,
    quad_hi,
    // AAPCS64 passes an indirect result pointer in x8 outside the GP bank.
    arm_result,
    variadic_ptr,
    /// The callee of a call that follows this convention where it is not the system's.
    sysv_ptr,
    win64_ptr,

    pub fn convention(self: IrType) @import("convention.zig").Choice {
        return if (self == .sysv_ptr) .sysv else if (self == .win64_ptr) .win64 else .system;
    }

    pub fn isPair(self: IrType) bool {
        return self.parts() != 0;
    }

    /// Words of the stack object behind a result that takes one, else 0.
    pub fn parts(self: IrType) u8 {
        return switch (self) {
            .pair64, .pair_ff, .pair_if, .pair_fi, .pair_quad => 2,
            .floats3 => 3,
            .floats4 => 4,
            else => 0,
        };
    }

    /// Log base two of the access size in bytes.
    pub const AtomicWidth = enum(u2) { byte, half, word, double };

    pub fn atomicWidth(self: IrType) ?AtomicWidth {
        return switch (self) {
            .u8 => .byte,
            .u16 => .half,
            .u32 => .word,
            .u64 => .double,
            .void,
            .ptr,
            .i1,
            .f32,
            .f64,
            .u8x8,
            .u8x16,
            .u16x4,
            .u16x8,
            .u32x2,
            .u32x4,
            .u64x1,
            .u64x2,
            .f32x2,
            .f32x4,
            .f64x1,
            .f64x2,
            .pair64,
            .pair_ff,
            .pair_if,
            .pair_fi,
            .pair_quad,
            .floats3,
            .floats4,
            .quad_lo,
            .quad_hi,
            .arm_result,
            .variadic_ptr,
            .sysv_ptr,
            .win64_ptr,
            => null,
        };
    }

    pub fn isInt(self: IrType) bool {
        return self == .i1 or self == .u8 or self == .u16 or self == .u32 or self == .u64;
    }

    pub fn isIntOrPtr(self: IrType) bool {
        return self == .ptr or
            self == .arm_result or
            self == .variadic_ptr or
            self == .sysv_ptr or
            self == .win64_ptr or
            self == .quad_lo or
            self == .quad_hi or
            self.isInt();
    }

    pub fn isFloat(self: IrType) bool {
        return self == .f32 or self == .f64;
    }

    /// Whether a register that holds one type holds the other: the same kind of register, and as much of it.
    /// A comparison fills its register, so it is a word of any width.
    pub fn sameRegister(self: IrType, other: IrType) bool {
        const words = (self.isInt() or self == .ptr) and (other.isInt() or other == .ptr);
        if (self.isVector() and other.isVector()) return self.byteWidth() == other.byteWidth();
        return self == other or (words and (self == .i1 or other == .i1 or self.byteWidth() == other.byteWidth()));
    }

    pub fn isVector(self: IrType) bool {
        return self.lane() != self;
    }

    pub fn lane(self: IrType) IrType {
        return switch (self) {
            .u8x8, .u8x16 => .u8,
            .u16x4, .u16x8 => .u16,
            .u32x2, .u32x4 => .u32,
            .u64x1, .u64x2 => .u64,
            .f32x2, .f32x4 => .f32,
            .f64x1, .f64x2 => .f64,
            .pair64,
            .pair_ff,
            .pair_if,
            .pair_fi,
            .pair_quad,
            .floats3,
            .floats4,
            .quad_lo,
            .quad_hi,
            .arm_result,
            .variadic_ptr,
            .sysv_ptr,
            .win64_ptr,
            .void,
            .ptr,
            .i1,
            .u8,
            .u16,
            .u32,
            .u64,
            .f32,
            .f64,
            => self,
        };
    }

    pub fn byteWidth(self: IrType) u8 {
        return switch (self) {
            .void => 0,
            .i1, .u8 => 1,
            .u16 => 2,
            .u32, .f32 => 4,
            .u64,
            .ptr,
            .arm_result,
            .variadic_ptr,
            .sysv_ptr,
            .win64_ptr,
            .f64,
            .quad_lo,
            .quad_hi,
            .u8x8,
            .u16x4,
            .u32x2,
            .u64x1,
            .f32x2,
            .f64x1,
            => 8,
            .u8x16, .u16x8, .u32x4, .u64x2, .f32x4, .f64x2, .pair64, .pair_ff, .pair_if, .pair_fi, .pair_quad => 16,
            .floats3 => 24,
            .floats4 => 32,
        };
    }
};

/// Share the effectful variadic instruction layout for operand remapping,
/// liveness and memory barriers. Reserve a class outside Darwin syscalls.
pub const Neon = enum(u8) {
    load,
    splat,
    eq,
    and_,
    or_,
    xor,
    max,
    min,
    shrn,
    tbl,
    sum,
    pmax,
    rev16,
    pub const decode = VectorOp.decode;

    pub fn binary(self: Neon) bool {
        return self.vectorOp().binary();
    }

    pub fn vectorResult(self: Neon) bool {
        return self.vectorOp().vectorResult();
    }

    pub fn vectorOp(self: Neon) VectorOp {
        return switch (self) {
            inline else => |op| @field(VectorOp, @tagName(op)),
        };
    }
};

/// Reserved for decoding signed high multiplies in older SSA records.
pub const SMULH = 0x534d0000;

/// One instruction of a processor that works on registers alone: what `encoded` holds in `aux`.
/// On AArch64 it is the instruction word without its registers, which follow from the operands: result in bits 0 to 4,
/// operands in bits 5 to 9, 16 to 20 and 10 to 14; until the registers are known, the two lowest bits of an operand's
/// place say how much of it the instruction reads, see `reads`. On x86-64 bits 21 to 31 carry a 128-bit SSE opcode and
/// form (`X86`) while bits 1 to 20 remain zero so `takes` holds identically.
pub const Encoded = packed struct(u32) {
    /// The first operand is in the register of the result, and the others follow. In the word this bit is zero.
    onto: bool,
    rest: u31,

    pub const most = 3;
    const places: [most]u5 = .{ 5, 16, 10 };
    /// How much of an operand it reads. A processor writes zeros above such a result, but nobody asks for that yet.
    pub const Part = enum(u2) { whole, low4, low8, _ };

    /// x86-64 pure integer/crypto/shuffle/permute register-only SSE (128-bit) and VEX (256-bit)
    /// instructions packed in bits 21..31 (disjoint from `fields` and `takes`). Excludes MXCSR-dependent
    /// FP ops and partial-result ops.
    pub const X86 = struct {
        pub const Kind = enum(u3) {
            /// `0F 38 op /r` tied 2-op (`sha256msg1`, `sha256msg2`, `sha1msg1`, `sha1msg2`, `sha1nexte`).
            op_0f38 = 1,
            /// `0F 38 op /r` tied 3-op with implicit `xmm0` (`sha256rnds2`).
            op_0f38_xmm0 = 2,
            /// `66 0F 38 op /r` tied 2-op (`aesenc`, `pshufb`, ...) or non-tied 1-op (`aesimc`, `phminposuw`).
            op_66_0f38 = 3,
            /// `66 0F op /r` tied 2-op (`packssdw`, `pavgb`, `pmaddwd`, `psllw/d/q`, ...).
            op_66_0f = 4,
            /// `VEX.256.66.0F.W0 op /r` 3-reg non-destructive (`vpacksswb/uswb/ssdw`, `vpavgb/w`, `vpmulhuw/hw`,
            /// `vpmaddwd`, `vpsadbw`). In SSA `.encoded`, `onto` selects low (`false`) vs high (`true`) 128-bit half.
            vex256_66_0f = 5,
            /// `VEX.256.66.0F38.W0 op /r` 3-reg non-destructive (`vpshufb`, `vpmaddubsw`, `vpsign*`, `vpmulhrsw`,
            /// `vpermilps/pd`, `vpermps`, `vpackusdw`, `vpermd`, `vpsrlvd/ravd/llvd`, `vgf2p8mulb`, `vaes*`).
            vex256_66_0f38 = 6,
            /// `VEX.256.66.0F38.W1 op /r` 3-reg non-destructive (`vpsrlvq`, `vpsllvq`).
            vex256_66_0f38_w1 = 7,
        };

        const reserved_mask: u32 = 0x001f_fffe;
        comptime {
            assert(reserved_mask == ((@as(u32, 1) << 21) - 1) ^ 1);
            assert((Encoded.fields(Encoded.most) & ~reserved_mask) == 1);
        }

        kind: Kind,
        opcode: u8,
        onto: bool,

        pub fn isWide256(self: X86) bool {
            return switch (self.kind) {
                .vex256_66_0f, .vex256_66_0f38, .vex256_66_0f38_w1 => true,
                .op_0f38, .op_0f38_xmm0, .op_66_0f38, .op_66_0f => false,
            };
        }

        /// Whether `(kind, opcode, onto)` names a pure, full-width, non-MXCSR, non-flag instruction.
        pub fn isValid(self: X86) bool {
            return switch (self.kind) {
                .op_0f38 => self.onto and switch (self.opcode) {
                    0xc8, 0xc9, 0xca, 0xcc, 0xcd => true,
                    else => false,
                },
                .op_0f38_xmm0 => self.onto and self.opcode == 0xcb,
                .op_66_0f38 => if (self.onto) switch (self.opcode) {
                    0x00, 0x04, 0x08, 0x09, 0x0a, 0x0b, 0x2b, 0xcf, 0xdc, 0xdd, 0xde, 0xdf => true,
                    else => false,
                } else switch (self.opcode) {
                    0x41, 0xdb => true,
                    else => false,
                },
                .op_66_0f => self.onto and switch (self.opcode) {
                    0x63,
                    0x67,
                    0x6b,
                    0xd1,
                    0xd2,
                    0xd3,
                    0xe0,
                    0xe1,
                    0xe2,
                    0xe3,
                    0xe4,
                    0xe5,
                    0xf1,
                    0xf2,
                    0xf3,
                    0xf5,
                    0xf6,
                    => true,
                    else => false,
                },
                .vex256_66_0f => switch (self.opcode) {
                    0x63, 0x67, 0x6b, 0xe0, 0xe3, 0xe4, 0xe5, 0xf5, 0xf6 => true,
                    else => false,
                },
                .vex256_66_0f38 => switch (self.opcode) {
                    0x00,
                    0x04,
                    0x08,
                    0x09,
                    0x0a,
                    0x0b,
                    0x0c,
                    0x0d,
                    0x16,
                    0x2b,
                    0x36,
                    0x45,
                    0x46,
                    0x47,
                    0xcf,
                    0xdc,
                    0xdd,
                    0xde,
                    0xdf,
                    => true,
                    else => false,
                },
                .vex256_66_0f38_w1 => switch (self.opcode) {
                    0x45, 0x47 => true,
                    else => false,
                },
            };
        }

        pub fn encode(self: X86) Encoded {
            assert(self.isValid());
            const raw: u32 = @intFromBool(self.onto) |
                (@as(u32, @backingInt(self.kind)) << 21) |
                (@as(u32, self.opcode) << 24);
            assert((raw & reserved_mask) == 0);
            return @bitCast(raw);
        }

        pub fn decode(code: Encoded) ?X86 {
            const raw = code.encode();
            if ((raw & reserved_mask) != 0) return null;
            const kind: Kind = switch (@as(u3, @truncate(raw >> 21))) {
                1 => .op_0f38,
                2 => .op_0f38_xmm0,
                3 => .op_66_0f38,
                4 => .op_66_0f,
                5 => .vex256_66_0f,
                6 => .vex256_66_0f38,
                7 => .vex256_66_0f38_w1,
                else => return null,
            };
            const x: X86 = .{ .kind = kind, .opcode = @truncate(raw >> 24), .onto = code.onto };
            return if (x.isValid()) x else null;
        }
    };

    /// The word with these registers. `sources`: without the operand that `onto` speaks of.
    pub fn with(self: Encoded, to: u5, sources: []const u5) u32 {
        var word = self.encode() & ~fields(sources.len) | to;
        for (sources, places[0..sources.len]) |r, at| word |= @as(u32, r) << at;
        return word;
    }

    /// Whether it leaves room for this many operands.
    pub fn takes(self: Encoded, operands: usize) bool {
        if (X86.decode(self)) |x| {
            if (x.isWide256()) return operands == 4;
        }
        if (operands == 0 or operands > most) return false;
        var known: u32 = @intFromBool(self.onto);
        for (0..operands) |j| {
            if (self.part(j) == @as(Part, @fromBackingInt(3))) return false;
            known |= @as(u32, 3) << self.place(j);
        }
        return self.encode() & fields(operands - @intFromBool(self.onto)) & ~known == 0;
    }

    /// How many of the low bytes of operand `j` it reads. Null: maybe all.
    pub fn reads(self: Encoded, j: usize) ?u32 {
        if (X86.decode(self) != null) return null;
        return switch (self.part(j)) {
            .low4 => 4,
            .low8 => 8,
            else => null,
        };
    }

    /// `x`: how much it reads of operand `j`, of which nothing was said before.
    pub fn reading(self: Encoded, j: usize, x: Part) Encoded {
        return @bitCast(self.encode() | @as(u32, @backingInt(x)) << self.place(j));
    }

    fn part(self: Encoded, j: usize) Part {
        return @fromBackingInt(@as(u2, @truncate(self.encode() >> self.place(j))));
    }

    /// Of the operand in the register of the result, the place starts behind the bit of `onto`.
    fn place(self: Encoded, j: usize) u5 {
        if (!self.onto) return places[j];
        return if (j == 0) 1 else places[j - 1];
    }

    fn fields(sources: usize) u32 {
        var all: u32 = 31;
        for (places[0..sources]) |at| all |= @as(u32, 31) << at;
        return all;
    }

    pub fn encode(self: Encoded) u32 {
        return @bitCast(self);
    }
};

/// Internal operations share the existing variadic operand table. Keep
/// source-level intrinsic overload resolution limited to the Neon subset.
pub const VectorOp = enum(u8) {
    load,
    splat,
    eq,
    and_,
    or_,
    xor,
    max,
    min,
    shrn,
    tbl,
    sum,
    pmax,
    rev16,
    vload128,
    vstore128,
    vsplat64,
    vsplat32,
    vadd_u64x2,
    vmul_u64x2,
    vadd_f64x2,
    vmla_f64x2,
    vmla_f32x4,
    vadd_u32x4,
    vmla_u32x4,
    vsum_u64x2,
    vand128,
    vxor128,
    viota64,
    vpaddl_u8x16,
    vmask_u8x16,
    /// Compares and swaps 16 bytes at `b`. `a` names four private words, the expected value and
    /// then the new one. The first two become what memory held.
    cas128,
    // Two vectors in, one out: `lanewise` is true from here on.
    vor128,
    vadd_u8x16,
    vadd_u16x8,
    vsub_u8x16,
    vsub_u16x8,
    vsub_u32x4,
    vsub_u64x2,
    vmul_u16x8,
    vmul_u32x4,
    veq_u8x16,
    veq_u16x8,
    veq_u32x4,
    vgt_i8x16,
    vgt_i16x8,
    vgt_i32x4,
    vqadd_u8x16,
    vqadd_u16x8,
    vqadd_i8x16,
    vqadd_i16x8,
    vqsub_u8x16,
    vqsub_u16x8,
    vqsub_i8x16,
    vqsub_i16x8,
    vadd_f32x4,
    vsub_f32x4,
    vsub_f64x2,
    vmul_f32x4,
    vmul_f64x2,
    vdiv_f32x4,
    vdiv_f64x2,
    vlow_u8x16,
    vlow_u16x8,
    vlow_u32x4,
    vlow_u64x2,
    vhigh_u8x16,
    vhigh_u16x8,
    vhigh_u32x4,
    vhigh_u64x2,
    /// Unlike wrapping byte ADDV (.sum), these produce the exact scalar result.
    vsum_u8x16,
    vsum_u32x4,
    vpopcnt128,
    /// Per-byte bit population count (16 x u8 -> 16 x u8, values in 0..=8).
    vcnt128,
    /// The two words of a vector, and a vector of two words.
    vword0,
    vword1,
    vwords,
    /// Bits of the first input where the destination has a one, of the second where it has a zero.
    vpick128,

    // Each lane by the lane of the second input, modulo the width. Only ARM has these and the five that follow.
    vshl_u8x16,
    vshl_u16x8,
    vshl_u32x4,
    vshl_u64x2,
    vshr_u8x16,
    vshr_u16x8,
    vshr_u32x4,
    vshr_u64x2,
    vshr_i8x16,
    vshr_i16x8,
    vshr_i32x4,
    vshr_i64x2,
    /// The even lanes of the first input, then those of the second: the low half of every lane that is twice as wide.
    /// Only ARM has these.
    veven_u8x16,
    veven_u16x8,
    veven_u32x4,
    /// The odd lanes in the same order, and the sums of each even lane with the odd one after it.
    vodd_u8x16,
    vodd_u16x8,
    vodd_u32x4,
    vpairs_u8x16,
    vpairs_u16x8,
    vpairs_u32x4,
    // All lanes by the same number, which the instruction holds: see `Turn`.
    vshli,
    vshri,
    vsari,
    /// To the left. What leaves a lane at the top comes in at the bottom.
    vroli,

    // The instruction `Encoded` in a constant, which comes before the result, on one to three vectors.
    // With `onto` the result is one more input.
    vcode1,
    vcode2,
    vcode3,
    vonto1,
    vonto2,

    /// The low byte of each product.
    vmul_u8x16,
    /// The 16 bytes that begin `by` bytes into the first input, with the second behind it. The width is 16.
    vwindow,
    /// Four 32-bit lanes picked from the first input by the 2-bit indices in the low byte of the second operand.
    vshuf_u32x4,
    /// Add double lanes zero and one in that order.
    vsum_f64x2,
    /// Pack two 128-bit vectors into a 256-bit vector (`(lo, hi, dst256)`).
    vpair256,
    /// Extract low 128-bit lane from a 256-bit vector (`(src256, dst128)`).
    vlo128,
    /// Extract high 128-bit lane from a 256-bit vector (`(src256, dst128)`).
    vhi128,
    /// Pack two 256-bit vectors into a 512-bit vector (`(lo256, hi256, dst512)`).
    vpair512,
    /// Extract low 256-bit lane from a 512-bit vector (`(src512, dst256)`).
    vlo256,
    /// Extract high 256-bit lane from a 512-bit vector (`(src512, dst256)`).
    vhi256,
    /// Widen low two f32 lanes (`[0, 1]`) to two f64 lanes (`f64x2`).
    /// In wide (256-bit) mode, widens all four f32 lanes of a 16-byte source into a 32-byte `f64x4` result.
    /// In 512-bit mode, widens all eight f32 lanes of a 32-byte source into a 64-byte `f64x8` result
    /// (supported by the IR, x86-64 encoder, and verifier; `avx2_pair` currently emits the 256-bit form).
    vf32_to_f64_lo,
    /// Widen high two f32 lanes (`[2, 3]`) to two f64 lanes (`f64x2`).
    vf32_to_f64_hi,

    /// For the instruction with this number of operands.
    pub fn encoded(onto: bool, operands: usize) VectorOp {
        return if (onto)
            ([_]VectorOp{ .vonto1, .vonto2 })[operands - 2]
        else
            ([_]VectorOp{ .vcode1, .vcode2, .vcode3 })[operands - 1];
    }

    /// The vectors that an instruction of the processor reads beside its result, null for every other operation.
    pub fn sources(self: VectorOp) ?u8 {
        return switch (self) {
            .vcode1, .vonto1 => 1,
            .vcode2, .vonto2 => 2,
            .vcode3 => 3,
            else => null,
        };
    }

    /// The number in an instruction that shifts by a constant: `w + n`, where `w` is the width of a lane in bits and
    /// `0 < n < w`. So one number says both.
    pub const Turn = struct {
        width: u8,
        by: u8,

        pub fn of(number: u8) ?Turn {
            if (number < 8 or number >= 128) return null;
            const width = std.math.floorPowerOfTwo(u8, number);
            return if (number == width) null else .{ .width = width, .by = number - width };
        }

        pub fn encode(self: Turn, op: VectorOp) u32 {
            assert(op.immediate() and self.by != 0 and self.by < self.width);
            return op.encode() | @as(u32, self.width + self.by) << 8;
        }

        pub fn encodeWide(self: Turn, op: VectorOp) u32 {
            return self.encode(op) | wide_flag;
        }

        pub fn encodeWide512(self: Turn, op: VectorOp) u32 {
            return self.encode(op) | wide512_flag;
        }
    };

    /// Whether `Turn` belongs to it. `encode` alone is not an operation then.
    pub fn immediate(self: VectorOp) bool {
        return switch (self) {
            .vshli, .vshri, .vsari, .vroli, .vwindow => true,
            else => false,
        };
    }

    pub fn turn(aux: u32) ?Turn {
        return .of(@truncate((aux >> 8) & 0x7f));
    }

    /// Bit 15 marks a 256-bit wide vector instruction operating on 32-byte homes / YMM registers.
    pub const wide_flag: u32 = 0x8000;
    /// Bit 31 marks a 512-bit wide vector instruction operating on 64-byte homes / ZMM registers.
    pub const wide512_flag: u32 = 0x8000_0000;

    pub fn isWide(aux: u32) bool {
        return (aux & wide_flag) != 0;
    }

    pub fn isWide512(aux: u32) bool {
        return (aux & wide512_flag) != 0;
    }

    pub fn isWideAny(aux: u32) bool {
        return (aux & (wide_flag | wide512_flag)) != 0;
    }

    pub fn vectorBytes(aux: u32) u32 {
        return if (isWide512(aux)) 64 else if (isWide(aux)) 32 else 16;
    }

    pub fn encodeWide(self: VectorOp) u32 {
        return self.encode() | wide_flag;
    }

    pub fn encodeWide512(self: VectorOp) u32 {
        return self.encode() | wide512_flag;
    }

    /// Whether this operation accepts `wide_flag` for 256-bit execution.
    pub fn supportsWide(self: VectorOp) bool {
        return switch (self) {
            .load,
            .vload128,
            .vstore128,
            .splat,
            .vsplat64,
            .vsplat32,
            .vand128,
            .vor128,
            .vxor128,
            .vpick128,
            .vadd_u8x16,
            .vadd_u16x8,
            .vadd_u32x4,
            .vadd_u64x2,
            .vsub_u8x16,
            .vsub_u16x8,
            .vsub_u32x4,
            .vsub_u64x2,
            .vmul_u8x16,
            .vmul_u16x8,
            .vmul_u32x4,
            .vmul_u64x2,
            .vmla_u32x4,
            .vmla_f64x2,
            .vmla_f32x4,
            .vcode2,
            .veq_u8x16,
            .veq_u16x8,
            .veq_u32x4,
            .vgt_i8x16,
            .vgt_i16x8,
            .vgt_i32x4,
            .vqadd_u8x16,
            .vqadd_u16x8,
            .vqadd_i8x16,
            .vqadd_i16x8,
            .vqsub_u8x16,
            .vqsub_u16x8,
            .vqsub_i8x16,
            .vqsub_i16x8,
            .vadd_f32x4,
            .vadd_f64x2,
            .vsub_f32x4,
            .vsub_f64x2,
            .vmul_f32x4,
            .vmul_f64x2,
            .vdiv_f32x4,
            .vdiv_f64x2,
            .vlow_u8x16,
            .vlow_u16x8,
            .vlow_u32x4,
            .vlow_u64x2,
            .vhigh_u8x16,
            .vhigh_u16x8,
            .vhigh_u32x4,
            .vhigh_u64x2,
            .vshl_u32x4,
            .vshr_u32x4,
            .vshr_i32x4,
            .vshl_u64x2,
            .vshr_u64x2,
            .vshr_i64x2,
            .vshli,
            .vshri,
            .vsari,
            .vroli,
            .vf32_to_f64_lo,
            .tbl,
            .vmask_u8x16,
            => true,
            else => false,
        };
    }

    /// Required byte width of operand `arg_index` when it denotes a vector home (`0` for scalar/non-home operands).
    pub fn slotBytes(self: VectorOp, aux_val: u32, arg_index: usize) u32 {
        if (self == .cas128) return 0;
        const argc = self.arity();
        if (arg_index >= argc) return 0;
        const is_slot = (self.vectorResult() and arg_index + 1 == argc) or
            (self == .vstore128 and arg_index == 1) or
            !self.scalarInput(arg_index);
        if (!is_slot) return 0;
        return switch (self) {
            .vpair256 => if (arg_index == 2) 32 else 16,
            .vlo128, .vhi128 => if (arg_index == 0) 32 else 16,
            .vpair512 => if (arg_index == 2) 64 else 32,
            .vlo256, .vhi256 => if (arg_index == 0) 64 else 32,
            .vf32_to_f64_lo => if (arg_index == 0 and isWideAny(aux_val))
                vectorBytes(aux_val) / 2
            else
                vectorBytes(aux_val),
            else => vectorBytes(aux_val),
        };
    }

    /// The bytes of a lane of an operation that shifts by lane.
    pub fn shifts(self: VectorOp) ?u8 {
        return switch (self) {
            .vshl_u8x16, .vshr_u8x16, .vshr_i8x16 => 1,
            .vshl_u16x8, .vshr_u16x8, .vshr_i16x8 => 2,
            .vshl_u32x4, .vshr_u32x4, .vshr_i32x4 => 4,
            .vshl_u64x2, .vshr_u64x2, .vshr_i64x2 => 8,
            else => null,
        };
    }

    /// The byte that is in all 16 places of the vector that this fills with the word. Null if they are not all the
    /// same.
    pub fn repeated(op: VectorOp, value: u64) ?u8 {
        const size: u32 = switch (op) {
            .splat => 1,
            .vsplat32 => 4,
            .vsplat64 => 8,
            else => return null,
        };
        const byte: u8 = @truncate(value);
        return for (std.mem.asBytes(&std.mem.nativeToLittle(u64, value))[0..size]) |b| {
            if (b != byte) break null;
        } else byte;
    }

    /// Whether the second operand is a scalar compile-time immediate (`shrn`, `vshuf_u32x4`).
    pub fn hasConstArg(self: VectorOp) bool {
        return self == .shrn or self == .vshuf_u32x4;
    }

    /// Whether `v` is in range for a compile-time immediate operand (`shrn`: 1..8, `vshuf_u32x4`: 0..255).
    pub fn validConstArg(self: VectorOp, v: u64) bool {
        return switch (self) {
            .shrn => v >= 1 and v <= 8,
            .vshuf_u32x4 => v <= 255,
            else => false,
        };
    }

    /// Whether operand `i` is a scalar. Every other operand is a vector.
    pub fn scalarInput(self: VectorOp, i: usize) bool {
        if (self.sources()) |n| return i == n;
        return switch (self) {
            .splat, .vsplat64, .vsplat32, .viota64 => i == 0,
            .shrn, .vshuf_u32x4 => i == 1,
            .vwords => true,
            else => false,
        };
    }

    /// A 64-bit broadcast copies bits, including the sign of zero and NaN payloads.
    pub fn accepts(self: VectorOp, i: usize, t: IrType) bool {
        if (self.scalarInput(i)) return t.isIntOrPtr() or (self == .vsplat64 and t == .f64);
        return t.isVector() and t.byteWidth() == 16;
    }

    /// The destination is an input too.
    pub fn updates(self: VectorOp) bool {
        return self == .vmla_u32x4 or
            self == .vmla_f64x2 or
            self == .vmla_f32x4 or
            self == .vpick128 or
            self == .vonto1 or
            self == .vonto2;
    }

    /// The instruction `v128` can hold it: the result depends on the operands alone.
    pub fn valued(self: VectorOp) bool {
        return switch (self) {
            .load,
            .vload128,
            .vstore128,
            .cas128,
            .vmla_u32x4,
            .vmla_f64x2,
            .vmla_f32x4,
            .vpick128,
            .vcode1,
            .vcode2,
            .vcode3,
            .vonto1,
            .vonto2,
            .vpair256,
            .vlo128,
            .vhi128,
            .vpair512,
            .vlo256,
            .vhi256,
            => false,
            else => true,
        };
    }

    /// The type of a `v128` that does this. Every vector of 16 bytes fits every operand.
    pub fn valueType(self: VectorOp) IrType {
        return if (self.vectorResult()) self.packet() orelse .u8x16 else self.resultType();
    }

    /// Register-only operations with two inputs and no destination read.
    pub fn packet(self: VectorOp) ?IrType {
        return switch (self) {
            .vand128,
            .vor128,
            .vxor128,
            .vadd_u8x16,
            .vsub_u8x16,
            .vmul_u8x16,
            .vwindow,
            .veq_u8x16,
            .vgt_i8x16,
            .vqadd_u8x16,
            .vqadd_i8x16,
            .vqsub_u8x16,
            .vqsub_i8x16,
            .vlow_u8x16,
            .vhigh_u8x16,
            .vshl_u8x16,
            .vshr_u8x16,
            .vshr_i8x16,
            .veven_u8x16,
            .vodd_u8x16,
            .vpairs_u8x16,
            => .u8x16,
            .vadd_u16x8,
            .vsub_u16x8,
            .vmul_u16x8,
            .veq_u16x8,
            .vgt_i16x8,
            .vqadd_u16x8,
            .vqadd_i16x8,
            .vqsub_u16x8,
            .vqsub_i16x8,
            .vlow_u16x8,
            .vhigh_u16x8,
            .vshl_u16x8,
            .vshr_u16x8,
            .vshr_i16x8,
            .veven_u16x8,
            .vodd_u16x8,
            .vpairs_u16x8,
            => .u16x8,
            .vadd_u32x4,
            .vsub_u32x4,
            .vmul_u32x4,
            .veq_u32x4,
            .vgt_i32x4,
            .vlow_u32x4,
            .vhigh_u32x4,
            .vshl_u32x4,
            .vshr_u32x4,
            .vshr_i32x4,
            .veven_u32x4,
            .vodd_u32x4,
            .vpairs_u32x4,
            => .u32x4,
            .vadd_u64x2,
            .vsub_u64x2,
            .vmul_u64x2,
            .vlow_u64x2,
            .vhigh_u64x2,
            .vshl_u64x2,
            .vshr_u64x2,
            .vshr_i64x2,
            => .u64x2,
            .vadd_f32x4, .vsub_f32x4, .vmul_f32x4, .vdiv_f32x4 => .f32x4,
            .vadd_f64x2, .vsub_f64x2, .vmul_f64x2, .vdiv_f64x2, .vf32_to_f64_lo, .vf32_to_f64_hi => .f64x2,
            .load,
            .splat,
            .eq,
            .and_,
            .or_,
            .xor,
            .max,
            .min,
            .shrn,
            .vshuf_u32x4,
            .tbl,
            .sum,
            .pmax,
            .rev16,
            .vload128,
            .vstore128,
            .vsplat64,
            .vsplat32,
            .vmla_u32x4,
            .vmla_f64x2,
            .vmla_f32x4,
            .vsum_u64x2,
            .vsum_f64x2,
            .viota64,
            .vpaddl_u8x16,
            .vmask_u8x16,
            .vsum_u8x16,
            .vsum_u32x4,
            .vpopcnt128,
            .vcnt128,
            .vword0,
            .vword1,
            .vwords,
            .vpick128,
            .vshli,
            .vshri,
            .vsari,
            .vroli,
            .cas128,
            .vcode1,
            .vcode2,
            .vcode3,
            .vonto1,
            .vonto2,
            .vpair256,
            .vlo128,
            .vhi128,
            .vpair512,
            .vlo256,
            .vhi256,
            => null,
        };
    }

    /// Both targets encode these as one instruction.
    pub fn lanewise(self: VectorOp) bool {
        return @backingInt(self) >= @backingInt(VectorOp.vor128) and
            @backingInt(self) <= @backingInt(VectorOp.vhigh_u64x2);
    }

    /// Exchanging the two inputs changes the result.
    pub fn ordered(self: VectorOp) bool {
        return switch (self) {
            .vcode1, .vonto1 => false,
            .vcode2, .vcode3, .vonto2 => true,
            .tbl,
            .vwindow,
            .vwords,
            .vpick128,
            .vpair256,
            .vpair512,
            .vsub_u8x16,
            .vsub_u16x8,
            .vsub_u32x4,
            .vsub_u64x2,
            .vgt_i8x16,
            .vgt_i16x8,
            .vgt_i32x4,
            .vqsub_u8x16,
            .vqsub_u16x8,
            .vqsub_i8x16,
            .vqsub_i16x8,
            => true,
            .vsub_f32x4,
            .vsub_f64x2,
            .vdiv_f32x4,
            .vdiv_f64x2,
            .vlow_u8x16,
            .vlow_u16x8,
            .vlow_u32x4,
            .vlow_u64x2,
            .vhigh_u8x16,
            .vhigh_u16x8,
            .vhigh_u32x4,
            .vhigh_u64x2,
            => true,
            .vshl_u8x16,
            .vshl_u16x8,
            .vshl_u32x4,
            .vshl_u64x2,
            .vshr_u8x16,
            .vshr_u16x8,
            .vshr_u32x4,
            .vshr_u64x2,
            .vshr_i8x16,
            .vshr_i16x8,
            .vshr_i32x4,
            .vshr_i64x2,
            .veven_u8x16,
            .veven_u16x8,
            .veven_u32x4,
            .vodd_u8x16,
            .vodd_u16x8,
            .vodd_u32x4,
            .vpairs_u8x16,
            .vpairs_u16x8,
            .vpairs_u32x4,
            => true,
            .vshli, .vshri, .vsari, .vroli => false,
            .load,
            .splat,
            .eq,
            .and_,
            .or_,
            .xor,
            .max,
            .min,
            .shrn,
            .vshuf_u32x4,
            .sum,
            .pmax,
            .rev16,
            .vload128,
            .vstore128,
            .vsplat64,
            .vsplat32,
            .vsum_u64x2,
            .vsum_f64x2,
            .viota64,
            .vpaddl_u8x16,
            .vmask_u8x16,
            .vsum_u8x16,
            .vsum_u32x4,
            .vpopcnt128,
            .vcnt128,
            .vword0,
            .vword1,
            .vlo128,
            .vhi128,
            .vlo256,
            .vhi256,
            .vf32_to_f64_lo,
            .vf32_to_f64_hi,
            => false,
            .vadd_u64x2,
            .vmul_u64x2,
            .vmul_u8x16,
            .vadd_f64x2,
            .vmla_f64x2,
            .vmla_f32x4,
            .vadd_u32x4,
            .vmla_u32x4,
            .vand128,
            .vxor128,
            .vor128,
            .vadd_u8x16,
            .vadd_u16x8,
            .vmul_u16x8,
            .vmul_u32x4,
            .veq_u8x16,
            .veq_u16x8,
            .veq_u32x4,
            => false,
            .vqadd_u8x16, .vqadd_u16x8, .vqadd_i8x16, .vqadd_i16x8, .vadd_f32x4, .vmul_f32x4, .vmul_f64x2 => false,
            // A private buffer and the shared address.
            .cas128 => true,
        };
    }

    pub fn encode(self: VectorOp) u32 {
        return base + @as(u32, @backingInt(self));
    }

    const base: u32 = 0x4e450000;

    pub fn decode(aux: u32) ?VectorOp {
        if (isWide(aux) and isWide512(aux)) return null;
        const raw = aux & ~wide512_flag;
        const at = raw & 0xff;
        if (raw & ~@as(u32, 0xffff) != base or at >= @typeInfo(VectorOp).@"enum".field_names.len) return null;
        const op: VectorOp = @fromBackingInt(@intCast(at));
        if (op.immediate()) {
            const t = turn(raw) orelse return null;
            if (op == .vwindow and t.width != 16) return null;
            return op;
        }
        return if ((raw >> 8) & 0x7f == 0) op else null;
    }

    pub fn arity(self: VectorOp) u32 {
        if (self.sources()) |n| return n + 2;
        return 1 +
            @as(u32, @intFromBool(self.binary() or self.hasConstArg())) +
            @as(u32, @intFromBool(self.vectorResult()));
    }

    pub fn resultType(self: VectorOp) IrType {
        if (self.vectorResult() or self == .vstore128 or self == .cas128) return .void;
        return if (self == .vsum_f64x2) .f64 else .u64;
    }

    pub fn binary(self: VectorOp) bool {
        if (self.sources()) |n| return n > 1;
        if (self.lanewise() or self.shifts() != null) return true;
        return switch (self) {
            .vshli, .vshri, .vsari, .vroli => false,
            .vwindow,
            .eq,
            .and_,
            .or_,
            .xor,
            .tbl,
            .pmax,
            .vwords,
            .vstore128,
            .vadd_u64x2,
            .vmul_u64x2,
            .vmul_u8x16,
            .vadd_f64x2,
            .vmla_f64x2,
            .vmla_f32x4,
            .vadd_u32x4,
            .vmla_u32x4,
            .vand128,
            .vxor128,
            .vpick128,
            .vpair256,
            .vpair512,
            .veven_u8x16,
            .veven_u16x8,
            .veven_u32x4,
            .vodd_u8x16,
            .vodd_u16x8,
            .vodd_u32x4,
            .vpairs_u8x16,
            .vpairs_u16x8,
            .vpairs_u32x4,
            .cas128,
            => true,
            .load,
            .splat,
            .max,
            .min,
            .shrn,
            .vshuf_u32x4,
            .sum,
            .rev16,
            .vload128,
            .vsplat64,
            .vsplat32,
            .vsum_u64x2,
            .vsum_f64x2,
            .viota64,
            .vpaddl_u8x16,
            .vmask_u8x16,
            .vsum_u8x16,
            .vsum_u32x4,
            .vpopcnt128,
            .vcnt128,
            .vword0,
            .vword1,
            .vlo128,
            .vhi128,
            .vlo256,
            .vhi256,
            .vf32_to_f64_lo,
            .vf32_to_f64_hi,
            => false,
            else => unreachable,
        };
    }

    pub fn vectorResult(self: VectorOp) bool {
        if (self.lanewise() or self.shifts() != null or self.immediate() or self.sources() != null) return true;
        return switch (self) {
            .max,
            .min,
            .shrn,
            .sum,
            .vstore128,
            .vsum_u64x2,
            .vsum_f64x2,
            .vmask_u8x16,
            .vsum_u8x16,
            .vsum_u32x4,
            .vpopcnt128,
            .vword0,
            .vword1,
            .cas128,
            => false,
            .load,
            .splat,
            .eq,
            .and_,
            .or_,
            .xor,
            .tbl,
            .vshuf_u32x4,
            .pmax,
            .rev16,
            .vload128,
            .vsplat64,
            .vsplat32,
            .vadd_u64x2,
            .vmul_u64x2,
            .vmul_u8x16,
            .vadd_f64x2,
            .vmla_f64x2,
            .vmla_f32x4,
            .vadd_u32x4,
            .vmla_u32x4,
            .vand128,
            .vxor128,
            .viota64,
            .vpaddl_u8x16,
            .vcnt128,
            .vwords,
            .vpick128,
            .vpair256,
            .vlo128,
            .vhi128,
            .vpair512,
            .vlo256,
            .vhi256,
            .veven_u8x16,
            .veven_u16x8,
            .veven_u32x4,
            .vodd_u8x16,
            .vodd_u16x8,
            .vodd_u32x4,
            .vpairs_u8x16,
            .vpairs_u16x8,
            .vpairs_u32x4,
            .vf32_to_f64_lo,
            .vf32_to_f64_hi,
            => true,
            else => unreachable,
        };
    }
};

pub const Op = enum(u8) {
    // Constants, parameters, and rodata pointers
    const_u64 = 0,
    param = 1,
    str_ptr = 2,

    // Arithmetic & bitwise
    add = 3,
    sub = 4,
    mul = 5,
    udiv = 6,
    sdiv = 7,
    urem = 8,
    bit_and = 9,
    bit_or = 10,
    bit_xor = 11,
    shl = 12,
    lsr = 13,
    asr = 14,

    // Comparisons & conditional select
    cmp_eq = 15,
    cmp_ne = 16,
    cmp_lt = 17,
    cmp_le = 18,
    cmp_ult = 19,
    cmp_ule = 20,
    select = 21,

    // Stack & memory
    stack_alloc = 22,
    load8 = 23,
    load32 = 24,
    load64 = 25,
    store8 = 26,
    store32 = 27,
    store64 = 28,
    gep = 29,

    // Control flow & SSA
    block = 30,
    jump = 31,
    branch = 32,
    phi = 33,
    call = 34,
    ret = 35,

    // Systems intrinsics & SFI 4 GiB uxtw memory ops
    syscall = 36,
    memchr = 37,
    sfi_load8 = 38,
    sfi_store8 = 39,
    sfi_load64 = 40,
    sfi_store64 = 41,

    // Internal forwarding / dead slot used during construction & optimization
    copy = 42,
    nop = 43,

    umulh = 44,
    adds_c = 45,
    subs_b = 46,
    fn_ptr = 47,
    call_indirect = 48,
    global_addr = 49,

    // IEEE-754 f64 scalar ops (bit patterns carried in 64-bit GPRs)
    fadd = 50,
    fsub = 51,
    fmul = 52,
    fdiv = 53,
    fcmp_eq = 54,
    fcmp_ne = 55,
    fcmp_lt = 56,
    fcmp_le = 57,
    fneg = 58,
    fsqrt = 59,
    u64_to_f64 = 60,
    i64_to_f64 = 61,
    f64_to_u64 = 62,
    f64_to_i64 = 63,
    extern_addr = 64, // lhs indexes Module.extern_syms.

    atomic_load = 65,
    atomic_store = 66,
    atomic_rmw_add = 67,
    atomic_rmw_sub = 68,
    atomic_rmw_xchg = 69,
    atomic_rmw_and = 70,
    atomic_rmw_or = 71,
    atomic_rmw_xor = 72,
    atomic_cas = 73,
    atomic_fence = 74,
    load16 = 75,
    store16 = 76,
    float_resize = 77,
    reinterpret = 78,
    argument_area = 79,
    trap = 80,
    /// lhs numbers a thread-local of the module. The address is the calling thread's copy.
    thread_addr = 81,

    /// Ends the block of the `call` or `call_indirect` right before it: `aux` runs when the call
    /// returns, `rhs` when it unwinds. The result of the call exists only on the first edge.
    unwind = 82,
    /// The exception pointer. First instruction of a landing pad, the block an `unwind` names in
    /// `rhs`. A pad has that one predecessor and no phis, so its edge never needs a move. `aux` is a
    /// `Landing`: the unwinder must know before it unwinds whether the panic stops here.
    caught = 83,
    smulh = 84,
    /// Effectful memory operation. Legacy slot operations include the output address.
    vector = 85,
    /// A vector operation on values. The encoded VectorOp in aux says which, and whether the result is a
    /// vector or a word. An operation with one operand names it twice.
    v128 = 86,
    /// Sixteen bytes at any address. The value is a vector.
    load128 = 87,
    store128 = 88,
    /// Rotates a word right by `rhs` modulo 64. Only code generation makes it: to every rule before, a rotation is two
    /// shifts.
    ror = 89,
    /// Rotates the low half of `lhs` right by `rhs` modulo 32. The high half does not matter and is zero in the result.
    ror32 = 90,
    /// The 16 bytes at `lhs + rhs`, which may reach out of what the program may read. All of them must lie in the
    /// smallest page that holds the one at `lhs`, and so must some byte that it may read, so the hardware has them too.
    /// A byte that the program may not read, or that nothing wrote, has no value that anything may depend on, and it
    /// may differ each time: what makes this must mask such bytes before it looks. It tells nothing of what memory
    /// holds or of what may be read, so no pass takes it for a load. Only for plain memory that the loop reads anyway.
    /// Only `opt/loop_search.zig` and `opt/short_copies.zig` make these.
    peek128 = 91,
    /// An instruction of the processor on its registers. `aux` is the `Encoded`. The operands and the result are all
    /// vectors or all words. It depends on them alone, but a processor may lack it. So nothing may run it where the
    /// program did not.
    encoded = 92,
    /// Fused multiply-add on 128-bit float vectors (`lhs * rhs + aux`, single rounding, `.f32x4` or `.f64x2`).
    /// Requires hardware FMA on x86-64, so like `encoded` it must not be speculated past feature guards.
    vfma = 93,

    pub const Landing = enum(u32) { cleanup, catch_all };
    pub const Terminator = enum { jump, branch, unwind, ret, trap };

    /// Null for an instruction that does not end a block.
    pub fn terminator(self: Op) ?Terminator {
        return switch (self) {
            .jump => .jump,
            .branch => .branch,
            .unwind => .unwind,
            .ret => .ret,
            .trap => .trap,
            else => {
                assert(!self.isTerminator());
                return null;
            },
        };
    }

    // Only these positions carry ValueIds. All other fields are immediates
    // or indices into separate tables (phi inputs are visited by block).
    pub const Operands = enum { none, lhs, pair, triple, arguments, indirect };

    const Kind = enum {
        terminator,
        statement,
        effectful,
        value,
        pure,
        binary,
        commutative,
        comparison,
        equality,
        dead,
    };
    const Info = struct { operands: Operands, kind: Kind };

    fn info(self: Op) Info {
        return switch (self) {
            .jump, .trap, .unwind => .{ .operands = .none, .kind = .terminator },
            .branch, .ret => .{ .operands = .lhs, .kind = .terminator },
            .block, .atomic_fence => .{ .operands = .none, .kind = .statement },
            .store8, .store16, .store32, .store64, .store128, .sfi_store8, .sfi_store64, .atomic_store => .{
                .operands = .pair,
                .kind = .statement,
            },
            .atomic_load => .{ .operands = .lhs, .kind = .effectful },
            .caught => .{ .operands = .none, .kind = .effectful },
            .atomic_rmw_add, .atomic_rmw_sub, .atomic_rmw_xchg, .atomic_rmw_and, .atomic_rmw_or, .atomic_rmw_xor => .{
                .operands = .pair,
                .kind = .effectful,
            },
            .atomic_cas => .{ .operands = .triple, .kind = .effectful },
            .call, .syscall, .vector => .{ .operands = .arguments, .kind = .effectful },
            .call_indirect => .{ .operands = .indirect, .kind = .effectful },
            .const_u64, .str_ptr, .fn_ptr, .global_addr, .extern_addr, .thread_addr => .{
                .operands = .none,
                .kind = .pure,
            },
            .reinterpret, .float_resize, .fneg, .fsqrt, .u64_to_f64, .i64_to_f64, .f64_to_u64, .f64_to_i64 => .{
                .operands = .lhs,
                .kind = .pure,
            },
            .sub, .subs_b, .udiv, .sdiv, .urem, .shl, .lsr, .asr, .ror, .ror32, .fadd, .fsub, .fmul, .fdiv => .{
                .operands = .pair,
                .kind = .binary,
            },
            .add, .mul, .umulh, .smulh, .adds_c, .bit_and, .bit_or, .bit_xor => .{
                .operands = .pair,
                .kind = .commutative,
            },
            .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule, .fcmp_eq, .fcmp_ne, .fcmp_lt, .fcmp_le => .{
                .operands = .pair,
                .kind = .comparison,
            },
            .cmp_eq, .cmp_ne => .{ .operands = .pair, .kind = .equality },
            .gep, .v128 => .{ .operands = .pair, .kind = .pure },
            .select => .{ .operands = .triple, .kind = .pure },
            .param, .phi, .argument_area, .stack_alloc => .{ .operands = .none, .kind = .value },
            .load8, .load16, .load32, .load64, .load128, .peek128, .sfi_load8, .sfi_load64, .copy => .{
                .operands = .lhs,
                .kind = .value,
            },
            .memchr, .vfma => .{ .operands = .triple, .kind = .value },
            .encoded => .{ .operands = .arguments, .kind = .value },
            .nop => .{ .operands = .none, .kind = .dead },
        };
    }

    /// Byte width of a plain scalar access. Atomics take their width from ty.
    pub fn accessWidth(self: Op) u8 {
        return switch (self) {
            .store8, .load8 => 1,
            .store16, .load16 => 2,
            .store32, .load32 => 4,
            .store64, .load64 => 8,
            .store128, .load128 => 16,
            else => 0,
        };
    }

    /// A plain one. Reading twice is no more than reading once.
    pub fn isLoad(self: Op) bool {
        return self.accessWidth() != 0 and !self.isStore();
    }

    /// True for any instruction that reads memory (plain loads, SFI loads, `peek128`, `memchr`).
    pub fn readsMemory(self: Op) bool {
        return self.isLoad() or switch (self) {
            .peek128, .memchr, .sfi_load8, .sfi_load64 => true,
            else => false,
        };
    }

    pub fn isStore(self: Op) bool {
        return self == .store8 or self == .store16 or self == .store32 or self == .store64 or self == .store128;
    }

    pub fn operands(self: Op) Operands {
        return self.info().operands;
    }

    pub fn isTerminator(self: Op) bool {
        return self.info().kind == .terminator;
    }

    pub fn isSideEffecting(self: Op) bool {
        const k = self.info().kind;
        return k == .terminator or k == .statement or k == .effectful;
    }

    pub fn isPureValue(self: Op) bool {
        return self.info().kind == .pure or self.isBinary();
    }

    pub fn isCommutative(self: Op) bool {
        const k = self.info().kind;
        return k == .commutative or k == .equality;
    }

    pub fn isBinary(self: Op) bool {
        const k = self.info().kind;
        return k == .binary or k == .commutative or k == .comparison or k == .equality;
    }

    pub fn isCompare(self: Op) bool {
        const k = self.info().kind;
        return k == .comparison or k == .equality;
    }

    pub fn producesValue(self: Op) bool {
        const k = self.info().kind;
        return k != .terminator and k != .statement and k != .dead;
    }
};
