#!/usr/bin/env python3
"""Writes compiler/src/codegen/{aarch64,x86_64}/asm_cases.txt and x86_64/att_cases.txt: what LLVM (through rustc) makes of each text below.
usage: tools/asm-cases.py        A text that LLVM refuses is an error here."""
import os, re, struct, subprocess, sys, tempfile
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "compiler", "src", "codegen")
MARK = bytes.fromhex("0102fefdaabbccdd")
CONDS = "eq ne hs lo mi pl vs vc hi ls ge lt gt le al".split()

def arm():
    out = """nop; yield; wfe; wfi; sev; sevl; xpaclri; esb; csdb; paciasp; autiasp; pacibsp; autibsp; paciaz; autiaz; pacibz; autibz; pacia1716; autia1716; pacib1716; autib1716; eret; drps
ret; ret x3; sb; ssbb; pssbb; isb; isb sy; clrex; bti; bti c; bti j; bti jc; retaa; retab; br x9; blr x30; blr lr
svc #0; svc 0x80; hvc #3; smc #0; brk #0xf000; brk 1; hlt #0xf000; udf #0; hint #34
dsb sy; dsb ish; dsb ishst; dsb ishld; dsb nsh; dsb nshst; dsb nshld; dsb osh; dsb oshst; dsb oshld; dsb ld; dsb st; dmb sy; dmb ish; dmb ishst; dmb ishld; dmb #5
mrs x0, nzcv; mrs x1, daif; msr nzcv, x2; msr daifset, #2; msr daifclr, #0xf; msr spsel, #1; msr dit, #1; msr pan, #0; mrs x0, s3_3_c13_c0_2; msr s3_0_c15_c1_7, x9; mrs x3, S2_0_C0_C4_0
dc zva, x0; dc civac, x1; dc cvac, x2; dc cvau, x3; dc ivac, x4; dc isw, x5; dc csw, x6; dc cisw, x7; dc cvap, x8; ic ivau, x9; ic iallu; ic ialluis; at s1e1r, x1; at s1e1w, x2; at s1e0r, x3; at s1e0w, x4
tlbi vmalle1is; tlbi vmalle1; tlbi vae1is, x0; tlbi vae1, x1; tlbi aside1is, x2; tlbi aside1, x3; tlbi vaae1is, x4; tlbi vaae1, x5
prfm pldl1keep, [x0]; prfm pldl2strm, [x1, #64]; prfm pstl3keep, [x2, x3]; prfm pldl1strm, [x0, x1, lsl #3]; prfm #5, [x0]
and x0, x1, x2; and w0, w1, w2, lsl #3; bic x3, x4, x5, ror #7; orr x0, x1, #0xff; orr sp, x1, #1; orn x1, x2, x3; eor w9, w10, #0x80000000; eon x1, x2, x3; ands x0, x1, #1; ands wzr, w1, #7; bics x1, x2, x3; and x0, x0, #~0xf; and x0, x1, #-8; bic x0, x1, #1; tst x0, #1; tst w3, w4; tst x1, x2, lsr #4; mvn x0, x1; mvn w0, w1, asr #3; and w0, w1, #0xfffffffe
add x0, x1, x2; add w0, w1, w2; add x0, x1, #42; add x0, sp, #16; add sp, sp, #0x1000; add x0, x1, #1, lsl #12; add x0, x1, x2, lsl #4; add x0, x1, w2, uxtw; add x0, x1, w2, sxtw #2; add sp, sp, x3; add x0, sp, x1, lsl #3; add w0, w1, w2, uxtb; add x1, x2, x3, uxtx #1; adds x0, x1, x2; adds x0, x1, #7; sub x0, x1, #4095; sub x0, x1, #-5; sub sp, sp, #32; subs x3, x4, x5; subs w0, w1, #1; cmp x0, x1; cmp x0, #0; cmp sp, #16; cmp w0, w1, lsl #2; cmp x0, w1, uxtb; cmn x0, #1; cmn w1, w2; cmp x0, #-1; neg x0, x1; neg w0, w1, lsl #2; negs x0, x1; ngc x0, x1; ngcs w0, w1; adc x0, x1, x2; adcs x3, x4, x5; sbc w0, w1, w2; sbcs x0, x1, xzr
mov x0, x1; mov w0, w1; mov x0, sp; mov sp, x0; mov x0, #0; mov x0, #0x1234; mov x0, #0x12340000; mov x0, #-1; mov x0, #-2; mov w0, #-2; mov w0, #0xffffffff; mov x0, #0xff00ff00ff00ff00; mov w3, #0x10001; mov x8, 93; mov x29, xzr; mov fp, sp; movz x0, #1, lsl #48; movk x0, #0xffff, lsl #16; movn x0, #5; movk w1, #3
lsl x0, x1, x2; lsl x0, x1, #3; lsr w0, w1, #5; asr x0, x1, #63; ror x0, x1, #7; ror w0, w1, w2; lslv x0, x1, x2; sxtb x0, w1; sxth w0, w1; sxtw x0, w1; uxtb w0, w1; uxth w0, w1; ubfx x0, x1, #4, #8; sbfx w0, w1, #1, #3; ubfiz x0, x1, #4, #8; bfi x0, x1, #8, #8; bfxil w0, w1, #2, #6; sbfiz x3, x4, #1, #2; bfc x0, #3, #4; ubfm x0, x1, #2, #1; extr x0, x1, x2, #9; extr w0, w1, w2, #9; rbit x0, x1; rbit w0, w1; rev x0, x1; rev w0, w1; rev16 w0, w1; rev32 x0, x1; clz x0, x1; cls w0, w1
mul x0, x1, x2; mul w0, w1, w2; madd x0, x1, x2, x3; msub w0, w1, w2, w3; mneg x0, x1, x2; umulh x0, x1, x2; smulh x0, x1, x2; umull x0, w1, w2; smull x0, w1, w2; umaddl x0, w1, w2, x3; smsubl x0, w1, w2, x3; udiv x0, x1, x2; sdiv w0, w1, w2; crc32b w0, w1, w2; crc32h w0, w1, w2; crc32w w0, w1, w2; crc32x w0, w1, x2; crc32cb w0, w1, w2; crc32cx w0, w1, x2
csinc x0, x1, x2, lo; csinv w0, w1, w2, ge; csneg x0, x1, x2, lt; cset x0, eq; cset w0, cs; csetm x0, ne; cinc x0, x1, hi; cinv w0, w1, eq; cneg x0, x1, mi; ccmp x0, x1, #0, ne; ccmp w0, #3, #4, eq; ccmn x0, x1, #15, cc
ldxr x0, [x1]; ldxr w0, [x1]; ldxrb w0, [x1]; ldxrh w0, [x1]; ldaxr x0, [sp]; ldaxrb w0, [x1]; ldar x0, [x1]; ldar w0, [x1]; ldarb w0, [x1]; ldarh w0, [x1]; stlr x0, [x1]; stlr w0, [x1]; stlrb w0, [x1]; stlrh w0, [x1]; ldapr x0, [x1]; ldapr w0, [x1]; ldaprb w0, [x1]; stxr w0, x1, [x2]; stxrb w0, w1, [x2]; stlxr w0, w1, [x2]; stlxrh w0, w1, [x2]; ldxp x0, x1, [x2]; ldaxp w0, w1, [x2]; stxp w0, x1, x2, [x3]; stlxp w0, x1, x2, [x3]
cas x0, x1, [x2]; casa w0, w1, [x2]; casl x0, x1, [x2]; casal x0, x1, [x2]; casalb w0, w1, [x2]; casah w0, w1, [x2]; casp x0, x1, x2, x3, [x4]; caspal x0, x1, x2, x3, [x4]; caspa w4, w5, w6, w7, [x8]; caspl x0, x1, x2, x3, [sp]
ldiapp x0, x1, [x2]; ldiapp w3, w4, [sp]; ldiapp x0, x1, [x2], #16; ldiapp w0, w1, [x2], #8; stilp x0, x1, [x2]; stilp w3, w4, [sp]; stilp x0, x1, [x2, #-16]!; stilp w0, w1, [x2, #-8]!
ldadd x0, x1, [x2]; ldaddal w0, w1, [x2]; ldaddab w0, w1, [x2]; ldclr x0, x1, [x2]; ldeor x0, x1, [x2]; ldsetl x0, x1, [x2]; ldsmax x0, x1, [x2]; ldsmin w0, w1, [x2]; ldumax x0, x1, [x2]; lduminh w0, w1, [x2]; swp x0, x1, [x2]; swpal w0, w1, [x2]; swpab w0, w1, [x2]; stadd x0, [x1]; stsetl w0, [x1]; ldclrp x0, x1, [x2]; ldsetpal x0, x1, [x2]; swppa x0, x1, [x2]; swpp x0, x1, [x2]
ldr x0, [x1]; ldr w0, [x1, #4]; ldr x0, [x1, #8]!; ldr x0, [x1], #-8; ldr x0, [x1, #-8]; ldr x0, [x1, #3]; ldr x0, [x1, x2]; ldr x0, [x1, x2, lsl #3]; ldr w0, [x1, w2, uxtw #2]; ldr x0, [x1, w2, sxtw]; ldr q0, [x1, #16]; ldr d0, [x1]; ldr s0, [x1], #4; ldr h0, [x1]; ldr b0, [x1]; str q31, [sp, #-16]!; str x30, [sp, #-16]!; str w0, [x1, #16380]; str xzr, [x0]; str d3, [x1, x2, lsl #3]
ldrb w0, [x1]; ldrb w0, [x1, x2]; ldrb w0, [x1], #1; ldrh w0, [x1, #2]; ldrsb x0, [x1]; ldrsb w0, [x1]; ldrsh x0, [x1, #2]; ldrsw x0, [x1]; strb w0, [x1, #-1]; strh w0, [x1, x2, lsl #1]; ldur x0, [x1, #-3]; stur w0, [x1, #255]; ldurb w0, [x1, #1]; sturh w0, [x1, #1]; ldursw x0, [x1, #4]; ldur q0, [x1, #1]
ldp x0, x1, [x2]; ldp x29, x30, [sp], #16; stp x29, x30, [sp, #-16]!; stp w0, w1, [x2, #8]; ldp d8, d9, [sp, #16]; stp q0, q1, [x0, #32]; stp s0, s1, [x0]; ldnp x0, x1, [x2, #16]; stnp q0, q1, [x0]; ldpsw x0, x1, [x2, #4]; stp xzr, xzr, [x0]
fadd s0, s1, s2; fadd d0, d1, d2; fadd h0, h1, h2; fsub d0, d1, d2; fmul s0, s1, s2; fdiv d0, d1, d2; fmax s0, s1, s2; fmin d0, d1, d2; fmaxnm s0, s1, s2; fminnm d0, d1, d2; fnmul s0, s1, s2; fmadd d0, d1, d2, d3; fmsub s0, s1, s2, s3; fnmadd h0, h1, h2, h3; fnmsub d0, d1, d2, d3
fabs s0, s1; fneg d0, d1; fsqrt h0, h1; frintn s0, s1; frintp d0, d1; frintm s0, s1; frintz d0, d1; frinta s0, s1; frintx d0, d1; frinti s0, s1; fcvt s0, h1; fcvt h0, s1; fcvt d0, s1; fcvt s0, d1; fcvt d0, h1; fcmp s0, s1; fcmp d0, #0.0; fcmpe d0, d1; fcsel s0, s1, s2, gt; fmov s0, s1; fmov s0, w1; fmov w0, s1; fmov d0, x1; fmov x0, d1; fmov h0, w1; fmov d0, #1.0; fmov s0, #-0.5; fmov s1, #31.0
scvtf s0, w1; scvtf d0, x1; ucvtf d0, w1; ucvtf s0, x1; fcvtzs w0, s1; fcvtzs x0, d1; fcvtzu x0, s1; fcvtns w0, d1; fcvtas x0, d1; fcvtps w0, s1; fcvtms x0, d1; fcvtnu w0, s1
umov w0, v1.b[3]; mov b3, v20.b[15]; mov h3, v4.h[7]; mov s17, v16.s[0]; mov d9, v30.d[1]; dup b1, v2.b[0]; dup s1, v2.s[3]; umov w0, v1.h[7]; umov x0, v1.d[1]; mov w0, v1.s[2]; mov x0, v1.d[0]; smov x0, v1.b[1]; smov w0, v1.h[1]; mov v0.b[2], w1; mov v0.d[1], x1; mov v0.s[1], v2.s[3]; mov v0.d[0], v1.d[1]; dup v0.16b, w1; dup v0.2d, x1; dup v0.4s, v1.s[2]; movi v0.16b, #7; movi v0.8b, #255; movi v0.2d, #0; movi v3.2d, #0xffffffffffffffff; movi v1.4s, 0; movi v0.4h, #7; movi v9.8h, #0xff, lsl #8; movi v31.2s, #129, lsl #24; movi v3.4s, #5, msl #8; mvni v3.2s, #5, msl #16; mvni v4.8h, #200; mvni v5.4s, #1, lsl #16; fmla v16.8h, v17.8h, v7.h[0]; fmla v1.4h, v2.4h, v15.h[7]; fmls v1.4s, v2.4s, v31.s[3]; fmul v1.2s, v2.2s, v3.s[1]; fmulx v1.2d, v2.2d, v30.d[1]; mul v1.8h, v2.8h, v3.h[5]; mla v1.4s, v2.4s, v20.s[2]; mls v1.2s, v2.2s, v3.s[0]
and v0.16b, v1.16b, v2.16b; bic v0.8b, v1.8b, v2.8b; orr v0.16b, v1.16b, v2.16b; orn v0.16b, v1.16b, v2.16b; eor v0.16b, v1.16b, v2.16b; bsl v0.16b, v1.16b, v2.16b; bit v0.16b, v1.16b, v2.16b; bif v0.8b, v1.8b, v2.8b; mov v0.16b, v1.16b; mov v0.8b, v3.8b
add v0.4s, v1.4s, v2.4s; add v0.2d, v1.2d, v2.2d; sub v0.8h, v1.8h, v2.8h; mul v0.4h, v1.4h, v2.4h; mla v0.4s, v1.4s, v2.4s; mls v0.8b, v1.8b, v2.8b; cmeq v0.16b, v1.16b, v2.16b; cmtst v0.16b, v1.16b, v2.16b; cmhi v0.16b, v1.16b, v2.16b; cmhs v0.4s, v1.4s, v2.4s; cmgt v0.2d, v1.2d, v2.2d; cmge v0.4s, v1.4s, v2.4s; umax v0.16b, v1.16b, v2.16b; umin v0.4s, v1.4s, v2.4s; smax v0.4s, v1.4s, v2.4s; smin v0.4s, v1.4s, v2.4s; addp v0.16b, v1.16b, v2.16b; umaxp v0.4s, v1.4s, v2.4s; zip1 v0.2d, v1.2d, v2.2d; zip2 v0.4s, v1.4s, v2.4s; uzp1 v0.8h, v1.8h, v2.8h; uzp2 v0.16b, v1.16b, v2.16b; trn1 v0.4s, v1.4s, v2.4s; trn2 v0.2d, v1.2d, v2.2d
fadd v0.4s, v1.4s, v2.4s; fadd v0.2d, v1.2d, v2.2d; fadd v0.8h, v1.8h, v2.8h; fsub v0.2s, v1.2s, v2.2s; fsub v0.4h, v1.4h, v2.4h; fmul v0.8h, v1.8h, v2.8h; fmul v0.2d, v1.2d, v2.2d; fdiv v0.4s, v1.4s, v2.4s; fdiv v0.8h, v1.8h, v2.8h; fmla v0.4s, v1.4s, v2.4s; fmla v0.8h, v1.8h, v2.8h; fmls v0.4h, v1.4h, v2.4h; fmls v0.2d, v1.2d, v2.2d; fmax v0.8h, v1.8h, v2.8h; fmin v0.4s, v1.4s, v2.4s; fmaxnm v0.8h, v1.8h, v2.8h; fminnm v0.2d, v1.2d, v2.2d; fabd v0.4h, v1.4h, v2.4h; faddp v0.4s, v1.4s, v2.4s; fcmeq v0.8h, v1.8h, v2.8h; fcmge v0.4s, v1.4s, v2.4s; fcmgt v0.8h, v1.8h, v2.8h
fabs v0.4s, v1.4s; fabs v0.8h, v1.8h; fneg v0.2d, v1.2d; fneg v0.4h, v1.4h; fsqrt v0.8h, v1.8h; fsqrt v0.4s, v1.4s; frintn v0.8h, v1.8h; frintm v0.4s, v1.4s; frintp v0.2d, v1.2d; frintz v0.4h, v1.4h; frinta v0.4s, v1.4s; frintx v0.4s, v1.4s; frinti v0.8h, v1.8h
rev64 v0.16b, v1.16b; rev64 v0.4s, v1.4s; rev32 v0.16b, v1.16b; rev32 v0.8h, v1.8h; rev16 v0.16b, v1.16b; cnt v0.8b, v1.8b; not v0.16b, v1.16b; mvn v0.8b, v1.8b; neg v0.2d, v1.2d; abs v0.4s, v1.4s; fcvtl v0.4s, v1.4h; fcvtl2 v0.4s, v1.8h; fcvtl v0.2d, v1.2s; fcvtn v0.4h, v1.4s; fcvtn2 v0.8h, v1.4s; fcvtn2 v0.4s, v1.2d; ext v0.16b, v1.16b, v2.16b, #8; ext v0.8b, v1.8b, v2.8b, #3
shl v0.4s, v1.4s, #3; shl v0.2d, v1.2d, #63; ushr v0.16b, v1.16b, #4; ushr v0.2d, v1.2d, #64; sshr v0.8h, v1.8h, #15; usra v0.4s, v1.4s, #1; sri v0.4s, v1.4s, #25; sli v0.2d, v1.2d, #1
ld1 {v0.16b}, [x0]; ld1 {v0.16b, v1.16b}, [x0], #32; ld1 {v0.4s-v3.4s}, [x1]; ld1 {v0.2d}, [x0], x3; st1 {v0.8b}, [x0]; st1 {v1.2d, v2.2d, v3.2d}, [x0]; st1 {v31.16b, v0.16b}, [sp]; ld1 {v5.1d}, [x0], #8; ld2 {v0.4s, v1.4s}, [x0]; ld3 {v0.8b, v1.8b, v2.8b}, [x0]; ld4 {v0.16b-v3.16b}, [x0], #64; st4 {v0.4h, v1.4h, v2.4h, v3.4h}, [x0]; st2 {v0.8h, v1.8h}, [x0]
aese v0.16b, v1.16b; aesd v0.16b, v1.16b; aesmc v0.16b, v1.16b; aesimc v0.16b, v1.16b; sha1c q0, s1, v2.4s; sha1p q0, s1, v2.4s; sha1m q0, s1, v2.4s; sha1su0 v0.4s, v1.4s, v2.4s; sha256h q0, q1, v2.4s; sha256h2 q0, q1, v2.4s; sha256su1 v0.4s, v1.4s, v2.4s; sha1h s0, s1; sha1su1 v0.4s, v1.4s; sha256su0 v0.4s, v1.4s
sha512h q0, q1, v2.2d; sha512h2 q0, q1, v2.2d; sha512su0 v0.2d, v1.2d; sha512su1 v0.2d, v1.2d, v2.2d; rax1 v0.2d, v1.2d, v2.2d; eor3 v0.16b, v1.16b, v2.16b, v3.16b; bcax v0.16b, v1.16b, v2.16b, v3.16b; sm3partw1 v0.4s, v1.4s, v2.4s; sm3partw2 v0.4s, v1.4s, v2.4s; sm4e v0.4s, v1.4s; sm4ekey v0.4s, v1.4s, v2.4s; pmull v0.1q, v1.1d, v2.1d; pmull2 v0.1q, v1.2d, v2.2d; pmull v0.8h, v1.8b, v2.8b; pmull2 v0.8h, v1.16b, v2.16b
adr x0, #4; adr x1, #-3; .inst 0xd503201f; .word 0x12345678; .short 1, 2; .quad -1; .asciz "abc"; .ascii "abcd"; .string "xyz"; .long 1 << 4 | 1"""
    out = [x for l in out.split("\n") for x in l.split("; ")]
    for c in CONDS: out.append(f"csel x0, x1, x2, {c}")
    for r in "fpcr fpsr tpidr_el0 tpidrro_el0 tpidr_el1 tpidr_el2 cntvct_el0 cntpct_el0 cntfrq_el0 cntvctss_el0 cntp_tval_el0 cntp_ctl_el0 cntp_cval_el0 cntv_tval_el0 cntv_ctl_el0 cntv_cval_el0 ctr_el0 dczid_el0 CurrentEL spsel sp_el0 midr_el1 mpidr_el1 id_aa64pfr0_el1 id_aa64pfr1_el1 id_aa64zfr0_el1 id_aa64isar0_el1 id_aa64isar1_el1 id_aa64isar2_el1 id_aa64mmfr0_el1 id_aa64mmfr1_el1 id_aa64mmfr2_el1 id_aa64dfr0_el1 sctlr_el1 cpacr_el1 ttbr0_el1 ttbr1_el1 tcr_el1 spsr_el1 elr_el1 esr_el1 far_el1 par_el1 mair_el1 vbar_el1 contextidr_el1 pmccntr_el0 pmcr_el0 pmcntenset_el0 pmuserenr_el0 rndr rndrrs dit ssbs tco pan uao".split(): out.append(f"mrs x5, {r}")
    return out

def simd():
    """Every form of `codegen/aarch64/simd_asm.zig`'s families."""
    V = [["8b", "16b"], ["4h", "8h"], ["2s", "4s"], ["2d"]]
    F = "bhsd"
    out = []
    def alike(names, n, sizes, scalars="", tail=""):
        for i in names.split():
            for z in sizes: out.extend(f"{i} " + ", ".join(f"v{r}.{x}" for r in range(n)) + tail for x in V[F.index(z)])
            out.extend(f"{i} " + ", ".join(f"{z}{r}" for r in range(n)) + tail for z in scalars)
    alike("shadd uhadd srhadd urhadd shsub uhsub sabd uabd saba uaba smaxp sminp umaxp uminp", 3, "bhs")
    alike("sqadd uqadd sqsub uqsub sqshl uqshl sqrshl uqrshl", 3, "bhsd", "bhsd")
    alike("sshl ushl srshl urshl add sub", 3, "bhsd", "d")
    alike("cmeq cmtst cmgt cmge cmhi cmhs cmle cmlt cmls cmlo", 3, "bhsd", "d")
    alike("cmgt cmeq cmlt cmge cmle", 2, "bhsd", "d", ", #0")
    alike("fcmeq fcmge fcmgt", 3, "hsd", "hsd"); alike("fcmle fcmlt facle faclt", 3, "hsd", "sd")
    alike("fcmgt fcmeq fcmlt fcmge fcmle", 2, "hsd", "hsd", ", #0.0")
    for z, g, last in zip(F, "wwwx", (15, 7, 3, 1)):
        for i in ("ins", "mov"): out += [f"{i} v{r}.{z}[{k}], {s}" for r, k in ((0, 0), (31, last)) for s in (f"{g}11", f"{g}zr", f"v7.{z}[{last - k}]", f"v7.{z}[{k}]")]
    alike("sqdmulh sqrdmulh sqrdmlah sqrdmlsh", 3, "hs", "hs")
    alike("pmul", 3, "b")
    alike("fmulx frecps frsqrts facge facgt fabd", 3, "hsd", "hsd")
    alike("fmaxnmp fminnmp fmaxp fminp famax famin fscale", 3, "hsd")
    alike("cls clz", 2, "bhs")
    alike("suqadd usqadd sqabs sqneg", 2, "bhsd", "bhsd")
    alike("abs neg", 2, "bhsd", "d")
    alike("urecpe ursqrte", 2, "s")
    alike("frecpe frsqrte fcvtns fcvtnu fcvtps fcvtpu fcvtms fcvtmu fcvtzs fcvtzu fcvtas fcvtau scvtf ucvtf", 2, "hsd", "hsd")
    alike("frecpx", 2, "", "hsd")
    alike("frint32z frint32x frint64z frint64x", 2, "sd", "sd")
    for n in (1, 7):
        alike("shl sli", 2, "bhsd", "d", f", #{n}")
        alike("sqshl uqshl sqshlu", 2, "bhsd", "bhsd", f", #{n}")
        alike("sri sshr ushr srshr urshr ssra usra srsra ursra", 2, "bhsd", "d", f", #{n + 1}")
        alike("fcvtzs fcvtzu scvtf ucvtf", 2, "hsd", "hsd", f", #{n + 1}")
    alike("fcadd", 3, "hsd", "", ", #90"); alike("fcadd", 3, "h", "", ", #270")
    for n in (0, 90, 180, 270): alike("fcmla", 3, "hsd", "", f", #{n}")
    long = [("4h", "8b", "8h", "16b"), ("2s", "4h", "4s", "8h"), ("1d", "2s", "2d", "4s")]
    for i in "saddlp uaddlp sadalp uadalp".split(): out += [f"{i} v0.{r[k]}, v1.{r[k + 1]}" for r in long for k in (0, 2)]
    wide = [("8h", "8b", "16b", "hb"), ("4s", "4h", "8h", "sh"), ("2d", "2s", "4s", "ds")]
    for w, n, m, z in wide:
        for i in "sqxtn uqxtn sqxtun xtn".split():
            out += [f"{i} v0.{n}, v1.{w}", f"{i}2 v0.{m}, v1.{w}"]
            if i != "xtn": out.append(f"{i} {z[1]}0, {z[0]}1")
        for i in "addhn raddhn subhn rsubhn".split(): out += [f"{i} v0.{n}, v1.{w}, v2.{w}", f"{i}2 v0.{m}, v1.{w}, v2.{w}"]
        for i in "shrn rshrn sqshrn uqshrn sqrshrn uqrshrn sqshrun sqrshrun".split():
            out += [f"{i} v0.{n}, v1.{w}, #8", f"{i}2 v0.{m}, v1.{w}, #1"]
            if i not in ("shrn", "rshrn"): out.append(f"{i} {z[1]}0, {z[0]}1, #3")
        if n != "8b":
            for i in "sqdmull sqdmlal sqdmlsl".split(): out += [f"{i} v0.{w}, v1.{n}, v2.{n}", f"{i}2 v0.{w}, v1.{m}, v2.{m}", f"{i} {z[0]}0, {z[1]}1, {z[1]}2"]
    out += ["fcvtxn v0.2s, v1.2d", "fcvtxn2 v0.4s, v1.2d", "fcvtxn s0, d1", "pmull v0.8h, v1.8b, v2.8b", "pmull2 v0.8h, v1.16b, v2.16b", "pmull v0.1q, v1.1d, v2.1d"]
    for z, vs in (("b", V[0]), ("h", V[1]), ("s", ["4s"])):
        for x in vs:
            out += [f"{i} {F[F.index(z) + 1]}0, v1.{x}" for i in ("saddlv", "uaddlv")] + [f"{i} {z}0, v1.{x}" for i in "smaxv umaxv sminv uminv addv".split()]
            if z != "b": out += [f"{i} {z}0, v1.{x}" for i in "fmaxnmv fminnmv fmaxv fminv".split()]
    for i in "faddp fmaxp fmaxnmp fminp fminnmp".split(): out += [f"{i} s0, v1.2s", f"{i} d0, v1.2d"]
    out.append("addp d0, v1.2d")
    for q, b in ((8, "8b"), (16, "16b")):
        out += [f"{i} v0.{q // 4}s, v1.{b}, v2.{b}" for i in ("sdot", "udot", "usdot")]
        out += [f"{i} v0.{b}, {{" + ", ".join(f"v{(31 + k) % 32}.16b" for k in range(n)) + f"}}, v9.{b}" for i in ("tbl", "tbx") for n in range(1, 5)]
    out += ["smmla v0.4s, v1.16b, v2.16b", "ummla v0.4s, v1.16b, v2.16b", "usmmla v0.4s, v1.16b, v2.16b", "xar v0.2d, v1.2d, v2.2d, #63", "sm3ss1 v0.4s, v1.4s, v2.4s, v3.4s", "fjcvtzs w0, d1"]
    out += [f"sm3tt{i} v0.4s, v1.4s, v2.s[{n}]" for n, i in enumerate(("1a", "1b", "2a", "2b"))]
    for i in ("fcvtzs", "fcvtzu"): out += [f"{i} {g}0, {f}1, #{n}" for g, n in (("w", 32), ("x", 64), ("w", 1)) for f in "hsd"]
    for i in ("scvtf", "ucvtf"): out += [f"{i} {f}0, {g}1, #{n}" for g, n in (("w", 32), ("x", 64), ("x", 1)) for f in "hsd"]
    for n in range(1, 5):
        regs = lambda x: ", ".join(f"v{k}.{x}" for k in range(n))
        out += [f"ld{n}r {{{regs(x)}}}, [x3]" for v in V + [["1d"]] for x in v]
        out += [f"{i}{n} {{{regs(z)}}}[{k}], [x3]" for i in ("ld", "st") for z, last in zip(F, (15, 7, 3, 1)) for k in (0, last // 2 + 1, last)]
    return out

def x86():
    out = """nop; pause; ret; int3; ud2; hlt; syscall; sysenter; cpuid; rdtsc; rdtscp; rdpmc; xgetbv; xsetbv; rdmsr; wrmsr; cli; sti; cld; std; clc; stc; cmc; mfence; lfence; sfence; pushfq; popfq; cdq; cqo; cdqe; cwde; cwd; cbw; swapgs; iretq; iretd; wbinvd; invd; leave; fninit; fnclex; emms; endbr64; sahf; lahf; vzeroupper; vzeroall; monitor; mwait; stac; clac; clts; vmcall; xend; xtest; serialize
movsb; movsw; movsd; movsq; stosb; stosw; stosd; stosq; lodsb; lodsq; scasb; cmpsb; insb; outsb; insd; outsd; rep movsb; rep stosq; repe cmpsb; repne scasb; rep insd
ret 8; int 0x80; int 3; int 41; call rax; call r11; call qword ptr [rax]; jmp r9; jmp [rip + 8]
mov rax, rbx; mov eax, r8d; mov r9, rax; mov ax, bx; mov al, bl; mov sil, dl; mov r10b, al; mov ah, bl; mov rax, 5; mov eax, 5; mov eax, -1; mov r8d, 0xffffffff; mov ax, 7; mov al, 255; mov rax, -1; mov rax, 0x123456789abcdef; mov rax, 0xffffffffffffffff; movabs rax, 5; mov r12, 0x80000000
mov rax, [rbx]; mov rax, qword ptr [rbx + 8]; mov [rsp], rax; mov [rsp + 8], eax; mov dword ptr [rbp], 1; mov byte ptr [r13], 1; mov qword ptr [rax + rcx*8 - 0x80], -5; mov word ptr [r12 + 4], 300; mov eax, [rax + 4*rcx + 1000]; mov rax, fs:[0x28]; mov rax, qword ptr fs:[0]; mov gs:[8], rcx; mov rax, fs:0; mov rcx, [r8*4 + 16]; mov rcx, [rax + rbx]; mov rcx, [rbx + rsp]; mov rax, [rip + 16]; mov rax, 16[rip]; mov al, [rsi]; mov [rdi], sil; mov rax, [r13]; mov rax, [r12]; mov rax, [r13 + r12]
mov cr0, rax; mov rax, cr3; mov cr4, rcx; mov rax, cr8; mov dr7, rax; mov rax, dr6; mov ds, eax; mov fs, eax; mov eax, cs; mov ax, cs; mov ss, word ptr [rax]
add rax, rbx; add rax, 5; add eax, 1000; add rax, 1000; add rbx, 1000; add al, 5; add bl, 5; add ax, 1000; add ax, 0xffff; add dword ptr [rax], 1; add qword ptr [rax], 1000; add rax, [rbx]; add [rbx], rax; add eax, 0xffffffff; or rax, 1; adc rax, 0; adc rdx, rcx; sbb rax, rax; and rsp, -16; and eax, 0x7fffffff; sub rsp, 8; sub rsp, 256; xor eax, eax; xor r8, r8; cmp rax, 0; cmp byte ptr [rdi], 0; cmp rcx, [rdx]; cmp al, 10; cmp sil, 10; add r8b, r9b
test rax, rax; test al, al; test al, 1; test eax, 0x100; test ecx, 1; test byte ptr [rax], 4; test [rax], ecx; test rcx, 1; test dil, 1
xchg rax, rbx; xchg rbx, rax; xchg rbx, rcx; xchg eax, eax; xchg [rax], rbx; xchg rbx, [rax]; xchg al, bl; xchg ax, cx; xchg r8, rax; xchg byte ptr [rax], cl
inc rax; dec ecx; not rdx; neg al; mul rcx; mul dword ptr [rax]; imul rcx; div rcx; idiv ecx; inc byte ptr [rax]; dec qword ptr [rsp]; imul rax, rbx; imul eax, [rbx]; imul rax, rbx, 10; imul eax, ebx, 1000; imul cx, dx, 300
push rax; push r12; pop rbp; pop r15; push 1; push 1000; push qword ptr [rax]; pop qword ptr [rax]; push fs; pop gs; push ax
shl rax, 1; shl rax, 4; shr ecx, cl; sar rdx, 63; sal eax, 3; rol ax, 8; ror rbx, cl; rcl rax, 1; rcr eax, 2; shl byte ptr [rax], 1; shld rax, rbx, 4; shrd eax, ecx, cl; rol dword ptr [rax], 5
bt rax, 5; bt eax, ecx; bts qword ptr [rax], rcx; bts dword ptr [rax], 3; btr rax, rcx; btc ecx, 1; lock bts dword ptr [rax], 31; lock btr qword ptr [rax], 1
cmpxchg [rdi], rsi; lock cmpxchg [rdi], esi; lock cmpxchg byte ptr [rdi], sil; lock cmpxchg8b [rdi]; lock cmpxchg16b [rdi]; cmpxchg16b xmmword ptr [r8]; lock xadd [rdi], rax; xadd rcx, rdx; lock add dword ptr [rax], 1; lock or dword ptr [rsp], 0; lock inc qword ptr [rax]; xacquire lock add dword ptr [rax], 1
bsf rax, rbx; bsr eax, [rcx]; popcnt rax, rbx; tzcnt eax, ebx; lzcnt r8, r9; movzx eax, al; movzx eax, bl; movzx eax, sil; movzx rax, cx; movzx eax, byte ptr [rdi]; movzx eax, word ptr [rdi]; movsx rax, al; movsx eax, cx; movsx rax, word ptr [rdi]; movsxd rax, ecx; movsxd rax, dword ptr [rdi]; bswap rax; bswap r9d
lea rax, [rbx + rcx*4 + 8]; lea rax, [rip]; lea eax, [rdi + rsi]; lea r8, [rsp + 0x100]; lea rsp, [rbp - 0x28]; lea rax, [rax*8]; lea rax, [rbp]
andn rax, rbx, rcx; andn eax, ebx, [rcx]; mulx rax, rbx, rcx; mulx r8, r9, [r10]; pdep rax, rbx, rcx; pext eax, ebx, ecx; bzhi rax, rbx, rcx; bextr eax, ebx, ecx; shlx rax, rbx, rcx; shrx eax, [rbx], ecx; sarx r8, r9, r10; adcx rax, rbx; adox r8, r9; adcx eax, ecx
ldmxcsr [rsp]; stmxcsr dword ptr [rsp + 4]; fxsave [rax]; fxsave64 [rax]; fxrstor [rax]; fxrstor64 [rdi]; xsave [rax]; xsave64 [rdi]; xrstor [rax]; xrstor64 [rdi]; xsaveopt [rax]; xsavec64 [rdi]; clflush [rax]; clflushopt [rax]; clwb [rax]; fldcw [rsp]; fnstcw [rsp + 2]; fnstenv [rax]; fldenv [rax]; invlpg [rax]; sgdt [rax]; sidt [rax]; lgdt [rax]; lidt [rip + 4]; prefetchnta [rax]; prefetcht0 [rax + 64]; prefetcht1 [rax]; prefetcht2 [rax]; prefetchw [rax]
fld dword ptr [rax]; fld qword ptr [rax]; fld tbyte ptr [rax]; fstp dword ptr [rax]; fstp qword ptr [rax]; fstp tbyte ptr [rax]; fnstsw ax; fnstsw [rax]
rdrand rax; rdrand ecx; rdseed ax; rdpid rax; rdfsbase rax; rdgsbase ecx; wrfsbase rdi; wrgsbase rsi; ltr ax; lldt cx; in al, dx; in eax, dx; in ax, dx; in al, 0x60; out dx, al; out dx, eax; out 0x80, al; out dx, ax; nop word ptr [rax]; nop dword ptr [rax + rax]; invpcid rax, [rcx]
pshufd xmm0, xmm1, 0xe4; pshuflw xmm0, xmm1, 1; pshufhw xmm0, xmm1, 1; shufps xmm0, xmm1, 0; shufpd xmm0, xmm1, 1; palignr xmm0, xmm1, 8; aeskeygenassist xmm0, xmm1, 1; pclmulqdq xmm0, xmm1, 0x11; roundss xmm0, xmm1, 3; roundsd xmm0, [rax], 3; sha1rnds4 xmm0, xmm1, 2; pblendw xmm0, xmm1, 15
movntps [rax], xmm0; movntpd [rax], xmm0; movntdq [rax], xmm9; movntdqa xmm0, [rax]; movnti [rax], ecx; movnti [rax], r8; vmovntps [rax], ymm0; vmovntdq [rax], ymm3; movlps [rax], xmm0; movhps xmm0, [rax]
movd xmm0, eax; movd ecx, xmm9; movd xmm0, dword ptr [rax]; movd dword ptr [rax], xmm1; movq xmm0, rax; movq r8, xmm3; movq xmm0, xmm1; movq xmm0, qword ptr [rax]; movq qword ptr [rax], xmm0
cvtsi2ss xmm0, eax; cvtsi2sd xmm0, rax; cvtsi2sd xmm8, dword ptr [rax]; cvttss2si eax, xmm0; cvttsd2si rax, xmm9; cvtss2si rax, xmm0; cvtsd2si ecx, [rax]
psllw xmm0, 1; pslld xmm0, 2; psllq xmm9, 3; psrlw xmm0, 1; psrld xmm0, xmm1; psrlq xmm0, xmm1; psraw xmm0, 1; psrad xmm0, xmm1; pslldq xmm0, 8; psrldq xmm0, 4; pmovmskb eax, xmm0; movmskps eax, xmm0; movmskpd r8d, xmm9
vfmadd213ss xmm0, xmm1, xmm2; vfmadd213sd xmm0, xmm1, [rax]; vfmadd231ps ymm0, ymm1, ymm2; vfmadd132pd xmm8, xmm9, xmm10; vfnmadd231sd xmm0, xmm1, xmm2; vfmsub213ss xmm0, xmm1, xmm2; vfnmsub132sd xmm0, xmm1, xmm2
vfmaddss xmm0, xmm1, xmm2, xmm3; vfmaddsd xmm0, xmm1, xmm2, xmm9; vfmaddss xmm0, xmm1, xmm2, dword ptr [rax]; vfmaddsd xmm0, xmm1, qword ptr [rax], xmm3; vfmaddps ymm0, ymm1, ymm2, ymm3; vfnmaddsd xmm0, xmm1, xmm2, xmm3; vfmsubpd xmm0, xmm1, xmm2, xmm3
.byte 0x0f, 0x0b; .long 7; .quad 0x1122334455667788; .word 5; .short 5; .ascii "ab" """.strip()
    out += """
mov r10d, fs:[r11d]; mov r10, gs:[r11d]; mov gs:[eax], ecx; mov eax, [esp + 4]; lea eax, [r8d + 4*ecx + 100]; lea rax, [ebp]; add word ptr [r13d], 5; movaps xmm0, fs:[eax]; vaddps ymm1, ymm2, [r9d]; vaddps zmm1, zmm2, [eax + 64]; vgatherdps xmm1, [eax + xmm2*4], xmm3; mov rax, [eip + 8]; mov rax, [ebx*8 + 16]; inc dword ptr gs:[edx]
vmlaunch; vmresume; vmxoff; vmfunc; vmmcall; stgi; clgi; encls; enclu; enclv; retf; retfq; retf 8; rsm; fnop; vmptrld [r10]; vmptrst [rax]; vmclear [r10]; vmclear qword ptr [rax]; vmxon [rdi]; vmread r10, r11; vmread [rax], rcx; vmwrite r11, r10; vmwrite rax, [r9]; invept rax, [rcx]; invvpid r8, xmmword ptr [rcx]
sldt r10w; sldt eax; sldt r9; sldt [rax]; sldt word ptr [r10]; str r10w; str ecx; str rax; str [rax]; ltr r10w; ltr word ptr [rax]; lldt r9w; lldt [rax]; verr ax; verw r9w; verr [rax]; smsw ax; smsw r9; smsw [rcx]; lmsw cx; lmsw [rcx]"""
    out = [x for l in out.split("\n") for x in l.split("; ")]
    for c in "o no b c nae ae nb nc e z ne nz be na a nbe s ns p pe np po l nge ge nl le ng g nle".split(): out += [f"set{c} al", f"cmov{c} rax, rbx"]
    out += ["sete byte ptr [rax]", "setne r9b", "setc sil", "cmovz eax, [rcx]"]
    for i in "sqrtss sqrtsd rsqrtss rcpss addss addsd mulss mulsd subss subsd minss minsd divss divsd maxss maxsd".split(): out += [f"{i} xmm0, xmm1", f"v{i} xmm8, xmm1, xmm9", f"{i} xmm9, [rax]"]
    for i in "ucomiss ucomisd comiss comisd".split(): out += [f"{i} xmm0, xmm9", f"v{i} xmm8, [rax]"]
    for i in "cvtss2sd cvtsd2ss".split(): out += [f"{i} xmm0, xmm9", f"v{i} xmm8, xmm1, xmm2"]
    for i in "sqrtps sqrtpd cvtdq2ps cvtps2dq cvttps2dq ptest".split(): out += [f"{i} xmm0, xmm9", f"v{i} ymm8, ymm1"]
    for i in "andps andpd andnps orps xorps xorpd addps addpd mulps mulpd subps subpd divps divpd unpcklps unpckhps punpckldq punpcklqdq punpckhqdq punpckhdq punpcklbw pcmpeqb pcmpeqw pcmpeqd pcmpgtb pcmpgtd paddb paddw paddd paddq psubb psubd psubq pmuludq pand pandn por pxor pminub pmaxub pshufb pmulld aesenc aesenclast aesdec aesdeclast".split(): out += [f"{i} xmm0, xmm9", f"{i} xmm9, [rax]", f"v{i} xmm8, xmm1, xmm2", f"v{i} ymm1, ymm2, [r9]"]
    for i in "aesimc sha1nexte sha1msg1 sha1msg2 sha256msg1 sha256msg2".split(): out.append(f"{i} xmm1, xmm2")
    out.append("sha256rnds2 xmm1, xmm2, xmm0")
    for i in "movups movupd movaps movapd movdqa movdqu".split(): out += [f"{i} xmm0, xmm9", f"{i} xmm9, [rax]", f"{i} [rsp + 16], xmm3", f"v{i} ymm0, [rax]", f"v{i} [rax], ymm9"]
    for i in "movss movsd".split(): out += [f"{i} xmm0, xmm9", f"{i} xmm9, [rax]", f"{i} [rsp + 16], xmm3", f"v{i} xmm0, [rax]", f"v{i} [rax], xmm9"]
    two = lambda i: [f"{i} xmm0, xmm9", f"{i} xmm9, [rax]"]
    # LLVM swaps `xmm1, xmm9` where the order means nothing, which saves a byte.
    three = lambda i: [f"v{i} xmm8, xmm9, xmm1", f"v{i} ymm0, ymm9, ymm2", f"v{i} ymm1, ymm2, [r8]"]
    for i in "packssdw packsswb packusdw packuswb pavgb pavgw pmaddubsw pmaddwd pmulhrsw pmulhw pmulhuw pmullw psadbw psignb psignw psignd pcmpgtw psubw minps minpd maxps maxpd gf2p8mulb".split(): out += two(i) + three(i)
    for i in "rcpps rsqrtps".split(): out += two(i) + [f"v{i} ymm8, ymm1"]
    out += two("phminposuw") + ["cvtpd2dq xmm0, xmm9", "cvttpd2dq xmm9, [rax]", "vcvtpd2dq xmm0, ymm9", "vcvttpd2dq xmm9, ymm0", "vcvttpd2dq xmm1, xmm2", "lddqu xmm9, [rdi]", "vlddqu ymm0, [r9]", "maskmovdqu xmm0, xmm9", "vcvtps2ph xmm0, ymm9, 4", "vcvtps2ph [rax], ymm1, 0", "vcvtps2ph xmm9, xmm1, 0"]
    for i in "cmpps cmppd dpps mpsadbw gf2p8affineqb gf2p8affineinvqb".split(): out += [x + ", 3" for x in two(i) + three(i)]
    for i in "pshufb pmulld aesenc aesdeclast".split(): out += three(i)
    for i in "cmpss cmpsd insertps dppd".split(): out += [x + ", 3" for x in two(i)] + [f"v{i} xmm8, xmm1, xmm9, 1"]
    for i in "roundps roundpd".split(): out += [x + ", 3" for x in two(i)] + [f"v{i} ymm8, ymm1, 1"]
    for i in "pcmpestrm pcmpestri pcmpistrm pcmpistri".split(): out += [x + ", 0x1a" for x in two(i)]
    preds = "eq lt le unord neq nlt nle ord eq_uq nge ngt false neq_oq ge gt true eq_os lt_oq le_oq unord_s neq_us nlt_uq nle_uq ord_s eq_us nge_uq ngt_uq false_os neq_os ge_oq gt_oq true_us".split()
    for n, i in enumerate(preds):
        if n < 8: out += [f"cmp{i}ps xmm0, xmm9", f"cmp{i}sd xmm9, [rax]"]
        out += [f"vcmp{i}pd ymm8, ymm9, ymm1", f"vcmp{i}ss xmm8, xmm9, xmm1", f"vcmp{i}ps k1, zmm1, zmm2", f"vcmp{i}sd k2 {{k1}}, xmm1, xmm2"]
    for i in "eq lt le neq nlt nle".split(): out += [f"vpcmp{i}ud k1, zmm1, zmm2", f"vpcmp{i}uq k1, zmm1, [rax]"] + [f"vpcmp{i}{c} k3, zmm1, zmm2" for c in "bwdq" if i != "eq"]
    out += ["vpclmulqdq ymm0, ymm1, ymm9, 0x11", "vpshufd ymm0, ymm9, 0xe4", "vpalignr ymm0, ymm1, ymm2, 8", "vshufps ymm0, ymm1, [rax], 1"]
    for i in "permilps permilpd psrlvd psrlvq psravd psllvd psllvq pdpbssd pdpbssds pdpbsud pdpbsuds pdpbuud pdpbuuds pdpwsud pdpwsuds pdpwusd pdpwusds pdpwuud pdpwuuds".split(): out += three(i)
    out += ["vpermd ymm0, ymm9, ymm2", "vpermps ymm8, ymm1, [rax]", "vtestps xmm0, xmm9", "vtestps ymm9, ymm0", "vtestpd ymm0, [rax]", "{evex} vpaddd xmm0, xmm1, xmm2", "{vex} vpaddd xmm0, xmm1, xmm2"]
    # The bytes of an element and of an index.
    for i, e, x in (("pgatherdd", 4, 4), ("pgatherdq", 8, 4), ("pgatherqd", 4, 8), ("pgatherqq", 8, 8), ("gatherdps", 4, 4), ("gatherdpd", 8, 4), ("gatherqps", 4, 8), ("gatherqpd", 8, 8)):
        for wide in (16, 32):
            d, n = ("y" if wide // max(e, x) * z > 16 else "x" for z in (e, x))
            out += [f"v{i} {d}mm0, [rdi + {n}mm1*{e}], {d}mm2", f"v{i} {d}mm9, [r8 + {n}mm12*1 + 16], {d}mm10"]
    for i in "psllw pslld psllq psrlw psrld psrlq psraw psrad".split(): out += [f"v{i} ymm0, ymm9, xmm2", f"v{i} ymm9, ymm1, 3", f"v{i} xmm0, xmm1, [rax]"]
    out += ["vpslldq ymm0, ymm1, 4", "vpsrldq xmm0, xmm9, 4", "vpmovmskb eax, ymm9", "vpmovmskb ecx, xmm1", "vmovmskps eax, ymm1", "vmovmskpd r8d, ymm9"]
    out += ["extrq xmm0, xmm9", "extrq xmm9, 8, 16", "insertq xmm9, xmm1", "insertq xmm0, xmm9, 8, 255", "movntss [rax], xmm9", "movntsd [r10], xmm5"]
    out += ["crc32 eax, bl", "crc32 edi, sil", "crc32 r8d, cx", "crc32 eax, r9d", "crc32 rax, rbx", "crc32 r8, cl", "crc32 eax, dword ptr [rdi]"]
    out += ["xsaves [rax]", "xsaves64 [rdi]", "xrstors [r8]", "xrstors64 [rax]"]
    return out

def evex():
    """AVX-512: one form of each row, with registers, a displacement and decorations that go round."""
    out, n = [], 0
    sizes = {1: "byte", 2: "word", 4: "dword", 8: "qword", 16: "xmmword", 32: "ymmword", 64: "zmmword"}
    base = ["rax", "r13", "rsp", "r12", "rbp", "r9"]
    for line in open(os.path.join(ROOT, "x86_64", "evex_rows.txt")):
        name, form, *_, scale, _, kinds, flags = line.split()
        kinds, scale = [k.split("/") for k in kinds.split(",")], int(scale)
        for memory in (False, True):
            if not any(any(k[0].isdigit() == memory for k in some) for some in kinds if len(some) > 1 or some[0][0].isdigit()): 
                if memory: continue
            n += 1
            parts, isa = [], False
            for i, some in enumerate(kinds):
                k = next((k for k in some if k[0].isdigit() == memory), some[0])
                if k[0].isdigit():
                    isa = True
                    # What one byte can hold, what it cannot, and none.
                    at = [scale * 3, scale * -128, scale * 128, 1, 0][n % 5]
                    where = base[n % 6] + (f" + {k[-1]}mm{[4, 13, 21, 30][n % 4]}*{[1, 2, 4, 8][n % 4]}" if not k.isdigit() else " + r10*4" if n % 3 == 0 else "") + (f" + {at}" if at else "")
                    size, times = int(re.match(r"\d+", k)[0]), ""
                    if "b" in flags and n % 2: e = int(flags[flags.index("b") + 1]); times = "{1to%d}" % (size // e); size = e
                    parts.append(f"{sizes[size]} ptr [{where}]{times}")
                elif k in "xyz": parts.append(f"{k}mm{(n * 7 + i * 11) % 32}")
                elif k == "k": parts.append(f"k{(n + i * 3) % 8}")
                elif k == "i": parts.append(str(n % 128))
                else: parts.append(["eax", "r9d", "edi", "r15d"][(n + i) % 4] if k == "d" else ["rax", "r9", "rdi", "r15"][(n + i) % 4])
            gather = any(k[-1] in "xyz" and k[0].isdigit() for some in kinds for k in some)
            # An instruction that reads a register twice, or a gather whose registers meet, is no case.
            if len(set(re.sub("[xyz]mm", "", p) for p in parts if "mm" in p and "[" not in p)) < sum("mm" in p and "[" not in p for p in parts): continue
            if form in "vx": parts = [re.sub(r"mm(\d+)", lambda m: f"mm{int(m[1]) % 16}", p) for p in parts]
            # LLVM has two forms of these, and takes the shorter.
            if name.startswith("vmov") and form == "v" and not isa: continue
            if name.startswith("v") and form == "e" and not isa and all("mm" not in p or int(re.search(r"mm(\d+)", p)[1]) < 16 and p[0] != "z" for p in parts): continue
            low = [int(m[1]) < 8 for p in parts if (m := re.search(r"mm(\d+)", p))]
            # It swaps the operands of these where that is shorter.
            if form == "v" and not isa and low[1:] == [True, False]: continue
            if gather: parts[0] += " {k%d}" % (n % 7 + 1)
            elif "k" in flags and n % 3: parts[0] += " {k%d}" % (n % 7 + 1) + (" {z}" if "z" in flags and n % 3 == 2 and "[" not in parts[0] else "")
            if not isa and n % 2 and form == "e":
                last = "{%s-sae}" % ["rn", "rd", "ru", "rz"][n // 2 % 4] if "e" in flags else "{sae}" if "s" in flags else ""
                if last: parts.insert(len(parts) - (kinds[-1][0] in "idq" and len(kinds) > 2), last)
            out.append("{vex} " * (form == "x") + name + " " + ", ".join(parts))
    for line in open(os.path.join(ROOT, "x86_64", "vendor_texts.txt")):
        for t in re.sub(r"^\{\w+\}", "", line.split("|")[1].strip()).replace("#", "4").replace("@", "").replace("$", "").split(";"): out.append(t)
    return sorted(set(out))

def text(path):
    b = open(path, "rb").read()
    off, = struct.unpack_from("<Q", b, 0x28)
    size, n, names = struct.unpack_from("<HHH", b, 0x3a)
    heads = [struct.unpack_from("<IIQQQQIIQQ", b, off + i * size) for i in range(n)]
    table = heads[names]
    for h in heads:
        start = table[4] + h[0]
        if b[start:b.index(b"\0", start)] == b".text": return b[h[4]:h[4] + h[5]]
    sys.exit("no .text")

# LLVM's own spelling of the Intel cases, and what people write that it does not.
def att():
    more = """mov %rbx, 8(%rcx); mov (%rdi), %rax; movq %r12, 0x48(%rdi); movq 0(%rsp), %rax; sub $0x1000,%rcx; test %rcx,(%rcx); cmp $0x1000,%rax; lea 24(%rsp),%rcx; push 80(%rcx); pop 80(%rcx); push $5; pushq $-1; pushq %rax; popq %r12; pushw %ax; push %fs; pushq %gs; popq %fs; pop %gs
btq %rax, (%rdx); btsq %rcx, (%rdi); btrq %r8, (%r9); btcq %rax, 8(%rcx); btl $3, %eax; setc %al; setb (%rax); sete %sil; tzcnt %rax, %rax; bsf %rcx, %rcx; cmovz %rbx, %rax; cmovb %rcx, %rdx; cmovl %eax, %ebx; cmovll %eax, %ebx; cmovlq %rax, %rbx; cmovbl (%rax), %ecx; cmovnel %ecx, %edx; cmovbel %ecx, %edx; cmovgeq (%rax), %r9; cmovnl %ecx, %edx; cmovsl %eax, %ecx; cmovpq %rax, %rcx
lock xadd %rax, (%rcx); lock; xaddl %eax, (%rdx); lock xaddq %rax, (%rcx); lock cmpxchg %rcx, (%rdi); lock cmpxchgl %ecx, (%rdi); lock cmpxchg16b (%rdi); lock incq (%rax); xchg %rax, (%rcx); xchgb %al, (%rcx); xchgq %rbx, %rcx; xchg (%rcx), %edx
movabsq $0x1122334455667788, %rax; movabs $5, %rcx; movq $5, %rax; movq $-1, %rax; movq $0x7fffffff, %rcx; mov $5, %eax; mov $0xffffffff, %eax; movl $1, (%rax); movb $1, (%rax); movw $1, 2(%rax); movq $-5, -0x80(%rax,%rcx,8)
movzbl %al, %eax; movzbl (%rdi), %eax; movzbw %al, %ax; movzbq %sil, %rax; movzwl %cx, %eax; movzwq (%rdi), %r8; movsbl %al, %eax; movsbw (%rax), %cx; movsbq (%rdi), %rax; movswl %ax, %ecx; movswq %cx, %rcx; movslq %ecx, %rax; movslq (%rdi,%rcx,4), %rax; movzx %al, %eax; movsx %cx, %rax
cltq; cqto; cltd; cwtl; cwtd; cbtw; retq; ret; retq $8; ret $16; leave; leaveq; syscall; cpuid; rdtsc; ud2; int3; lret; lretq; lretl; lret $8; int $0x80; int $3; hlt; pause; pushfq; popfq; pushf; popf; iretq; sysretq; swapgs; nop; nopw (%rax); nopl (%rax,%rax); nopl 8(%rax,%rax,1)
rep movsb; rep movsq; rep; stosq; repne scasb; repe cmpsb; rep movsl; rep stosl; movsw; lodsl; insl; outsl; cld; std
shl $4, %rax; shll %cl, (%rax); shlq %cl, %rbx; shl %eax; shrq (%rax); sarl $31, %eax; sall $2, %eax; rolw $8, %ax; roll $8, %eax; rorq %cl, %rbx; shldq $4, %rax, %rbx; shrdl %cl, %eax, (%rbx); shld %cl, %eax, %ebx
imul %rbx, %rax; imulq $10, %rbx, %rax; imull $1000, %ebx; imull (%rax), %ebx; mulq %rcx; mul %rcx; mull (%rax); divq %rcx; idivl (%rax); negq %rax; notl %ecx; incl (%rax); decq %rcx; sbbq %rax, %rax; sbb %rcx, %rdx; subl $1, %ecx; adcq $0, %r8; adcxq %rax, %rbx; adoxq (%rax), %rbx; mulxq 8(%rsi), %rax, %rbx; mulx %rcx, %r8, %r9; andnq %rax, %rbx, %rcx; bextrl %eax, (%rbx), %ecx; shlxq %rax, %rbx, %rcx; pdepq %rax, %rbx, %rcx
mov %fs:0x28, %rax; movq %fs:0, %rax; mov %gs:(%rax), %rcx; mov %fs:8(%rax,%rcx,4), %ecx; mov (,%rax,8), %rcx; mov 16(,%rax,8), %rcx; mov (%rax,%rcx), %rdx; mov (%r13), %rax; mov (%r12), %rax; mov 16(%rip), %rax; mov (8+8)(%rax), %rcx; mov 8*3(%rax), %rcx; mov -8(%rbp), %rax; mov ( %rax , %rcx , 2 ), %rdx; movl 0x1000, %eax; lea (%rax,%rax,4), %eax; leal 1(%rax), %ecx
mov %rax, %cr0; movq %cr3, %rax; mov %rax, %dr7; mov %ax, %ds; movw %ax, %ds; movl %ds, %eax; mov %cs, %eax; movw %ss, (%rax); lgdt (%rax); lidt 4(%rip); ltr %ax; ltrw %ax; lldt %cx; invlpg (%rax); wrfsbase %rdi; rdgsbaseq %rax; wrfsbaseq %rax; inb %dx, %al; inl %dx, %eax; in %dx, %ax; outb %al, %dx; outl %eax, %dx; out %al, $0x80; outb %al, $0x80; inb $0x60, %al; rdrandq %rax; rdseedl %ecx; bswapq %rax; bswapl %r9d; crc32b %al, %ecx; crc32q %rax, %rcx; crc32l (%rax), %ecx; popcntl %eax, %ecx; popcntq (%rax), %rcx; lzcntl %eax, %ecx; bsrq %rax, %rcx
movl %fs:(%r11d), %r10d; movq %gs:8(%eax,%ecx,4), %rax; leal (%edi), %eax; sldtw %r10w; sldt %r10w; strq %rax; str (%rax); vmreadq %r11, %r10; vmread %r11, (%r10); vmwrite %r11, %r10; vmptrld (%r10); mov 0x1a8 (% rdi), % r8; vaddps %zmm1, %zmm2, %zmm3 {% k1}
fnstenv (%r8); stmxcsr 0x18(%r8); ldmxcsr (%rsp); fldl (%rax); flds (%rax); fldt (%rax); fstpl (%rax); fstps (%rsp); fstpt 16(%rax); fnstcw (%rsp); fldcw 2(%rsp); fxsave (%rax); fxsave64 (%rax); xsave64 (%rdi); fnstsw %ax; clflush (%rax); prefetchnta (%rax); prefetcht0 64(%rax)
movq %rax, %xmm0; movq %xmm3, %r8; movq %xmm1, %xmm0; movq (%rax), %xmm0; movq %xmm0, (%rax); movd %eax, %xmm0; movss (%rax), %xmm1; movsd %xmm1, 8(%rsp); movups %xmm0, (%rax); movaps %xmm6, 0x10(%rsp); movdqa (%rsi), %xmm0; pshufd $0xe4, %xmm1, %xmm0; pslldq $8, %xmm1; paddq %xmm1, %xmm2; vpaddd %ymm1, %ymm2, %ymm3; vpxor (%rax), %xmm9, %xmm8; cvtsi2sdq %rax, %xmm0; cvtsi2sdl (%rax), %xmm0; cvtsi2sd %eax, %xmm1; cvtsi2ssq (%rax), %xmm9; cvttsd2si %xmm0, %rax; vextracti128 $1, %ymm0, %xmm1; vinserti128 $1, %xmm0, %ymm1, %ymm2; vfmadd231ps %ymm0, %ymm1, %ymm2; vcvtpd2dqx (%rax), %xmm0; vcvtpd2dqy (%rax), %xmm0; vcvtpd2dq %ymm0, %xmm1; vzeroupper; sha256rnds2 %xmm0, %xmm2, %xmm1; vpgatherdd %ymm2, (%rdi,%ymm1,4), %ymm0
vaddps %zmm1, %zmm2, %zmm3 {%k1}; vaddps %zmm1, %zmm2, %zmm3 {%k1} {z}; vaddps (%rax){1to16}, %zmm2, %zmm3{%k7}{z}; vaddps {rn-sae}, %zmm1, %zmm2, %zmm3; vmovdqu64 %zmm0, 64(%rax); vmovdqu64 %zmm17, 32(%rax) {%k2}; kmovq %k1, %rax; kmovw %eax, %k2; vpternlogq $0xff, %zmm0, %zmm0, %zmm0; vcmpps $1, {sae}, %zmm1, %zmm2, %k3; {vex} vpdpbusd (%rax), %xmm9, %xmm0; {evex} vpaddd %xmm1, %xmm2, %xmm3
.byte 0x0f, 0x0b; .long 7"""
    out = [x for l in more.split("\n") for x in l.split("; ")]
    # `lock;` stands alone before its instruction.
    out = [x for x in out if x not in ("lock", "rep")]
    intel = [x for x in x86() + evex()[::8] if x[0] != "."]
    with tempfile.TemporaryDirectory() as d:
        assembled(d, "x86_64-unknown-none", "\n".join(intel), X86, "raw")
        r = subprocess.run(["objdump", "-d", "--no-show-raw-insn", "--no-leading-addr", d + "/a.o"], capture_output=True, text=True, check=True)
    for l in r.stdout.split("\n"):
        l = " ".join(l.split("#")[0].split())
        # String instructions with their operands, and forms without a name.
        if l and "file format" not in l and l[0] not in "<D" and "%es:" not in l and "(bad)" not in l and "(%dx)" not in l and l[:4] not in ("lods", "outs"): out.append(l)
    return list(dict.fromkeys(out))

def assembled(d, target, lines, features, options):
    src = '#![no_core]#![feature(no_core,lang_items,rustc_attrs)]#![crate_type="lib"]#![allow(internal_features)]\n#[lang="pointee_sized"]trait P{}#[lang="meta_sized"]trait M:P{}#[lang="sized"]trait S:M{}\n#[rustc_builtin_macro]macro_rules! global_asm{()=>{}}\nglobal_asm!(r##"' + lines + '"##,options(' + options + '));'
    open(d + "/a.rs", "w").write(src)
    r = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), "pinned-rustc"), d + "/a.rs", "--target", target, "--emit=obj", "-o", d + "/a.o", "-Ctarget-feature=" + features], capture_output=True, text=True)
    if r.returncode: sys.exit(r.stderr[:6000])

def make(name, target, cases, features, options="raw", file="asm_cases.txt"):
    lines = "\n".join(c + "\n.byte " + ",".join(str(x) for x in MARK) for c in cases)
    if any('"##' in c for c in cases): sys.exit("quote")
    with tempfile.TemporaryDirectory() as d:
        assembled(d, target, lines, features, options)
        got = text(d + "/a.o").split(MARK)
    if len(got) != len(cases) + 1: sys.exit("marks")
    with open(os.path.join(ROOT, name, file), "w") as f:
        for c, b in zip(cases, got): f.write(b.hex() + " " + c + "\n")
    print(name, file, len(cases))

make("aarch64", "aarch64-unknown-none", arm() + simd(), "+v9a,+rcpc3,+jsconv,+i8mm,+fcma,+frintts,+dotprod,+rdm,+faminmax,+fp8,+lse128,+aes,+sha2,+sha3,+sm4,+crc,+fp16,+rand,+ssbs,+mte,+dit,+paca,+pacg,+ecv,+sb,+dpb,+sve")
X86 = "+avx512f,+avx512cd,+avx512vl,+avx512dq,+avx512bw,+avx512vbmi,+avx512vbmi2,+avx512vnni,+avx512ifma,+avx512bitalg,+avx512bf16,+avx512fp16,+avx512vpopcntdq,+avx512vp2intersect,+avx2,+fma,+fma4,+aes,+vaes,+sha,+bmi,+bmi2,+adx,+sse4.2,+popcnt,+sse4a,+gfni,+f16c,+vpclmulqdq,+avxvnni,+avxifma,+avxneconvert,+avxvnniint8,+avxvnniint16,+xsaves,+crc32"
make("x86_64", "x86_64-unknown-none", x86() + evex(), X86)
make("x86_64", "x86_64-unknown-none", att(), X86, "raw,att_syntax", "att_cases.txt")
