#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif
#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include <errno.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include "temp_dir.h"
#include <fcntl.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif


typedef struct Stage0Case {
    const char *name;
    const char *rel_path;
    const char *expected_stdout;
    int extern_mode; /* 0=none, 1=rung2, 2=wavee 5 real crates, 3=wavef 5 real foundation crates */
} Stage0Case;

static const Stage0Case CASES[] = {
    {
        "01_hello",
        "tests/01_hello.rs",
        "hello from mblaze!\nanswer = 42, ok = true\n",
        0
    },
    {
        "02_fib_loop",
        "tests/02_fib_loop.rs",
        "fib(10) = 55\nfib(20) = 6765\nsum(10) = 55\n",
        0
    },
    {
        "03_enum_match",
        "tests/03_enum_match.rs",
        "empty = 0\ncircle = 48\nrect = 35\ncls = zero, one, many\n",
        0
    },
    {
        "04_struct_methods",
        "tests/04_struct_methods.rs",
        "ticks = 16, final = 28, sum = 20\n",
        0
    },
    {
        "05_using_alloc",
        "tests/05_using_alloc.rs",
        "s5 = 55, s6 = 91, used = 88\n",
        0
    },
    {
        "06_modules_use",
        "tests/06_modules_use.rs",
        "add = 12, pair = 30, area = 36, root = 112\n",
        0
    },
    {
        "07_generics_option_result",
        "tests/07_generics_option_result.rs",
        "swap = (7, 42), res = (5, -1), opt = (9, 0)\n",
        0
    },
    {
        "08_traits_dispatch",
        "tests/08_traits_dispatch.rs",
        "c = 36, s = 76, n = 21, w = 48\n",
        0
    },
    {
        "09_closures_for",
        "tests/09_closures_for.rs",
        "cl = (25, 2, 26), rng = (10, 12), seq = (100, 15, 15)\n",
        0
    },
    {
        "10_tuples_ptrs_qmark",
        "tests/10_tuples_ptrs_qmark.rs",
        "tup = 140, ptr = (66, true, 1), q = (12, -1, 12, -99)\n",
        0
    },
    {
        "11_rung1_macros_iflet_patterns",
        "tests/11_rung1_macros_iflet_patterns.rs",
        "counter=42\nsum=10\nnested=99\nwhile_let=10\nrest_a=5\nlet_else=15 -1\nor_at=1 40\ntls=10\n",
        0
    },
    {
        "12_rung1_assoc_dyn_impl_trait",
        "tests/12_rung1_assoc_dyn_impl_trait.rs",
        "dyn=24 75\nassoc=77\nimpl_fn=20\nimpl_ret=24\n",
        0
    },
    {
        "13_rung1_core_frame_vec_soa_cow",
        "tests/13_rung1_core_frame_vec_soa_cow.rs",
        "frame_soa_cow=131\ncell_uninit=15 33\natomic=100 123\nunaligned=67305985 used=88\n",
        0
    },
    {
        "14_rung1b_syntax_2024_with_ranges",
        "tests/14_rung1b_syntax_2024_with_ranges.rs",
        "with_cap=20 chain=20 upd=80/3\narr=42 ranges=6/5 str=30\nlocal=13 div_ceil=4 raw=1\n",
        0
    },
    {
        "15_rung2_extern_crates",
        "tests/15_rung2_extern_crates.rs",
        "aligned=32 tag=99 ver=3 magic=48879\nxxh64_hello=2794345569481354659\n",
        1
    },
    {
        "16_waved_offset_labels_slices",
        "tests/16_waved_offset_labels_slices.rs",
        "off=true def=42 slice=2/1/131\nlbl=26 cr=2/true/true\nstr=2/2/true/3\nguard=17/-1 tok=606\n",
        0
    },
    {
        "17_wavee_full_crates",
        "tests/17_wavee_full_crates.rs",
        "float=3 2\nu128=14898028828002564138\nhex=97 chunk=101 kind=true\nstr=10 23 11 true\nmisc=true true 10 42\n",
        0
    },
    {
        "18_wavee_live_real_crates",
        "tests/18_wavee_live_real_crates.rs",
        "edition=true true\nunicode=true true 9 true\nphf=32 3 true true\nint=true true 255\nrustc_lexer=true 20 true true true 20 true 1 1\n",
        2
    },
    {
        "19_wavef_engines_and_crates",
        "tests/19_wavef_engines_and_crates.rs",
        "const_eval=9 42 true\nderef=47\natomics=100 true 200 true\n",
        0
    },
    {
        "20_wavef_live_foundation_crates",
        "tests/20_wavef_live_foundation_crates.rs",
        "rng=true true 21\nleb128=true true true true\nmemchr=true\nsha256=true true true\nbitflags=5 5\n",
        3
    },
    {
        "21_waveg_core_prelude_and_gats",
        "tests/21_waveg_core_prelude_and_gats.rs",
        "waveg_prelude_ok 159\n",
        0
    },
    {
        "22_waveg_live_blake3_sha1_sfi_textsize_sniff",
        "tests/22_waveg_live_blake3_sha1_sfi_textsize_sniff.rs",
        "waveg_live5_ok b3=149 s1=169 sfi=1 ts=5 png=640x480\n",
        4
    },
    {
        "23_waveh_live_spine_crates",
        "tests/23_waveh_live_spine_crates.rs",
        "own=17241709254077376921 fname=lib.rs ext=rs p2=50 hex=deadbeef b64_len=24 dec_len=17 url_len=4 zstd_fcs=5 leb_u=624485 leb_i=-123456 b3=af1349b9\n",
        5
    },
    {
        "24_wavei_live_deflate_glob_radix",
        "tests/24_wavei_live_deflate_glob_radix.rs",
        "adler=300286872 crc=3421780262 glob_ok=1 radix_pack=20014547621496\n",
        6
    },
    {
        "25_wavej_live_paths_spin_data_semver_queue",
        "tests/25_wavej_live_paths_spin_data_semver_queue.rs",
        "paths=tools/mblaze/src spin_rounds=16 data_pos=1337 semver_lim=1024 qsum=60\n",
        7
    },
    {
        "26_wavek_live_text_units_tar_cond",
        "tests/26_wavek_live_text_units_tar_cond.rs",
        "text_bytes=15 parsed=-42 units_bytes=1536 len_nm=2500000 tar_ok=1 tar_none=1 cond_ok=1\n",
        8
    },
    {
        "27_wavek_live_regex_roots_meter_reclaim_trace_machine",
        "tests/27_wavek_live_regex_roots_meter_reclaim_trace_machine.rs",
        "re_ok=1 roots_ok=1 meter=3/1500/13 reclaim=42/0 trace_ok=1 mach=2/99\n",
        9
    },
    {
        "28_pass2_mod_dyn_scoping",
        "tests/28_pass2_mod_dyn_scoping.rs",
        "mod2a=40 plant=10 dyn=42/47 vec=42 cell=15/13 text=99/0 turbo=77\n",
        0
    },
    {
        "29_emit_c99_ffi_unit_match",
        "tests/29_emit_c99_ffi_unit_match.rs",
        "",
        0
    },
    {
        "30_emit_c99_const_initializers",
        "tests/30_emit_c99_const_initializers.rs",
        "",
        0
    },
    {
        "31_emit_c99_slices",
        "tests/31_emit_c99_slices.rs",
        "",
        0
    },
    {
        "slice_len_receiver",
        "tests/slice_len_receiver.rs",
        "",
        0
    },
    {
        "32_emit_c99_wide_comparison",
        "tests/32_emit_c99_wide_comparison.rs",
        "",
        0
    },
    {
        "33_emit_c99_str_pattern_split",
        "tests/33_emit_c99_str_pattern_split.rs",
        "",
        0
    },
    {
        "34_emit_c99_nonnull_fat_ptr",
        "tests/34_emit_c99_nonnull_fat_ptr.rs",
        "",
        0
    },
    {
        "35_emit_c99_shadowed_using",
        "tests/35_emit_c99_shadowed_using.rs",
        "",
        0
    },
    {
        "36_emit_c99_option_none",
        "tests/36_emit_c99_option_none.rs",
        "",
        0
    },
    {
        "37_emit_c99_const_function_aliases",
        "tests/37_emit_c99_const_function_aliases.rs",
        "",
        0
    },
    {
        "38_index_trait_and_slice_eq",
        "tests/38_index_trait_and_slice_eq.rs",
        "",
        0
    },
    {
        "39_generic_inference",
        "tests/39_generic_inference.rs",
        "",
        0
    },
    {
        "40_maybe_uninit_array",
        "tests/40_maybe_uninit_array.rs",
        "",
        0
    },
    {
        "41_iterator_context",
        "tests/41_iterator_context.rs",
        "",
        0
    },
    {
        "42_double_ended_iterators",
        "tests/42_double_ended_iterators.rs",
        "",
        0
    },
    {
        "43_wave_m1_methods_iter_str",
        "tests/43_wave_m1_methods_iter_str.rs",
        "",
        0
    },
    {
        "44_wave_m3_gat_result_method_mut",
        "tests/44_wave_m3_gat_result_method_mut.rs",
        "",
        0
    },
    {
        "48_wave_n4_args_infer",
        "tests/48_wave_n4_args_infer.rs",
        "",
        0
    },
    {
        "49_wave_n3_compiler_walls",
        "tests/49_wave_n3_compiler_walls.rs",
        "",
        0
    },
    {
        "50_vec_alias_arity_permanent",
        "tests/50_vec_alias_arity_permanent.rs",
        "",
        0
    },
    {
        "52_wave_o1_types_assoc_variants",
        "tests/52_wave_o1_types_assoc_variants.rs",
        "",
        0
    },
    {
        "53_wave_o2_small_buckets",
        "tests/53_wave_o2_small_buckets.rs",
        "",
        0
    },
    {
        "54_wave_n2_midtier",
        "tests/54_wave_n2_midtier.rs",
        "",
        0
    },
    {
        "55_wave_n2_batch_j",
        "tests/55_wave_n2_batch_j.rs",
        "",
        0
    },
    {
        "56_wave_p2_frontend_crates",
        "tests/56_wave_p2_frontend_crates.rs",
        "",
        0
    },
    {
        "57_wave_p3_backend_crates",
        "tests/57_wave_p3_backend_crates.rs",
        "",
        0
    },
    {
        "58_wave_p4_emit_clang_zero",
        "tests/58_wave_p4_emit_clang_zero.rs",
        "",
        0
    },
    {
        "59_wave_p5_top8_crates",
        "tests/59_wave_p5_top8_crates.rs",
        "",
        0
    },
    {
        "80_using_scopes",
        "tests/80_using_scopes.rs",
        "",
        0
    },
    {
        "81_using_cap_containers",
        "tests/81_using_cap_containers.rs",
        "",
        0
    },
    {
        "82_using_dispatch",
        "tests/82_using_dispatch.rs",
        "",
        0
    },
    {
        "83_using_provide_drop",
        "tests/83_using_provide_drop.rs",
        "",
        0
    },
    {
        "85_core_views",
        "tests/85_core_views.rs",
        "",
        0
    },
    {
        "86_rposition",
        "tests/86_rposition.rs",
        "",
        0
    },
    {
        "87_pipe",
        "tests/87_pipe.rs",
        "",
        0
    },
    {
        "88_char_escape",
        "tests/88_char_escape.rs",
        "",
        0
    },
    {
        "89_reverse_chunks",
        "tests/89_reverse_chunks.rs",
        "",
        0
    },
    {
        "90_const_affix",
        "tests/90_const_affix.rs",
        "",
        0
    },
    {
        "91_const_integer",
        "tests/91_const_integer.rs",
        "",
        0
    },
    {
        "92_match_guards",
        "tests/92_match_guards.rs",
        "",
        0
    },
    {
        "84_range_bounds",
        "tests/84_range_bounds.rs",
        "",
        0
    },
    {
        "85_move_capture_drop",
        "tests/85_move_capture_drop.rs",
        "",
        0
    },
    {
        "modern_core_methods",
        "tests/modern_core_methods.rs",
        "",
        0
    }
};

typedef struct RealLeafTarget {
    const char *path;
    const char *extra_flags;
} RealLeafTarget;

static const RealLeafTarget RUNG1_REAL_LEAVES[] = {
    { "crates/blaze-mem/src/align.rs", "" },
    { "crates/blaze-mem/src/racy.rs", "" },
    { "crates/blaze-own/src/found.rs", "" },
    { "crates/blaze-own/src/disjoint_ranges.rs", "" },
    { "crates/blaze-own/src/xxhash.rs", "" },
    { "crates/blaze-own/src/error.rs", "" },
    { "crates/blaze-own/src/plant.rs", "" },
    { "crates/blaze-own/src/cow.rs", "" },
    { "crates/blaze-own/src/macros.rs", "" },
    { "crates/blaze-own/src/make.rs", "" },
    { "crates/blaze-own/src/sorted_slice.rs", "" },
    { "crates/blaze-fixed/src/brand.rs", "" },
    { "crates/blaze-fixed/src/planted.rs", "" },
    { "crates/blaze-format-core/src/placed.rs", "" },
    { "crates/blaze-format-core/src/planted.rs", "" },
    { "tools/mblaze/tests/line_break_root.rs", "" },
    /* Wave E: 6 COMPLETE real multi-file Blaze crates -> strict ISO C99 .o */
    { "crates/blaze-fixed/src/lib.rs", "" },
    { "crates/edition/src/lib.rs", "" },
    { "crates/blaze-unicode/src/lib.rs", "" },
    { "crates/blaze-phf/src/lib.rs", "" },
    { "crates/blaze-int/src/lib.rs", "" },
    { "crates/rustc_lexer/src/lib.rs", "--workspace crates/blaze-bootstrap --workspace-pkg rustc_lexer " },
    /* Wave F: +5 MORE COMPLETE unmodified real Blaze crates -> strict ISO C99 .o (11/11 total!) */
    { "crates/blaze-rng/src/lib.rs", "" },
    { "crates/blaze-leb128/src/lib.rs", "--workspace crates/blaze-bootstrap --workspace-pkg blaze-leb128 " },
    { "crates/blaze-memchr/src/lib.rs", "--extern blaze_int=crates/blaze-int/src/lib.rs " },
    { "crates/blaze-bitflags/src/lib.rs", "" },
    { "crates/blaze-sha256/src/lib.rs", "" },
    /* Wave G: +6 MORE COMPLETE unmodified real Blaze crates -> strict ISO C99 .o (17/17 total!) */
    { "crates/blaze-blake3/src/lib.rs", "--extern blaze_int=crates/blaze-int/src/lib.rs " },
    { "crates/blaze-sha1/src/lib.rs", "" },
    { "crates/blaze-sfi-verify/src/lib.rs", "" },
    { "crates/blaze-text-size/src/lib.rs", "" },
    { "crates/blaze-sniff/src/lib.rs", "" },
    { "crates/blaze-query/src/lib.rs", "" },
    /* Wave H: +4 HUGE COMPLETE unmodified real Blaze crates -> strict ISO C99 .o (21/21 total!)
     * Including Foundation Spine `blaze-own` (55 files, 56.6K LOC, 205 `using` clauses) + `blaze-hex` + `blaze-base64` + `blaze-zstd`! */
    { "crates/blaze-own/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs " },
    { "crates/blaze-hex/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs " },
    { "crates/blaze-base64/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs " },
    { "crates/blaze-zstd/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs " },
    /* Wave I: +3 COMPLETE unmodified real Blaze crates -> strict ISO C99 .o (24/24 total!)
     * `blaze-deflate` (RFC 1950/1951/1952 + comptime CRC-32), `blaze-glob` (POSIX char classes + fn_ptr matchers),
     * and `blaze-radix` (`OnceLock` + `&dyn Workers` + const `&dyn Trait`). */
    { "crates/blaze-deflate/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs " },
    { "crates/blaze-glob/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs " },
    { "crates/blaze-radix/src/lib.rs", "" },
    /* Wave J: +5 MORE COMPLETE unmodified real Blaze crates -> strict ISO C99 .o (29/29 total!)
     * `blaze-paths` (comptime `ConstPath::new`/`join`/`as_str`), `blaze-spin` (POSIX `clock_gettime`/`sched_yield`),
     * `blaze-data` (39.3K C99 lines: `Value`, JSON Pointer/Path, `using alloc`, `?` `From<AllocFailure>`, `i128` checked math),
     * `blaze-semver` (SemVer 2.0, `<str as Ord>::cmp`, `Ordering::then_with`, `u8::is_ascii_digit`),
     * and `blaze-queue` (lock-free `ArrayQueue` + `SegQueue`). */
    { "crates/blaze-paths/src/lib.rs", "" },
    { "crates/blaze-spin/src/lib.rs", "--extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs " },
    { "crates/blaze-data/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs --extern blaze_hex=crates/blaze-hex/src/lib.rs " },
    { "crates/blaze-semver/src/lib.rs", "--workspace crates/blaze-bootstrap --workspace-pkg blaze-semver " },
    { "crates/blaze-queue/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs --extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs --extern blaze_spin=crates/blaze-spin/src/lib.rs " },
    /* Wave K: +10 MORE COMPLETE unmodified real Blaze crates -> strict ISO C99 .o (39/39 total + blaze_sys PAL = 40!)
     * `blaze-machine`, `blaze-regex`, `blaze-reclaim`, `blaze-trace`, `blaze-roots`, `blaze-meter`,
     * `blaze-text` (55.7K C99 lines + comptime 128-bit Ryu POW5/POW5_INV tables), `blaze-units`,
     * `blaze-tar` (66.6K C99 lines), and `blaze-cond` (77.0K C99 lines BDD/cfg solver)! */
    { "crates/blaze-machine/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs " },
    { "crates/blaze-regex/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs --extern blaze_hex=crates/blaze-hex/src/lib.rs " },
    { "crates/blaze-reclaim/src/lib.rs", "" },
    { "crates/blaze-trace/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs " },
    { "crates/blaze-roots/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs --extern blaze_blake3=crates/blaze-blake3/src/lib.rs --extern blaze_glob=crates/blaze-glob/src/lib.rs " },
    { "crates/blaze-meter/src/lib.rs", "--extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs " },
    { "crates/blaze-text/src/lib.rs", "--workspace crates/blaze-bootstrap --workspace-pkg blaze-text " },
    { "crates/blaze-units/src/lib.rs", "--extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs --extern blaze_hex=crates/blaze-hex/src/lib.rs --extern blaze_text=crates/blaze-text/src/lib.rs " },
    { "crates/blaze-tar/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs " },
    { "crates/blaze-cond/src/lib.rs", "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs --extern blaze_int=crates/blaze-int/src/lib.rs --extern blaze_memchr=crates/blaze-memchr/src/lib.rs --extern blaze_own=crates/blaze-own/src/lib.rs --extern blaze_blake3=crates/blaze-blake3/src/lib.rs " }
};

static bool read_file_bytes(const char *path, char *buf, size_t cap, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    size_t n;
    if (f == NULL) {
        return false;
    }
    n = fread(buf, 1u, cap - 1u, f);
    if (fgetc(f) != EOF || ferror(f) != 0) {
        (void)fclose(f);
        return false;
    }
    (void)fclose(f);
#ifdef _WIN32
    /* Only captured stdout is text. Keep C99 determinism checks byte-exact. */
    {
        size_t src, dst = 0u;
        for (src = 0u; src < n; src += 1u) {
            if (buf[src] == '\r' && src + 1u < n && buf[src + 1u] == '\n') { continue; }
            buf[dst++] = buf[src];
        }
        n = dst;
    }
#endif
    buf[n] = '\0';
    *out_len = n;
    return true;
}

static bool files_equal(const char *path_a, const char *path_b) {
    FILE *fa = fopen(path_a, "rb");
    FILE *fb = fopen(path_b, "rb");
    uint8_t ba[4096];
    uint8_t bb[4096];
    bool eq = true;

    if (fa == NULL || fb == NULL) {
        if (fa != NULL) { (void)fclose(fa); }
        if (fb != NULL) { (void)fclose(fb); }
        return false;
    }

    for (;;) {
        size_t na = fread(ba, 1u, sizeof(ba), fa);
        size_t nb = fread(bb, 1u, sizeof(bb), fb);
        if (na != nb) {
            eq = false;
            break;
        }
        if (na == 0u) {
            eq = ferror(fa) == 0 && ferror(fb) == 0;
            break;
        }
        if (memcmp(ba, bb, na) != 0) {
            eq = false;
            break;
        }
    }

    (void)fclose(fa);
    (void)fclose(fb);
    return eq;
}

#ifdef _WIN32
/* Bootstrap compiles this runner with the same compiler as the test programs.
 * Mirror its stack reserve and the Windows bridge's import libraries. */
#if defined(_MSC_VER)
#define LINK_FLAGS " -Wl,/STACK:67108864 -Wl,/DEFAULTLIB:bcrypt.lib -Wl,/DEFAULTLIB:synchronization.lib"
#else
#define LINK_FLAGS " -Wl,--stack,67108864 -lbcrypt -lsynchronization"
#endif
#define CASE_SUFFIX ".exe"
/* Expose the CRT declaration of rand_s for 29_emit_c99_ffi_unit_match. */
#define CASE_CFLAGS " -D_CRT_RAND_S"
#define HARNESS_SUFFIX ".exe"
#define PATH_ARG(text) "\"" text "\""
static char temp_dir[MAX_PATH];

/* Reserve a fresh directory, never reuse files left by a previous run. */
static bool make_temp_dir(unsigned long pid) {
    unsigned long attempt;
#ifdef MB_TEST_TEMP_DIR
    const char *base = MB_TEST_TEMP_DIR;
#else
    char base[MAX_PATH];
    DWORD len = GetTempPathA(MAX_PATH, base);
    if (len == 0u || len >= MAX_PATH) { return false; }
#endif
    if (!base[0] || strchr(base, '"') != NULL) { return false; }
    for (attempt = 0u; attempt < 64u; attempt += 1u) {
        int n = snprintf(temp_dir, sizeof(temp_dir), "%s%smblaze_verify_%lu_%lu",
                         base, base[strlen(base) - 1u] == '\\' ? "" : "\\", pid, attempt);
        if (n < 0 || (size_t)n >= sizeof(temp_dir)) { return false; }
        if (CreateDirectoryA(temp_dir, NULL)) { return true; }
        if (GetLastError() != ERROR_ALREADY_EXISTS) { return false; }
    }
    return false;
}

/* No command interpreter. All variable paths are quoted, with embedded quotes
 * rejected at input. extra_cflags is a compiler argument list, never a shell
 * fragment. Keep the full process exit code, including Windows exceptions. */
static bool spawn_cmd(char *cmd, const char *capture) {
    STARTUPINFOA si = {0};
    PROCESS_INFORMATION process;
    HANDLE output = INVALID_HANDLE_VALUE;
    DWORD status;
    BOOL started;
    bool ok;
    si.cb = sizeof(si);
    if (capture != NULL) {
        SECURITY_ATTRIBUTES sa = {sizeof(sa), NULL, TRUE};
        output = CreateFileA(capture, GENERIC_WRITE, 0, &sa, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
        if (output == INVALID_HANDLE_VALUE) { return false; }
        si.dwFlags = STARTF_USESTDHANDLES;
        si.hStdInput = GetStdHandle(STD_INPUT_HANDLE);
        si.hStdOutput = output;
        si.hStdError = GetStdHandle(STD_ERROR_HANDLE);
    }
    started = CreateProcessA(NULL, cmd, NULL, NULL, TRUE, 0, NULL, NULL, &si, &process);
    if (output != INVALID_HANDLE_VALUE) { (void)CloseHandle(output); }
    if (!started) { return false; }
    (void)CloseHandle(process.hThread);
    ok = WaitForSingleObject(process.hProcess, INFINITE) == WAIT_OBJECT_0 &&
         GetExitCodeProcess(process.hProcess, &status) && status == 0u;
    (void)CloseHandle(process.hProcess);
    return ok;
}

static bool run_cmd(char *cmd) {
    return spawn_cmd(cmd, NULL);
}
#else
#define LINK_FLAGS ""
#define CASE_SUFFIX ".bin"
#define CASE_CFLAGS ""
#define HARNESS_SUFFIX ""
#define PATH_ARG(text) text
static const char temp_dir[] = MB_TEST_TEMP_DIR;

static bool run_cmd(const char *cmd) {
    int rc = system(cmd);
    return rc == 0;
}
#endif

static bool run_program(const char *bin, const char *capture) {
    char cmd[4096];
#ifdef _WIN32
    int n = snprintf(cmd, sizeof(cmd), PATH_ARG("%s"), bin);
    return n >= 0 && (size_t)n < sizeof(cmd) && spawn_cmd(cmd, capture);
#else
    int n = snprintf(cmd, sizeof(cmd), "%s%s%s", bin, capture ? " > " : "", capture ? capture : "");
    return n >= 0 && (size_t)n < sizeof(cmd) && run_cmd(cmd);
#endif
}

static bool run_case(
    const char *mblaze_bin,
    const char *mblaze_dir,
    const char *cc_bin,
    const char *extra_cflags,
    unsigned long run_pid,
    size_t idx,
    const Stage0Case *tc
) {
    char cmd[4096];
    char c_path[256];
    char c_path_b[256];
    char bin_path[256];
    char out_path[256];
    char actual[4096];
    size_t actual_len = 0u;
    size_t exp_len = strlen(tc->expected_stdout);
    int n;

    n = snprintf(c_path, sizeof(c_path), "%s/mblaze_s0_%lu_%lu.c", temp_dir, run_pid, (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(c_path)) { return false; }

    n = snprintf(c_path_b, sizeof(c_path_b), "%s/mblaze_s0_%lu_%lu_b.c", temp_dir, run_pid, (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(c_path_b)) { return false; }

    n = snprintf(bin_path, sizeof(bin_path), "%s/mblaze_s0_%lu_%lu" CASE_SUFFIX, temp_dir, run_pid, (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(bin_path)) { return false; }

    n = snprintf(out_path, sizeof(out_path), "%s/mblaze_s0_%lu_%lu.out", temp_dir, run_pid, (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(out_path)) { return false; }

    char ext_flags[2048];
    if (tc->extern_mode == 1) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern " PATH_ARG("ext_fmt_core=%s/tests/ext_fmt_core.rs") " "
                     "--extern blaze_align=crates/blaze-mem/src/align.rs "
                     "--extern blaze_xxh=crates/blaze-own/src/xxhash.rs ",
                     mblaze_dir);
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else if (tc->extern_mode == 2) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern edition=crates/edition/src/lib.rs "
                     "--extern blaze_phf=crates/blaze-phf/src/lib.rs "
                     "--extern blaze_int=crates/blaze-int/src/lib.rs "
                     "--extern blaze_unicode=crates/blaze-unicode/src/lib.rs "
                     "--extern rustc_lexer=crates/rustc_lexer/src/lib.rs ");
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else if (tc->extern_mode == 3) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern blaze_rng=crates/blaze-rng/src/lib.rs "
                     "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                     "--extern blaze_own=crates/blaze-own/src/lib.rs "
                     "--extern blaze_leb128=crates/blaze-leb128/src/lib.rs "
                     "--extern blaze_int=crates/blaze-int/src/lib.rs "
                     "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                     "--extern blaze_bitflags=crates/blaze-bitflags/src/lib.rs "
                     "--extern blaze_sha256=crates/blaze-sha256/src/lib.rs ");
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else if (tc->extern_mode == 4) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern blaze_int=crates/blaze-int/src/lib.rs "
                     "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs "
                     "--extern blaze_sha1=crates/blaze-sha1/src/lib.rs "
                     "--extern blaze_sfi_verify=crates/blaze-sfi-verify/src/lib.rs "
                     "--extern blaze_text_size=crates/blaze-text-size/src/lib.rs "
                     "--extern blaze_sniff=crates/blaze-sniff/src/lib.rs ");
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else if (tc->extern_mode == 5) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                     "--extern blaze_int=crates/blaze-int/src/lib.rs "
                     "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                     "--extern blaze_own=crates/blaze-own/src/lib.rs "
                     "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                     "--extern blaze_base64=crates/blaze-base64/src/lib.rs "
                     "--extern blaze_zstd=crates/blaze-zstd/src/lib.rs "
                     "--extern blaze_leb128=crates/blaze-leb128/src/lib.rs "
                     "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs ");
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else if (tc->extern_mode == 6) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                     "--extern blaze_int=crates/blaze-int/src/lib.rs "
                     "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                     "--extern blaze_own=crates/blaze-own/src/lib.rs "
                     "--extern blaze_deflate=crates/blaze-deflate/src/lib.rs "
                     "--extern blaze_glob=crates/blaze-glob/src/lib.rs "
                     "--extern blaze_radix=crates/blaze-radix/src/lib.rs ");
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else if (tc->extern_mode == 7) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                     "--extern blaze_int=crates/blaze-int/src/lib.rs "
                     "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                     "--extern blaze_own=crates/blaze-own/src/lib.rs "
                     "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                     "--extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs "
                     "--extern blaze_paths=crates/blaze-paths/src/lib.rs "
                     "--extern blaze_spin=crates/blaze-spin/src/lib.rs "
                     "--extern blaze_data=crates/blaze-data/src/lib.rs "
                     "--extern blaze_semver=crates/blaze-semver/src/lib.rs "
                     "--extern blaze_queue=crates/blaze-queue/src/lib.rs ");
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else if (tc->extern_mode == 8) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs "
                     "--extern blaze_int=crates/blaze-int/src/lib.rs "
                     "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                     "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                     "--extern blaze_own=crates/blaze-own/src/lib.rs "
                     "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                     "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs "
                     "--extern blaze_text=crates/blaze-text/src/lib.rs "
                     "--extern blaze_units=crates/blaze-units/src/lib.rs "
                     "--extern blaze_sha256=crates/blaze-sha256/src/lib.rs "
                     "--extern blaze_tar=crates/blaze-tar/src/lib.rs "
                     "--extern blaze_cond=crates/blaze-cond/src/lib.rs ");
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else if (tc->extern_mode == 9) {
        n = snprintf(ext_flags, sizeof(ext_flags),
                     "--extern blaze_sys=tools/mblaze/runtime/blaze_sys_c99.rs "
                     "--extern blaze_int=crates/blaze-int/src/lib.rs "
                     "--extern blaze_fixed=crates/blaze-fixed/src/lib.rs "
                     "--extern blaze_memchr=crates/blaze-memchr/src/lib.rs "
                     "--extern blaze_own=crates/blaze-own/src/lib.rs "
                     "--extern blaze_hex=crates/blaze-hex/src/lib.rs "
                     "--extern blaze_blake3=crates/blaze-blake3/src/lib.rs "
                     "--extern blaze_spin=crates/blaze-spin/src/lib.rs "
                     "--extern blaze_glob=crates/blaze-glob/src/lib.rs "
                     "--extern blaze_regex=crates/blaze-regex/src/lib.rs "
                     "--extern blaze_roots=crates/blaze-roots/src/lib.rs "
                     "--extern blaze_meter=crates/blaze-meter/src/lib.rs "
                     "--extern blaze_reclaim=crates/blaze-reclaim/src/lib.rs "
                     "--extern blaze_trace=crates/blaze-trace/src/lib.rs "
                     "--extern blaze_machine=crates/blaze-machine/src/lib.rs ");
        if (n < 0 || (size_t)n >= sizeof(ext_flags)) { return false; }
    } else {
        ext_flags[0] = '\0';
    }

    /* 1. Verify --check mode */
    n = snprintf(cmd, sizeof(cmd), PATH_ARG("%s") " --check %s" PATH_ARG("%s/%s"), mblaze_bin, ext_flags, mblaze_dir, tc->rel_path);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: mblaze --check failed\n", tc->name);
        return false;
    }

    /* 2. Transpile twice & verify byte-for-byte determinism (DDC precondition) */
    n = snprintf(cmd, sizeof(cmd), PATH_ARG("%s") " %s" PATH_ARG("%s/%s") " -o " PATH_ARG("%s"),
                 mblaze_bin, ext_flags, mblaze_dir, tc->rel_path, c_path);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: mblaze transpile run 1 failed\n", tc->name);
        (void)remove(c_path);
        return false;
    }
    n = snprintf(cmd, sizeof(cmd), PATH_ARG("%s") " %s" PATH_ARG("%s/%s") " -o " PATH_ARG("%s"),
                 mblaze_bin, ext_flags, mblaze_dir, tc->rel_path, c_path_b);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: mblaze transpile run 2 failed\n", tc->name);
        (void)remove(c_path);
        (void)remove(c_path_b);
        return false;
    }
    if (!files_equal(c_path, c_path_b)) {
        (void)fprintf(stderr, "FAIL [%s]: non-deterministic C99 output across repeated runs\n", tc->name);
        (void)remove(c_path);
        (void)remove(c_path_b);
        return false;
    }
    (void)remove(c_path_b);

    /* 3. Compile emitted C99 with strict ISO C99 warnings as errors */
    const char *bridge = "";
#ifdef _WIN32
    /* blaze-spin calls the Windows scheduler through the bootstrap PAL. */
    char bridge_path[1024];
    if (tc->extern_mode == 7) {
        n = snprintf(bridge_path, sizeof(bridge_path), PATH_ARG("%s/runtime/mblaze_sys_bridge.c"), mblaze_dir);
        if (n < 0 || (size_t)n >= sizeof(bridge_path)) {
            (void)fprintf(stderr, "FAIL [%s]: Windows bridge path too long\n", tc->name);
            (void)remove(c_path);
            return false;
        }
        bridge = bridge_path;
    }
#endif
    n = snprintf(
        cmd,
        sizeof(cmd),
        PATH_ARG("%s") " -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion %s "
        PATH_ARG("-I%s/runtime") CASE_CFLAGS " " PATH_ARG("%s") " %s" LINK_FLAGS " -o " PATH_ARG("%s"),
        cc_bin,
        extra_cflags,
        mblaze_dir,
        c_path,
        bridge,
        bin_path
    );
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [%s]: C99 compilation failed\n", tc->name);
        (void)remove(c_path);
        (void)remove(bin_path);
        return false;
    }

    /* 4. Execute and capture stdout */
    if (!run_program(bin_path, out_path)) {
        (void)fprintf(stderr, "FAIL [%s]: execution failed\n", tc->name);
        (void)remove(c_path);
        (void)remove(bin_path);
        (void)remove(out_path);
        return false;
    }

    /* 5. Compare stdout byte-for-byte */
    if (!read_file_bytes(out_path, actual, sizeof(actual), &actual_len)) {
        (void)fprintf(stderr, "FAIL [%s]: unable to read captured stdout\n", tc->name);
        (void)remove(c_path);
        (void)remove(bin_path);
        (void)remove(out_path);
        return false;
    }

    (void)remove(c_path);
    (void)remove(bin_path);
    (void)remove(out_path);

    if (actual_len != exp_len || (exp_len > 0u && memcmp(actual, tc->expected_stdout, exp_len) != 0)) {
        (void)fprintf(stderr, "FAIL [%s]: stdout mismatch\nexpected:\n%sactual:\n%s",
                      tc->name, tc->expected_stdout, actual);
        return false;
    }

    (void)printf("PASS [%s] (deterministic C99)\n", tc->name);
    return true;
}

static bool run_rung1_leaf(
    const char *mblaze_bin,
    const char *mblaze_dir,
    const char *cc_bin,
    const char *extra_cflags,
    unsigned long run_pid,
    size_t idx,
    const RealLeafTarget *leaf
) {
    char cmd[2048];
    char c_a[256];
    char c_b[256];
    char o_path[256];
    FILE *probe = fopen(leaf->path, "rb");
    int n;

    if (probe == NULL) {
        (void)fprintf(stderr, "FAIL [rung1]: missing real Blaze target %s\n", leaf->path);
        return false;
    }
    (void)fclose(probe);

    n = snprintf(c_a, sizeof(c_a), "%s/mblaze_r1_%lu_leaf_%lu.c", temp_dir, run_pid, (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(c_a)) { return false; }
    n = snprintf(c_b, sizeof(c_b), "%s/mblaze_r1_%lu_leaf_%lu_b.c", temp_dir, run_pid, (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(c_b)) { return false; }
    n = snprintf(o_path, sizeof(o_path), "%s/mblaze_r1_%lu_leaf_%lu.o", temp_dir, run_pid, (unsigned long)idx);
    if (n < 0 || (size_t)n >= sizeof(o_path)) { return false; }

    n = snprintf(cmd, sizeof(cmd), PATH_ARG("%s") " --lib %s%s -o " PATH_ARG("%s"),
                 mblaze_bin, leaf->extra_flags, leaf->path, c_a);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [rung1:%s]: transpile run 1 failed\n", leaf->path);
        (void)remove(c_a);
        return false;
    }
    n = snprintf(cmd, sizeof(cmd), PATH_ARG("%s") " --lib %s%s -o " PATH_ARG("%s"),
                 mblaze_bin, leaf->extra_flags, leaf->path, c_b);
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [rung1:%s]: transpile run 2 failed\n", leaf->path);
        (void)remove(c_a);
        (void)remove(c_b);
        return false;
    }
    if (!files_equal(c_a, c_b)) {
        (void)fprintf(stderr, "FAIL [rung1:%s]: non-deterministic C99 output\n", leaf->path);
        (void)remove(c_a);
        (void)remove(c_b);
        return false;
    }
    (void)remove(c_b);

    n = snprintf(
        cmd,
        sizeof(cmd),
        PATH_ARG("%s") " -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion %s "
        PATH_ARG("-I%s/runtime") " -c " PATH_ARG("%s") " -o " PATH_ARG("%s"),
        cc_bin,
        extra_cflags,
        mblaze_dir,
        c_a,
        o_path
    );
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd)) {
        (void)fprintf(stderr, "FAIL [rung1:%s]: strict C99 compile failed\n", leaf->path);
        (void)remove(c_a);
        (void)remove(o_path);
        return false;
    }
    (void)remove(c_a);
    (void)printf("PASS [rung1:%s] (deterministic C99 .o)\n", leaf->path);
    return true;
}

static bool run_rung1_harness(
    const char *mblaze_dir,
    const char *cc_bin,
    const char *extra_cflags,
    unsigned long run_pid
) {
    char cmd[4096];
    char harness_path[256];
    int n;

    n = snprintf(harness_path, sizeof(harness_path), "%s/mblaze_r1_%lu_harness" HARNESS_SUFFIX, temp_dir, run_pid);
    if (n < 0 || (size_t)n >= sizeof(harness_path)) {
        return false;
    }

    /* Link & run harness_rung1.c against align.o (0), racy.o (1), disjoint_ranges.o (3), xxhash.o (4), line_break.o (15) */
    n = snprintf(
        cmd,
        sizeof(cmd),
        PATH_ARG("%s") " -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion %s "
        PATH_ARG("-I%s/runtime") " " PATH_ARG("%s/tests/harness_rung1.c") " "
        PATH_ARG("%s/mblaze_r1_%lu_leaf_0.o") " " PATH_ARG("%s/mblaze_r1_%lu_leaf_1.o") " "
        PATH_ARG("%s/mblaze_r1_%lu_leaf_3.o") " " PATH_ARG("%s/mblaze_r1_%lu_leaf_4.o") " "
        PATH_ARG("%s/mblaze_r1_%lu_leaf_15.o") LINK_FLAGS " -o " PATH_ARG("%s"),
        cc_bin,
        extra_cflags,
        mblaze_dir,
        mblaze_dir,
        temp_dir, run_pid,
        temp_dir, run_pid,
        temp_dir, run_pid,
        temp_dir, run_pid,
        temp_dir, run_pid,
        harness_path
    );
    if (n < 0 || (size_t)n >= sizeof(cmd) || !run_cmd(cmd) || !run_program(harness_path, NULL)) {
        (void)fprintf(stderr, "FAIL [rung1:harness]: real-crate harness link/run failed\n");
        (void)remove(harness_path);
        return false;
    }
    (void)remove(harness_path);
    (void)printf("PASS [rung1:harness] (align + racy + disjoint_ranges + xxhash64 + parser/line_break)\n");
    return true;
}

static void cleanup_rung1_artifacts(unsigned long run_pid, size_t leaf_count) {
    size_t i;
    char path[256];
    int n;

    for (i = 0u; i < leaf_count; i += 1u) {
        n = snprintf(path, sizeof(path), "%s/mblaze_r1_%lu_leaf_%lu.o", temp_dir, run_pid, (unsigned long)i);
        if (n >= 0 && (size_t)n < sizeof(path)) {
            (void)remove(path);
        }
    }
    n = snprintf(path, sizeof(path), "%s/mblaze_r1_%lu_harness" HARNESS_SUFFIX, temp_dir, run_pid);
    if (n >= 0 && (size_t)n < sizeof(path)) {
        (void)remove(path);
    }
}

#ifndef _WIN32
typedef enum VerifyTaskKind {
    TASK_STAGE0_CASE = 0,
    TASK_RUNG1_LEAF = 1
} VerifyTaskKind;

typedef struct VerifyTask {
    VerifyTaskKind kind;
    size_t idx;
    bool ok;
    bool completed;
    bool spawn_failed;
    bool signaled;
    int exit_code;
    int sig_num;
    char log_path[256];
} VerifyTask;

typedef struct ActiveWorker {
    pid_t pid;
    size_t task_idx;
} ActiveWorker;
#endif

static size_t default_jobs(void) {
#if !defined(_WIN32) && defined(_SC_NPROCESSORS_ONLN)
    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    if (ncpu < 1L) {
        return 1u;
    }
    if (ncpu > 16L) {
        return 16u;
    }
    return (size_t)ncpu;
#else
    return 1u;
#endif
}

static bool parse_jobs_arg(const char *s, size_t *out_jobs) {
    char *end = NULL;
    long val;

    if (s == NULL || s[0] < '0' || s[0] > '9') {
        return false;
    }
    errno = 0;
    val = strtol(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0' || val < 1L || val > 64L) {
        return false;
    }
    *out_jobs = (size_t)val;
    return true;
}

#ifndef _WIN32
static bool replay_log_file(const char *path, FILE *dest, bool *had_bytes) {
    FILE *f = fopen(path, "rb");
    char buf[4096];
    size_t n;

    *had_bytes = false;
    if (f == NULL) {
        return false;
    }
    for (;;) {
        n = fread(buf, 1u, sizeof(buf), f);
        if (n > 0u) {
            *had_bytes = true;
            (void)fwrite(buf, 1u, n, dest);
        }
        if (n < sizeof(buf)) {
            break;
        }
    }
    (void)fclose(f);
    return true;
}

static bool run_parallel_suite(
    const char *mblaze_bin,
    const char *mblaze_dir,
    const char *cc_bin,
    const char *extra_cflags,
    unsigned long run_pid,
    size_t jobs,
    size_t *out_passed,
    bool *out_rung1_ok
) {
    size_t case_count = sizeof(CASES) / sizeof(CASES[0]);
    size_t leaf_count = sizeof(RUNG1_REAL_LEAVES) / sizeof(RUNG1_REAL_LEAVES[0]);
    size_t total_tasks = case_count + leaf_count;
    size_t effective_jobs = (jobs > total_tasks) ? total_tasks : jobs;
    VerifyTask *tasks = NULL;
    size_t *dispatch_order = NULL;
    ActiveWorker *active = NULL;
    size_t i;
    size_t dpos = 0u;
    size_t next_dispatch = 0u;
    size_t active_count = 0u;
    size_t passed = 0u;
    bool all_leaves_ok = true;
    bool rung1_ok = false;
    int mode;

    tasks = (VerifyTask *)calloc(total_tasks, sizeof(VerifyTask));
    dispatch_order = (size_t *)calloc(total_tasks, sizeof(size_t));
    active = (ActiveWorker *)calloc(effective_jobs, sizeof(ActiveWorker));
    if (tasks == NULL || dispatch_order == NULL || active == NULL) {
        (void)fprintf(stderr, "FAIL [verify_stage0]: out of memory allocating worker pool\n");
        free(tasks);
        free(dispatch_order);
        free(active);
        *out_passed = 0u;
        *out_rung1_ok = false;
        return false;
    }

    for (i = 0u; i < case_count; i += 1u) {
        tasks[i].kind = TASK_STAGE0_CASE;
        tasks[i].idx = i;
    }
    for (i = 0u; i < leaf_count; i += 1u) {
        tasks[case_count + i].kind = TASK_RUNG1_LEAF;
        tasks[case_count + i].idx = i;
    }
    for (i = 0u; i < effective_jobs; i += 1u) {
        active[i].pid = -1;
        active[i].task_idx = 0u;
    }

    /* LPT heaviest-first dispatch: multi-crate live tests & big Wave H..K crates first, tiny tests last. */
    {
        int max_mode = 0;
        for (i = 0u; i < case_count; i += 1u) {
            if (CASES[i].extern_mode > max_mode) {
                max_mode = CASES[i].extern_mode;
            }
        }
        for (mode = max_mode; mode >= 1; mode -= 1) {
            for (i = 0u; i < case_count; i += 1u) {
                if (CASES[i].extern_mode == mode) {
                    dispatch_order[dpos++] = i;
                }
            }
        }
    }
    for (i = leaf_count; i > 0u; i -= 1u) {
        dispatch_order[dpos++] = case_count + (i - 1u);
    }
    for (i = case_count; i > 0u; i -= 1u) {
        if (CASES[i - 1u].extern_mode <= 0) {
            dispatch_order[dpos++] = i - 1u;
        }
    }
    if (dpos != total_tasks) {
        (void)fprintf(stderr, "FAIL [verify_stage0]: internal dispatch mismatch (%lu != %lu)\n",
                      (unsigned long)dpos, (unsigned long)total_tasks);
        free(tasks);
        free(dispatch_order);
        free(active);
        *out_passed = 0u;
        *out_rung1_ok = false;
        return false;
    }

    while (next_dispatch < dpos || active_count > 0u) {
        while (active_count < effective_jobs && next_dispatch < dpos) {
            size_t t_idx = dispatch_order[next_dispatch];
            VerifyTask *t = &tasks[t_idx];
            int n;
            pid_t pid;

            next_dispatch += 1u;
            n = snprintf(t->log_path, sizeof(t->log_path), MB_TEST_TEMP_DIR "/mblaze_v_%lu_log_%lu.txt",
                         run_pid, (unsigned long)t_idx);
            if (n < 0 || (size_t)n >= sizeof(t->log_path)) {
                t->spawn_failed = true;
                t->completed = true;
                t->ok = false;
                t->exit_code = ENAMETOOLONG;
                continue;
            }

            (void)fflush(stdout);
            (void)fflush(stderr);
            pid = fork();
            if (pid == 0) {
                int fd = open(t->log_path, O_CREAT | O_WRONLY | O_TRUNC, (mode_t)0600);
                bool ok = false;
                if (fd < 0) {
                    _exit(126);
                }
                if (dup2(fd, STDOUT_FILENO) < 0 || dup2(fd, STDERR_FILENO) < 0) {
                    (void)close(fd);
                    _exit(126);
                }
                (void)close(fd);

                if (t->kind == TASK_STAGE0_CASE) {
                    ok = run_case(mblaze_bin, mblaze_dir, cc_bin, extra_cflags,
                                  run_pid, t->idx, &CASES[t->idx]);
                } else {
                    ok = run_rung1_leaf(mblaze_bin, mblaze_dir, cc_bin, extra_cflags,
                                        run_pid, t->idx, &RUNG1_REAL_LEAVES[t->idx]);
                }
                (void)fflush(stdout);
                (void)fflush(stderr);
                _exit(ok ? 0 : 1);
            } else if (pid < 0) {
                t->spawn_failed = true;
                t->completed = true;
                t->ok = false;
                t->exit_code = errno;
            } else {
                size_t s;
                for (s = 0u; s < effective_jobs; s += 1u) {
                    if (active[s].pid == -1) {
                        active[s].pid = pid;
                        active[s].task_idx = t_idx;
                        active_count += 1u;
                        break;
                    }
                }
            }
        }

        if (active_count > 0u) {
            int status = 0;
            pid_t done;
            size_t s;
            do {
                done = waitpid(-1, &status, 0);
            } while (done < 0 && errno == EINTR);

            if (done < 0) {
                (void)fprintf(stderr, "FAIL [verify_stage0]: waitpid failed (errno=%d)\n", errno);
                for (s = 0u; s < effective_jobs; s += 1u) {
                    if (active[s].pid != -1) {
                        VerifyTask *t = &tasks[active[s].task_idx];
                        t->completed = true;
                        t->ok = false;
                        t->exit_code = -1;
                        active[s].pid = -1;
                    }
                }
                active_count = 0u;
                break;
            }

            for (s = 0u; s < effective_jobs; s += 1u) {
                if (active[s].pid == done) {
                    VerifyTask *t = &tasks[active[s].task_idx];
                    t->completed = true;
                    if (WIFEXITED(status)) {
                        t->exit_code = WEXITSTATUS(status);
                        t->ok = (t->exit_code == 0);
                    } else if (WIFSIGNALED(status)) {
                        t->signaled = true;
                        t->sig_num = WTERMSIG(status);
                        t->ok = false;
                    } else {
                        t->ok = false;
                        t->exit_code = -1;
                    }
                    active[s].pid = -1;
                    active_count -= 1u;
                    break;
                }
            }
        }
    }

    /* Deterministic canonical output replay: Stage-0 cases 0..N-1, then Rung-1 leaves 0..M-1. */
    for (i = 0u; i < case_count; i += 1u) {
        VerifyTask *t = &tasks[i];
        bool had_bytes = false;
        if (t->log_path[0] != '\0') {
            (void)replay_log_file(t->log_path, t->ok ? stdout : stderr, &had_bytes);
            (void)remove(t->log_path);
        }
        if (t->ok) {
            passed += 1u;
        } else if (t->spawn_failed) {
            (void)fprintf(stderr, "FAIL [%s]: fork() failed (errno=%d)\n", CASES[i].name, t->exit_code);
        } else if (t->signaled) {
            (void)fprintf(stderr, "FAIL [%s]: worker terminated by signal %d\n", CASES[i].name, t->sig_num);
        } else if (!had_bytes) {
            (void)fprintf(stderr, "FAIL [%s]: worker exited with status %d\n", CASES[i].name, t->exit_code);
        }
    }

    for (i = 0u; i < leaf_count; i += 1u) {
        VerifyTask *t = &tasks[case_count + i];
        bool had_bytes = false;
        if (t->log_path[0] != '\0') {
            (void)replay_log_file(t->log_path, t->ok ? stdout : stderr, &had_bytes);
            (void)remove(t->log_path);
        }
        if (!t->ok) {
            all_leaves_ok = false;
            if (t->spawn_failed) {
                (void)fprintf(stderr, "FAIL [rung1:%s]: fork() failed (errno=%d)\n",
                              RUNG1_REAL_LEAVES[i].path, t->exit_code);
            } else if (t->signaled) {
                (void)fprintf(stderr, "FAIL [rung1:%s]: worker terminated by signal %d\n",
                              RUNG1_REAL_LEAVES[i].path, t->sig_num);
            } else if (!had_bytes) {
                (void)fprintf(stderr, "FAIL [rung1:%s]: worker exited with status %d\n",
                              RUNG1_REAL_LEAVES[i].path, t->exit_code);
            }
        }
    }

    free(tasks);
    free(dispatch_order);
    free(active);

    if (all_leaves_ok) {
        rung1_ok = run_rung1_harness(mblaze_dir, cc_bin, extra_cflags, run_pid);
    }
    cleanup_rung1_artifacts(run_pid, leaf_count);

    *out_passed = passed;
    *out_rung1_ok = rung1_ok;
    return true;
}

#endif

static void print_ladder_summary(size_t passed, size_t total, bool rung1_ok) {
    (void)printf("\n--- mblaze 2-Stage Bootstrap Ladder ---\n");
    (void)printf("  Rung 0  mblaze Stage-0 + M2 + M3 + Wave D..K (%lu/%lu tests, DDC-deterministic): %s\n",
                 (unsigned long)passed, (unsigned long)total,
                 (passed == total) ? "VERIFIED" : "FAILED");
    (void)printf("  Rung 1  %lu C99 object targets and five-module runtime harness: %s\n",
                 (unsigned long)(sizeof(RUNG1_REAL_LEAVES) / sizeof(RUNG1_REAL_LEAVES[0])),
                 rung1_ok ? "VERIFIED" : "FAILED");
    (void)puts("  Stage-1 live execution and Stage-2/3 fixpoint are separate checks.");
}

int main(int argc, char **argv) {
#ifdef _WIN32
    const char *mblaze_bin = "mblaze.exe";
    unsigned long run_pid = GetCurrentProcessId();
#else
    const char *mblaze_bin = "/tmp/mblaze";
    unsigned long run_pid = (unsigned long)getpid();
#endif
    const char *mblaze_dir = "tools/mblaze";
    const char *cc_bin = "cc";
    const char *extra_cflags = "";
    bool show_ladder = false;
    bool rung1_ok = false;
    int pos_idx = 0;
    int ai;
    size_t count = sizeof(CASES) / sizeof(CASES[0]);
    size_t leaf_count = sizeof(RUNG1_REAL_LEAVES) / sizeof(RUNG1_REAL_LEAVES[0]);
    size_t jobs = default_jobs();
    size_t passed = 0u;

    for (ai = 1; ai < argc; ai += 1) {
        if (strcmp(argv[ai], "--ladder") == 0) {
            show_ladder = true;
            continue;
        }
        if (strcmp(argv[ai], "--jobs") == 0) {
            if (ai + 1 >= argc || !parse_jobs_arg(argv[ai + 1], &jobs)) {
                (void)fprintf(stderr, "FAIL [verify_stage0]: invalid --jobs value (expected 1..64)\n");
                return 1;
            }
            ai += 1;
            continue;
        }
        if (strncmp(argv[ai], "--jobs=", 7u) == 0) {
            if (!parse_jobs_arg(argv[ai] + 7, &jobs)) {
                (void)fprintf(stderr, "FAIL [verify_stage0]: invalid --jobs value (expected 1..64)\n");
                return 1;
            }
            continue;
        }
        if (pos_idx == 0) { mblaze_bin = argv[ai]; }
        else if (pos_idx == 1) { mblaze_dir = argv[ai]; }
        else if (pos_idx == 2) { cc_bin = argv[ai]; }
        else if (pos_idx == 3) { extra_cflags = argv[ai]; }
        pos_idx += 1;
    }

#ifdef _WIN32
    if (strchr(mblaze_bin, '"') || strchr(mblaze_dir, '"') || strchr(cc_bin, '"')) {
        (void)fprintf(stderr, "FAIL [verify_stage0]: invalid quote in path\n");
        return 1;
    }
    if (!make_temp_dir(run_pid)) {
        (void)fprintf(stderr, "FAIL [verify_stage0]: cannot create temporary directory\n");
        return 1;
    }
    /* Accept the driver's job budget. The fork-based worker pool is POSIX only. */
    jobs = 1u;
#endif
    if (jobs <= 1u) {
        size_t i;
        bool all_leaves_ok = true;
        for (i = 0u; i < count; i += 1u) {
            if (run_case(mblaze_bin, mblaze_dir, cc_bin, extra_cflags, run_pid, i, &CASES[i])) {
                passed += 1u;
            }
        }
        for (i = 0u; i < leaf_count; i += 1u) {
            if (!run_rung1_leaf(mblaze_bin, mblaze_dir, cc_bin, extra_cflags,
                                run_pid, i, &RUNG1_REAL_LEAVES[i])) {
                all_leaves_ok = false;
            }
        }
        if (all_leaves_ok) {
            rung1_ok = run_rung1_harness(mblaze_dir, cc_bin, extra_cflags, run_pid);
        }
        cleanup_rung1_artifacts(run_pid, leaf_count);
#ifndef _WIN32
    } else {
        (void)run_parallel_suite(mblaze_bin, mblaze_dir, cc_bin, extra_cflags,
                                 run_pid, jobs, &passed, &rung1_ok);
#endif
    }
#ifdef _WIN32
    if (!RemoveDirectoryA(temp_dir)) {
        (void)fprintf(stderr, "FAIL [verify_stage0]: cannot remove %s\n", temp_dir);
        return 1;
    }
#endif

    (void)printf("Stage-0 + Rung-1a mblaze verification: %lu/%lu tests passed, real-crate harness=%s\n",
                 (unsigned long)passed, (unsigned long)count, rung1_ok ? "PASS" : "FAIL");
    if (show_ladder) {
        print_ladder_summary(passed, count, rung1_ok);
    }
    return (passed == count && rung1_ok) ? 0 : 1;
}
