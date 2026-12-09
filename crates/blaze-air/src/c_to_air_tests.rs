use core::{fmt, ops::Range};

use blaze_own::testing::heap;
use blaze_sfi_verify::constants_gen::{
    AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_RET, AARCH64_SVC_BITS,
};
use blaze_sim::{Broken, Config, Planted, Tape};

use super::*;
use crate::interp::{AllocId, EvalMem, EvalOutcome, EvalReport, SimVal, UbKind, eval_stage_b, outcomes_equivalent};

const KERNELS: &[u8] = br#"
    int sum_arr(const int *p, int len) {
        if (len == 0 || p[0] == 0) {
            if (len == 0 && p) return 0;
        }
        int total = 0;
        for (int i = 0; i < len; ++i) {
            total += p[i] + *(p + i);
        }
        return total;
    }

    struct Pair { int a; int b; };

    int update_pair(struct Pair *p, int delta) {
        struct Pair pair = { p->a, p->b };
        int local[2] = { pair.b, delta };
        p->a = pair.a + local[1];
        p->b = local[0] - local[1];
        return p->a - p->b;
    }

    int twice(int x) { return x * 2; }
    int add_scaled(int x, int y) { return x + twice(y); }
    int compute(const int *p, int len, int scale) {
        long total = (long)sizeof(struct Pair);
        for (int i = 0; i < len; ++i) {
            total += (long)(scale ? add_scaled(p[i], scale) : p[i]);
        }
        return (int)total;
    }
"#;

fn function_index(unit: &CompiledCUnit<'_>, name: &str) -> usize {
    unit.funcs.iter().position(|func| func.name.as_str() == name).expect("fixture function")
}

fn eval(
    unit: &CompiledCUnit<'_>, index: usize, args: &[SimVal], mem: &mut EvalMem, alloc: Alloc<'_>,
) -> EvalReport {
    eval_stage_b(unit.funcs[index].func.view(), args, mem, &unit.callees_for(index), alloc)
}

fn run_scalar(unit: &CompiledCUnit<'_>, name: &str, args: &[SimVal], alloc: Alloc<'_>) -> EvalReport {
    let mut mem = LinearGuard::new(EvalMem::new(), |mem: EvalMem| mem.drop_with(alloc));
    eval(unit, function_index(unit, name), args, &mut mem, alloc)
}

fn c_int(value: i32) -> SimVal {
    SimVal::Scalar(u128::from(value as u32))
}

fn ptr(id: AllocId, element: usize) -> SimVal {
    SimVal::Ptr { alloc: id.0, offset: (element * 4) as i64 }
}

struct SliceInput<'a> {
    backing: &'a [i32],
    bounds: Range<usize>,
    scalars: &'a [SimVal],
}

fn run_slice<T>(
    unit: &CompiledCUnit<'_>, name: &str, input: SliceInput<'_>, alloc: Alloc<'_>,
    inspect: impl FnOnce(&[u8]) -> T,
) -> (EvalReport, T) {
    let mut mem = LinearGuard::new(EvalMem::new(), |mem: EvalMem| mem.drop_with(alloc));
    let buffer = AllocId(mem.alloc_i32_slice(input.backing, alloc));
    let base = ptr(buffer, input.bounds.start);
    let end = ptr(buffer, input.bounds.end);
    let index = function_index(unit, name);
    // Checked C adds base and end after the pointer argument. The remaining arguments are scalar.
    let mut args = [base, base, end, base, base];
    let scalar_start = if unit.funcs[index].safety == CSafetyMode::CheckedPointers { 3 } else { 1 };
    let count = scalar_start + input.scalars.len();
    args[scalar_start..count].copy_from_slice(input.scalars);
    let report = eval(unit, index, &args[..count], &mut mem, alloc);
    let observed = inspect(mem.bytes(buffer).expect("external buffer remains live"));
    (report, observed)
}

fn read_i32(bytes: &[u8], index: usize) -> i32 {
    let offset = index * 4;
    i32::from_le_bytes(bytes[offset..offset + 4].try_into().expect("i32 in backing buffer"))
}

fn checked_options() -> CCompileOptions {
    CCompileOptions { safety: CSafetyMode::CheckedPointers, ..CCompileOptions::default() }
}

#[test]
fn raw_checked_and_sfi_equivalence_dst() {
    let alloc = heap().alloc();
    let compile = |safety| {
        compile_c_source(KERNELS, CCompileOptions { safety, ..CCompileOptions::default() }, alloc)
            .expect("compile equivalence translation unit")
    };
    let raw = compile(CSafetyMode::RawC);
    let checked = compile(CSafetyMode::CheckedPointers);
    let sfi = compile(CSafetyMode::LeanSfi);

    assert_eq!(raw.stats.c_bounds_checks_inserted, 0);
    assert_eq!(raw.stats.c_null_checks_inserted, 0);
    assert_eq!(raw.stats.c_overflow_checks_inserted, 0);
    assert!(checked.stats.c_bounds_checks_inserted > 0);
    assert!(checked.stats.c_null_checks_inserted > 0);
    assert!(checked.stats.c_overflow_checks_inserted > 0);
    assert!(sfi.stats.sfi_functions_routed > 0);
    for function in &sfi.funcs {
        let contract = function.sfi_contract.as_ref().expect("Lean SFI contract for each function");
        assert_eq!(contract.feature_tag, "+lean-sfi,+sfi-x26,+zero-svc");
        assert_eq!(function.func.view().features, contract.feature_tag.as_bytes());
    }

    blaze_sim::check(Config::cases(64), |tape: &Tape| {
        let len = tape.int_in(0usize..=8, "array length");
        let mut array = [0i32; 8];
        for element in &mut array[..len] {
            *element = tape.int_in(-100i32..=100, "array element");
        }
        let array = &array[..len];
        let delta = tape.int_in(-100i32..=100, "pair delta");
        let pair = [tape.int_in(-100i32..=100, "pair a"), tape.int_in(-100i32..=100, "pair b")];
        let scale = tape.int_in(-100i32..=100, "scale");
        let sum = array.iter().sum::<i32>();
        let updated = [pair[0] + delta, pair[1] - delta];

        for (kernel, backing, args, expected) in [
            ("sum_arr", array, &[c_int(len as i32)][..], sum * 2),
            ("update_pair", &pair[..], &[c_int(delta)][..], updated[0] - updated[1]),
            ("compute", array, &[c_int(len as i32), c_int(scale)][..], sum + len as i32 * scale * 2 + 8),
        ] {
            let run = |unit| {
                run_slice(unit, kernel, SliceInput { backing, bounds: 0..backing.len(), scalars: args }, alloc, |bytes| {
                    let expected_memory = if kernel == "update_pair" { &updated[..] } else { backing };
                    for (index, &value) in expected_memory.iter().enumerate() {
                        assert_eq!(read_i32(bytes, index), value, "{kernel}, element {index}");
                    }
                }).0
            };
            let raw = run(&raw);
            let checked = run(&checked);
            let sfi = run(&sfi);
            assert_eq!(raw.outcome, EvalOutcome::Returned([u128::from(expected as u32), 0], 1), "{kernel}");
            assert!(outcomes_equivalent(&raw, &checked), "{kernel}: raw={raw:?}, checked={checked:?}");
            assert!(outcomes_equivalent(&raw, &sfi), "{kernel}: raw={raw:?}, sfi={sfi:?}");
        }
    });

    raw.drop_with(alloc);
    checked.drop_with(alloc);
    sfi.drop_with(alloc);
}

#[test]
fn checked_pointers_traps_oob_null_and_overflow() {
    let alloc = heap().alloc();
    let unit = compile_c_source(
        br#"
            void write_at(int *p, int idx) { p[idx] = 42; }
            int read_at(const int *p, int idx) { return p[idx]; }
            int deref_null(void) { int *p = (int *)0; return *p; }
            int add_i32(int a, int b) { return a + b; }
            int div_i32(int a, int b) { return a / b; }
            int escaped_local(void) { int *p; { int n = 42; p = &n; } return *p; }
        "#,
        checked_options(), alloc,
    ).expect("compile checked pointer and arithmetic fixtures");
    assert!(unit.stats.c_bounds_checks_inserted > 0);
    assert!(unit.stats.c_null_checks_inserted > 0);
    assert!(unit.stats.c_overflow_checks_inserted > 0);

    // The logical slice has three elements. A missed bounds check still lands in backing memory.
    let backing = [11, 12, 13, 14, 15, 16];
    for name in ["write_at", "read_at"] {
        for (index, trap) in [(3, C_TRAP_OOB_UPPER), (-1, C_TRAP_OOB_LOWER)] {
            let input = SliceInput { backing: &backing, bounds: 1..4, scalars: &[c_int(index)] };
            let (report, ()) = run_slice(&unit, name, input, alloc, |bytes| {
                for (offset, &value) in backing.iter().enumerate() {
                    assert_eq!(read_i32(bytes, offset), value, "{name}({index}), element {offset}");
                }
            });
            assert_eq!(report.outcome, EvalOutcome::Trapped(trap), "{name}({index})");
        }
    }

    let null = SimVal::Ptr { alloc: u32::MAX, offset: 0 };
    for (name, args, trap) in [
        ("deref_null", &[][..], C_TRAP_NULL_DEREF),
        ("read_at", &[null, null, null, c_int(0)][..], C_TRAP_NULL_DEREF),
        ("read_at", &[null, null, null, c_int(1)][..], C_TRAP_NULL_DEREF),
        ("add_i32", &[c_int(i32::MAX), c_int(1)][..], C_TRAP_SIGNED_OVERFLOW),
        ("div_i32", &[c_int(1), c_int(0)][..], C_TRAP_DIV_BY_ZERO),
        ("div_i32", &[c_int(i32::MIN), c_int(-1)][..], C_TRAP_SIGNED_OVERFLOW),
    ] {
        assert_eq!(run_scalar(&unit, name, args, alloc).outcome, EvalOutcome::Trapped(trap), "{name}");
    }
    assert_eq!(run_scalar(&unit, "escaped_local", &[], alloc).outcome,
        EvalOutcome::UndefinedBehavior(UbKind::DanglingPointer));
    unit.drop_with(alloc);
}

#[derive(Debug)]
enum CSafetyMismatch {
    MissedUpperBoundTrap { len: usize },
    UnexpectedOutcome { outcome: EvalOutcome, guards: [i32; 2] },
}

impl fmt::Display for CSafetyMismatch {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissedUpperBoundTrap { len } => write!(out, "write at index {len} escaped the checked slice"),
            Self::UnexpectedOutcome { outcome, guards } => write!(out, "unexpected {outcome:?}, guards {guards:?}"),
        }
    }
}

blaze_sim::plants! {
    enum CSafetyControlPlant breaks CSafetyMismatch {
        None,
        SkipCUpperBoundCheck => CSafetyMismatch::MissedUpperBoundTrap { .. },
    }
}

#[test]
fn oracle_catches_skip_c_upper_bound_check_plant() {
    const SOURCE: &[u8] = b"int write_oob(int *p, int idx) { p[idx] = 42; return p[idx]; }";
    const SENTINELS: [i32; 2] = [0x3456_789A, -1];
    let alloc = heap().alloc();
    let healthy = compile_c_source_with_policy::<HealthyCSafety>(SOURCE, checked_options(), alloc)
        .expect("compile healthy bounds checks");
    let planted = compile_c_source_with_policy::<SkipCUpperBoundCheck>(SOURCE, checked_options(), alloc)
        .expect("compile with the upper bounds checks removed");
    assert!(healthy.stats.c_bounds_checks_inserted > 0);

    blaze_sim::controls(Config::cases(32), |tape: &Tape, plant: CSafetyControlPlant| {
        let len = tape.int_in(1usize..=8, "guarded slice length");
        let mut backing = [0i32; 10];
        backing[len..len + 2].copy_from_slice(&SENTINELS);
        let unit = if plant.has(CSafetyControlPlant::SkipCUpperBoundCheck) { &planted } else { &healthy };
        let input = SliceInput { backing: &backing[..len + 2], bounds: 0..len, scalars: &[c_int(len as i32)] };
        let (report, guards) = run_slice(unit, "write_oob", input, alloc, |bytes| {
            assert_eq!(bytes.len(), (len + 2) * 4);
            assert!(bytes[..len * 4].iter().all(|&byte| byte == 0));
            [read_i32(bytes, len), read_i32(bytes, len + 1)]
        });
        match (report.outcome, guards) {
            (EvalOutcome::Trapped(C_TRAP_OOB_UPPER), SENTINELS) => Ok(()),
            (EvalOutcome::Returned([42, 0], 1), [42, -1]) => {
                Err(Broken::Oracle(CSafetyMismatch::MissedUpperBoundTrap { len }))
            }
            (outcome, guards) => Err(Broken::Oracle(CSafetyMismatch::UnexpectedOutcome { outcome, guards })),
        }
    });

    healthy.drop_with(alloc);
    planted.drop_with(alloc);
}

#[test]
fn per_function_safety_override_and_lean_sfi_contract() {
    let alloc = heap().alloc();
    let unit = compile_c_source(
        br#"
            __attribute__((blaze_safety("raw"))) int fast_read(const int *p) { return p[0]; }
            __attribute__((blaze_safety("sfi"))) int sandbox_add(int a, int b) { return a + b; }
            const int *pass(const int *p) { return p; }
            int checked_read(const int *p) { return pass(p)[0] + fast_read(p) + sandbox_add(1, 2); }
            struct Inner { int a; };
            struct Outer { struct Inner v; };
            int read_outer(const struct Outer *p) {
                struct Inner { long a; };
                return p->v.a;
            }
        "#,
        checked_options(), alloc,
    ).expect("compile per-function safety overrides");
    let raw = &unit.funcs[function_index(&unit, "fast_read")];
    let sfi = &unit.funcs[function_index(&unit, "sandbox_add")];
    let checked = &unit.funcs[function_index(&unit, "checked_read")];
    assert_eq!(raw.safety, CSafetyMode::RawC);
    assert_eq!(sfi.safety, CSafetyMode::LeanSfi);
    assert_eq!(checked.safety, CSafetyMode::CheckedPointers);
    assert!(raw.sfi_contract.is_none() && checked.sfi_contract.is_none());
    assert_eq!(unit.stats.sfi_functions_routed, 1);
    assert_eq!(unit.stats.functions_compiled, 5);
    let raw_view = raw.func.view();
    assert!((0..raw_view.len()).all(|index| raw_view.op(index) != Op::Trap));
    let checked_view = checked.func.view();
    assert!((0..checked_view.len()).any(|index| checked_view.op(index) == Op::Trap));

    let input = SliceInput { backing: &[5], bounds: 0..1, scalars: &[] };
    let (report, ()) = run_slice(&unit, "checked_read", input, alloc, |_| {});
    assert_eq!(report.outcome, EvalOutcome::Returned([13, 0], 1));
    let input = SliceInput { backing: &[5], bounds: 0..1, scalars: &[] };
    let (report, ()) = run_slice(&unit, "read_outer", input, alloc, |_| {});
    assert_eq!(report.outcome, EvalOutcome::Returned([5, 0], 1));

    let sfi_contract = sfi.sfi_contract.as_ref().expect("sandbox_add has an SFI contract");
    assert!(sfi_contract.zero_svc && sfi_contract.x26_base_confined);
    assert!(sfi_contract.policy == SfiVerifyPolicy::Strict);
    assert_eq!(sfi_contract.feature_tag, "+lean-sfi,+sfi-x26,+zero-svc");
    assert_eq!(sfi.func.view().features, sfi_contract.feature_tag.as_bytes());
    let valid_words = [AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_RET];
    let proof = sfi_contract.verify_blob(&valid_words)
        .unwrap_or_else(|error| panic!("minimal Strict SFI blob: {}", error.reason()));
    assert_eq!(proof.words(), &valid_words);
    let svc_words = [AARCH64_BTI_C, AARCH64_MSR_SSBS_0, AARCH64_SVC_BITS, AARCH64_RET];
    assert!(matches!(sfi_contract.verify_blob(&svc_words),
        Err(SfiVerifyError::ForbiddenSvc { index: 2, word: AARCH64_SVC_BITS })));
    unit.drop_with(alloc);

    let options = CCompileOptions { safety: CSafetyMode::LeanSfi, ..CCompileOptions::default() };
    let result = compile_c_source(br#"int f(void) { asm("nop"); return 0; }"#, options, alloc);
    match result {
        Err(CCompileError::ForbiddenInLeanSfi { .. }) => {}
        Err(error) => panic!("expected a Lean SFI assembly refusal: {error:?}"),
        Ok(unit) => {
            unit.drop_with(alloc);
            panic!("inline assembly accepted in Lean SFI");
        }
    }
}
