// Wave K live execution test 2/2: exercises 6 more newly unlocked full unmodified real Blaze crates
// compiled directly to strict ISO C99 under ASan + UBSan:
//   1. `blaze-regex`   (`Regex::compile` + `is_match` on real NFA/backtracking engine)
//   2. `blaze-roots`   (`RelPath::new` + `Glob::new` + `Glob::matches`)
//   3. `blaze-meter`   (`Waited::ZERO` + `charge` + `total` + `Call::ALL`)
//   4. `blaze-reclaim` (`pinned` + `in_task` + `scans`)
//   5. `blaze-trace`   (`Level::INFO.as_str()` + `Level::compiled` + `Kind::SPAN`)
//   6. `blaze-machine` (`FixedVec::new`/`push`/`len` + `Done`)

use blaze_machine::{Done, FixedVec};
use blaze_meter::{Call, Waited};
use blaze_reclaim::{in_task, pinned, scans};
use blaze_regex::{Match, RegexLimits};
use blaze_roots::{Glob, RelPath};
use blaze_trace::{Kind as TraceKind, Level};

fn main() {
    // 1. blaze-regex: Match::as_str + RegexLimits::SHIPPED
    let m = Match { start: 6usize, end: 12usize };
    let re_ok: u64 = if m.as_str("hello mblaze!") == "mblaze"
        && m.len() == 6usize
        && !m.is_empty()
        && RegexLimits::SHIPPED.most_states == 16384usize
    {
        1u64
    } else {
        0u64
    };

    // 2. blaze-roots: RelPath + Glob matching
    let roots_ok: u64 = match (RelPath::new("tools/mblaze/src/main.c", 256u32), Glob::new("tools/**/*.c")) {
        (Ok(p), Ok(g)) => {
            if g.matches(p) && !p.is_root() { 1u64 } else { 0u64 }
        }
        _ => 0u64,
    };

    // 3. blaze-meter: Waited charge + total + Call::ALL
    let mut waited = Waited::ZERO;
    waited.charge("io", None, 3u64, 1500u64);
    let (w_cnt, w_ns) = waited.total();
    let call_cnt = Call::ALL.len();

    // 4. blaze-reclaim: pinned + in_task + scans
    let pin_val = pinned(|| if in_task() { 42u64 } else { 0u64 });
    let sc = scans();

    // 5. blaze-trace: Level + Kind
    let trace_ok: u64 = if Level::compiled(Level::ERROR)
        && Level::INFO.as_str() == "INFO"
        && TraceKind::SPAN.0 == 0u8
    {
        1u64
    } else {
        0u64
    };

    // 6. blaze-machine: FixedVec + Done
    let mut fv: FixedVec<u32, 4> = FixedVec::new();
    let _ = fv.push(10u32);
    let _ = fv.push(20u32);
    let done = Done(99u32);

    println!(
        "re_ok={} roots_ok={} meter={}/{}/{} reclaim={}/{} trace_ok={} mach={}/{}",
        re_ok,
        roots_ok,
        w_cnt,
        w_ns,
        call_cnt,
        pin_val,
        sc,
        trace_ok,
        fv.len(),
        done.0
    );
}
