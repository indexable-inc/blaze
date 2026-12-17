//! A pull request's checks as its hover card says them (chat/peek.rs, scene/widgets/peek.flecs `hn.PeekState`): the
//! checks line's words, the rows the list under it shows (one a check not passed: failed first, then running, then
//! queued) and the row the passed and skipped ones fold into, and how long each took or has taken. Pure: the answer and
//! the time (Unix seconds) in, words out, in the caller's allocator.
use blaze_own::{Alloc, DropWith, LinearGuard, cap::{String as Said, Vec}};
use blaze_text::Writes;
use super::peek::{CardWriter, text_in};
use super::wire::{GhCheck, GhCheckState};

/// The checks line: `2 of 9 running · 4m` (the longest running one's time) while any runs, `3 of 9 queued` while some
/// only wait, else `1 failed` or `All checks passed`; a failure is said first while others still run.
pub(super) fn summary(checks: &[GhCheck], total: u64, now: i64, alloc: Alloc<'_>) -> Said {
    let count = |s: GhCheckState| checks.iter().filter(|c| c.state == s).count();
    let (failed, running, queued) = (count(GhCheckState::Failed), count(GhCheckState::Running), count(GhCheckState::Queued));
    let listed = u64::try_from(checks.len()).unwrap_or(u64::MAX);
    let n = total.max(listed);
    let lead = |out: &mut CardWriter<'_, '_>| {
        if failed > 0 {
            out.int(failed).str(" failed \u{b7} ");
        }
    };
    if running > 0 {
        let longest = checks.iter().filter(|c| c.state == GhCheckState::Running).filter_map(|c| elapsed(c, now)).max();
        return text_in(alloc, |out| {
            lead(out);
            out.int(running).str(" of ").int(n).str(" running");
            if let Some(s) = longest {
                out.str(" \u{b7} ");
                put_span(out, s);
            }
            out
        });
    }
    if queued > 0 {
        return text_in(alloc, |out| {
            lead(out);
            out.int(queued).str(" of ").int(n).str(" queued")
        });
    }
    if failed > 0 {
        return text_in(alloc, |out| out.int(failed).str(" failed"));
    }
    if checks.is_empty() {
        return text_in(alloc, |out| out.str("No checks"));
    }
    if n > listed {
        return text_in(alloc, |out| out.int(count(GhCheckState::Passed)).str(" of ").int(n).str(" passed"));
    }
    text_in(alloc, |out| out.str("All checks passed"))
}

/// The checks the list shows, one row each: every one that failed or runs, failed first; within each the one started
/// first first (an unknown start last), then by name. What only waits has not run: it is counted in the folded row.
pub(super) fn listed<'c>(checks: &'c [GhCheck], alloc: Alloc<'_>) -> impl core::ops::Deref<Target = Vec<(usize, &'c GhCheck)>> {
    let mut rows = LinearGuard::new(Vec::new(), move |v: Vec<(usize, &'c GhCheck)>| v.drop_with(alloc));
    for (i, c) in checks.iter().enumerate() {
        if matches!(c.state, GhCheckState::Failed | GhCheckState::Running) {
            with alloc = alloc { rows.push((i, c)) }
        }
    }
    rows.sort_by(|(_, a), (_, b)| {
        (a.state, a.started == 0, a.started, a.name.as_str()).cmp(&(b.state, b.started == 0, b.started, b.name.as_str()))
    });
    rows
}

/// The row the rest fold into: `5 queued · 7 passed, 2 skipped`, and how many GitHub has past what was read; None when
/// there are none.
pub(super) fn folded(checks: &[GhCheck], total: u64, alloc: Alloc<'_>) -> Option<Said> {
    let passed = checks.iter().filter(|c| c.state == GhCheckState::Passed).count();
    let skipped = checks.iter().filter(|c| c.state == GhCheckState::Skipped).count();
    let queued = checks.iter().filter(|c| c.state == GhCheckState::Queued).count();
    let more = total.saturating_sub(u64::try_from(checks.len()).unwrap_or(u64::MAX));
    if queued == 0 && passed == 0 && skipped == 0 && more == 0 {
        return None;
    }
    Some(text_in(alloc, |out| {
        if queued > 0 {
            out.int(queued).str(" queued");
        }
        let mut first = true;
        for (n, words) in [
            (u64::try_from(passed).unwrap_or(u64::MAX), " passed"),
            (u64::try_from(skipped).unwrap_or(u64::MAX), " skipped"),
            (more, " more not shown"),
        ] {
            if n == 0 {
                continue;
            }
            out.str(match (first, queued > 0) {
                (true, true) => " \u{b7} ",
                (true, false) => "",
                (false, _) => ", ",
            });
            first = false;
            out.int(n).str(words);
        }
        out
    }))
}

/// How long `c` has run or waited (until `now`), or took (a finished one); None when GitHub gave no start.
pub(super) fn elapsed(c: &GhCheck, now: i64) -> Option<i64> {
    if c.started == 0 {
        return None;
    }
    let end = match c.state {
        GhCheckState::Running | GhCheckState::Queued => now,
        GhCheckState::Failed | GhCheckState::Passed | GhCheckState::Skipped => {
            if c.completed <= 0 {
                return None;
            }
            c.completed
        }
    };
    Some(end.saturating_sub(c.started).max(0))
}

/// A short span for the checks line: `35s`, `4m`, `1h 4m`.
fn put_span<W: Writes + ?Sized>(out: &mut W, secs: i64) -> &mut W {
    if secs < 60 {
        out.int(secs).str("s")
    } else if secs < 3600 {
        out.int(secs / 60).str("m")
    } else {
        out.int(secs / 3600).str("h ").int(secs % 3600 / 60).str("m")
    }
}

/// A row's time, a clock that ticks each second: `0:35`, `4:12`, `1:04:12`.
pub(super) fn clock(secs: i64, alloc: Alloc<'_>) -> Said {
    let (h, m, s) = (secs / 3600, secs % 3600 / 60, secs % 60);
    text_in(alloc, |out| {
        if h > 0 {
            out.int(h).str(":").int_zeros(m, 2).str(":").int_zeros(s, 2)
        } else {
            out.int(m).str(":").int_zeros(s, 2)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::String;

    fn words<'a>(#[blaze::consumes] text: Said, alloc: Alloc<'a>) -> impl core::ops::Deref<Target = Said> + 'a {
        LinearGuard::new(text, move |s| s.drop_with(alloc))
    }

    /// A check named `name` in the test heap.
    fn check(name: &str, state: GhCheckState, started: i64) -> GhCheck {
        let a = super::super::wire::test_al();
        let blank = || String::new_in(a);
        GhCheck { name: String::from_str_in(name, a), state, workflow: blank(), step: blank(), started, completed: 0, url: blank() }
    }

    /// Running says how many of all and the longest one's time; waiting, failing and passing each their own words.
    #[test]
    fn summary_says_what_is_left() {
        use GhCheckState::*;
        let a = blaze_own::testing::heap().alloc();
        let now = 1_000;
        let mut cs = [
            check("a", Running, 760), check("b", Running, 900), check("c", Queued, 990),
            check("p0", Passed, 100), check("p1", Passed, 100), check("p2", Passed, 100),
            check("p3", Passed, 100), check("p4", Passed, 100), check("p5", Passed, 100),
        ];
        let line = |checks: &[GhCheck], total| words(summary(checks, total, now, a), a);
        assert_eq!(line(&cs, 9).as_str(), "2 of 9 running · 4m");
        cs[2].state = Failed;
        assert_eq!(line(&cs, 9).as_str(), "1 failed · 2 of 9 running · 4m");
        cs[0].state = Queued;
        cs[1].state = Queued;
        assert_eq!(line(&cs, 9).as_str(), "1 failed · 2 of 9 queued");
        cs[0].state = Passed;
        cs[1].state = Skipped;
        assert_eq!(line(&cs, 9).as_str(), "1 failed");
        cs[2].state = Passed;
        assert_eq!(line(&cs, 9).as_str(), "All checks passed");
        assert_eq!(line(&cs, 12).as_str(), "8 of 12 passed");
        assert_eq!(line(&[], 0).as_str(), "No checks");
        for (seconds, expected) in [(35, "35s"), (240, "4m"), (3_840, "1h 4m")] {
            assert_eq!(words(text_in(a, |out| put_span(out, seconds)), a).as_str(), expected);
        }
        for (seconds, expected) in [(35, "0:35"), (252, "4:12"), (3_852, "1:04:12")] {
            assert_eq!(words(clock(seconds, a), a).as_str(), expected);
        }
    }

    /// Failed, then running (the longest first), a row each; what only waits has not run, so it folds with the passed
    /// and skipped into one row.
    #[test]
    fn rows_failed_then_running_the_rest_folded() {
        use GhCheckState::*;
        let a = blaze_own::testing::heap().alloc();
        let cs = [
            check("queued", Queued, 50),
            check("ok", Passed, 10),
            check("late", Running, 300),
            check("broke", Failed, 200),
            check("skip", Skipped, 0),
            check("early", Running, 100),
            check("nostart", Running, 0),
        ];
        let rows = listed(&cs, a);
        let names: [&str; 4] = core::array::from_fn(|i| rows[i].1.name.as_str());
        assert_eq!(rows.len(), 4);
        assert_eq!(names, ["broke", "early", "late", "nostart"]);
        assert_eq!(rows[0].0, 3, "a row keeps its place in the answer, its key");
        let rest = |checks: &[GhCheck], total| folded(checks, total, a).map(|s| words(s, a));
        assert_eq!(rest(&cs, 7).as_ref().map(|s| s.as_str()), Some("1 queued \u{b7} 1 passed, 1 skipped"));
        assert_eq!(rest(&cs, 9).as_ref().map(|s| s.as_str()), Some("1 queued \u{b7} 1 passed, 1 skipped, 2 more not shown"));
        assert_eq!(rest(&cs[..1], 1).as_ref().map(|s| s.as_str()), Some("1 queued"));
        assert!(rest(&cs[3..4], 1).is_none(), "a failure alone folds nothing");
        assert_eq!(elapsed(&cs[2], 360), Some(60));
        assert_eq!(elapsed(&GhCheck { completed: 260, ..cs[3].clone() }, 9_999), Some(60));
        assert_eq!(elapsed(&cs[3], 9_999), None);
    }
}
