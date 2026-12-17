//! Check-result policy for downstream commands and stored answer selection.

use bstd::entry::Status;

/// Whether a downstream start command (`run` / `test` / `build` / `ci`) must skip opening
/// `CrateScope` records and return the check's failure status directly.
///
/// - Any task-level check failure (`failures > 0`, including a blocked operation or a failed
///   `MacroModule` / `Script` / `CrateScope` task) leaves required `CrateScope` rows absent from
///   the answer: ALL start commands (`test`, `run`, `build`, `ci`) stop cleanly with exit code 1
///   instead of cascading into `RunNamesError::NotAnswered`.
/// - Body/lint errors with zero task failures (`errors > 0 && failures == 0`) stop `build`
///   (`stop_on_errors = true`), while `run` and `test` continue to D151's call gate
///   (`stop_on_errors = false`) so uncalled broken bodies do not block clean runs/tests.
pub const fn check_blocks_start(errors: u32, failures: u32, status: Status, stop_on_errors: bool) -> Option<Status> {
    if failures > 0 || (stop_on_errors && errors > 0) {
        Some(if status.0 == Status::OK.0 { Status::FAILED } else { status })
    } else {
        None
    }
}

pub fn jit_rejection(errors: u32, failures: u32, status: Status) -> Option<Status> {
    check_blocks_start(errors, failures, status, true).or_else(|| (status != Status::OK).then_some(status))
}

/// Coverage dominates freshness. Serial is only a tie-breaker within a checkout.
pub fn fallback_rank(requested: usize, overlap: usize, current: bool, serial: u64) -> (bool, usize, bool, u64) {
    (requested != 0 && overlap == requested, overlap, current, serial)
}

#[cfg(test)]
mod tests {
    use super::{Status, check_blocks_start, fallback_rank};

    #[test]
    fn check_blocks_start_stops_all_commands_on_task_failures_without_breaking_d151() {
        let code = |errors: u32, failures: u32, status: Status, stop_on_errors: bool| -> Option<u8> {
            check_blocks_start(errors, failures, status, stop_on_errors).map(|s| s.0)
        };

        // a blocked operation or failed `MacroModule` / `CrateScope`: 1 failure, 0 errors.
        // Every downstream runner (`test`, `run`, `build`, `ci`) must exit cleanly with status 1
        // before querying missing `CrateScope` rows.
        assert_eq!(code(0, 1, Status::FAILED, false), Some(Status::FAILED.0));
        assert_eq!(code(0, 1, Status::FAILED, true), Some(Status::FAILED.0));
        assert_eq!(code(0, 1, Status::OK, false), Some(Status::FAILED.0));

        // Body-level compile errors with zero task failures: `build` stops (`stop_on_errors = true`),
        // while `test` / `run` proceed to D151's per-call gate (`stop_on_errors = false`).
        assert_eq!(code(2, 0, Status::FAILED, true), Some(Status::FAILED.0));
        assert_eq!(code(2, 0, Status::FAILED, false), None);

        // Clean check: all commands proceed.
        assert_eq!(code(0, 0, Status::OK, false), None);
        assert_eq!(code(0, 0, Status::OK, true), None);
    }

    #[test]
    fn scoped_fallback_orders_by_coverage_then_tools_then_generation() {
        let unrelated = fallback_rank(4, 0, true, 100);
        let partial = fallback_rank(4, 3, false, 1);
        let complete = fallback_rank(4, 4, false, 1);
        assert!(complete > partial && partial > unrelated);
        assert!(fallback_rank(4, 3, true, 1) > fallback_rank(4, 3, false, 100));
        assert!(fallback_rank(4, 3, true, 2) > fallback_rank(4, 3, true, 1));
        assert!(partial > fallback_rank(0, 0, true, 100));
    }
}
