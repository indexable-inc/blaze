//! `by_cause` puts each waited task under the failure its chain comes down to.

use blaze_id::ContentId;

use blaze_own::{LinearGuard, cap::Vec};

use super::{by_cause, Cause, NotRun, NotRunError};
use crate::key::{Kind, Name};
use crate::task::{TaskFailure, Why};

fn name(kind: Kind, n: u8) -> Name {
    Name::new(kind, ContentId([n; 32]))
}

fn waited(task: Name, on: Name) -> TaskFailure {
    TaskFailure { name: task, why: Why::Waited { on } }
}

/// A script fails; its crate's scope waits on it, and a crate reading that scope waits on the
/// scope: both crates come under the SCRIPT (transitively), never under the scope. A need
/// dropped this run is a cause of its own. Prints "test ... ok"; control: in `by_cause`, break
/// the loop at the first `on` (`Some(_) => break Cause::Failed(at)`): the reader comes under
/// the scope and the first assertion fails naming the groups.
#[test]
fn a_waited_task_comes_under_the_failure_its_chain_ends_at() {
    let script = name(Kind::Script, 1);
    let scope = name(Kind::CrateScope, 2);
    let reader = name(Kind::CrateScope, 3);
    let dropped = name(Kind::Surface, 4);
    let orphan = name(Kind::CrateScope, 5);
    let failures = [
        waited(reader, scope),
        TaskFailure { name: script, why: Why::NotBuilt },
        waited(orphan, dropped),
        waited(scope, script),
        waited(reader, scope),
    ];
    let alloc = blaze_own::testing::heap().alloc();
    let owned = LinearGuard::new(by_cause(&failures, alloc).expect("no ring"), |v: Vec<NotRun>| v.drop_with_alloc_elems(alloc));
    let groups = owned.as_slice();
    let mut under_script = [scope, reader];
    under_script.sort_unstable();
    assert_eq!(groups.len(), 2, "groups by cause: {groups:?}");
    assert_eq!(groups[0].cause, Cause::Failed(script));
    assert_eq!(groups[0].waited.as_slice(), &under_script);
    assert_eq!(groups[1].cause, Cause::Dropped(dropped));
    assert_eq!(groups[1].waited.as_slice(), &[orphan]);
}

#[test]
fn repeated_waits_resolve_in_name_order() {
    let reader = name(Kind::CrateScope, 1);
    let scope = name(Kind::CrateScope, 2);
    let first = name(Kind::Script, 3);
    let second = name(Kind::Script, 4);
    let mut failures = [waited(reader, scope), waited(scope, second), waited(scope, first)];
    let alloc = blaze_own::testing::heap().alloc();
    for _ in 0..2 {
        let groups = LinearGuard::new(by_cause(&failures, alloc).expect("no ring"), |v: Vec<NotRun>| v.drop_with_alloc_elems(alloc));
        assert_eq!(groups.len(), 2);
        assert_eq!(groups[0].cause, Cause::Dropped(first));
        assert_eq!(groups[0].waited.as_slice(), &[reader, scope]);
        assert_eq!(groups[1].cause, Cause::Dropped(second));
        assert_eq!(groups[1].waited.as_slice(), &[scope]);
        failures.reverse();
    }
}

/// A ring of waits is refused by name, never broken at a guess (rule 3).
#[test]
fn a_ring_of_waits_is_refused() {
    let a = name(Kind::CrateScope, 1);
    let b = name(Kind::CrateScope, 2);
    let tail = name(Kind::CrateScope, 0);
    let failures = [waited(tail, a), waited(a, b), waited(b, a)];
    let alloc = blaze_own::testing::heap().alloc();
    let refused = by_cause(&failures, alloc).map(|v| v.drop_with_alloc_elems(alloc)).expect_err("a ring");
    assert_eq!(refused, NotRunError::Cycle { at: a });
}

#[test]
fn a_secondary_wait_cannot_hide_a_ring() {
    let alloc = blaze_own::testing::heap().alloc();
    let dropped = name(Kind::CrateScope, 0);
    let a = name(Kind::CrateScope, 1);
    let b = name(Kind::CrateScope, 2);
    for back in [a, b] {
        let mut failures = [waited(a, dropped), waited(a, b), waited(b, back)];
        for _ in 0..2 {
            let result = by_cause(&failures, alloc).map(|groups| groups.drop_with_alloc_elems(alloc));
            assert_eq!(result, Err(NotRunError::Cycle { at: back }));
            failures.reverse();
        }
    }
}
