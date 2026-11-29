//! The importer refuses a portable node whose child list runs past `lists` as
//! `Malformed::PortableIndex` instead of reading the missing child as node 0 (`Ty::NONE`).

use super::{Inst, Scratch, import};
use crate::error::{Malformed, SolveError};
use crate::facts::Portable;
use crate::term::{List, Ty, TyKind};
use crate::testing::tys::TestTys;
use crate::tys::Tys;

/// Node 1 is a tuple of two children but `lists` holds one: the import is refused naming the
/// list's start and `lists`' length. Removing the list-range check in `import_walk` lets the
/// second child be read past `lists` (an index panic now; before this change, node 0 `bool`
/// silently stood in for it), so the `Err` match fails. The same tuple with both children in
/// `lists` imports as `(bool, bool)`.
#[test]
fn a_child_list_past_lists_is_refused() {
    let mut tys = TestTys::new();
    let mut s = Scratch::new_in(blaze_own::testing::heap().alloc());
    let nodes = [TyKind::Bool, TyKind::Tuple(List { start: 0, len: 2 })];

    let short = [Ty(0)];
    let got = import(&mut tys, &mut s, Portable { nodes: &nodes, lists: &short }, Ty(1), Inst { args: &[], bound: &[] });
    assert_eq!(got, Err(SolveError::Malformed(Malformed::PortableIndex { node: 0, len: 1 })));

    let whole = [Ty(0), Ty(0)];
    let got = import(&mut tys, &mut s, Portable { nodes: &nodes, lists: &whole }, Ty(1), Inst { args: &[], bound: &[] });
    let tuple = match got {
        Ok(t) => t,
        Err(e) => panic!("a tuple whose list is in range was refused: {e:?}"),
    };
    assert!(matches!(tys.kind(tuple), TyKind::Tuple(l) if l.len == 2), "not a 2-tuple: {:?}", tys.kind(tuple));
}
