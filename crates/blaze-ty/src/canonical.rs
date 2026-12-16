//! Worker merge and snapshot numbering share one traversal. Only children at strictly
//! smaller depths participate in a sort key. Equal keys cannot occur within a worker
//! because every source column is hash-consed, so even an unstable sort is deterministic.

use blaze_int::len32;
use blaze_own::Alloc;
use core::cmp::Ordering;

use crate::guarded::GuardedVec;
use crate::ids::{Arg, Def, Node, PRESETS, TAG_LIST, Ty, TyListId, ix};
use crate::kind::Role;
use crate::{PropConflict, Tys};

/// One dense column over the four Node classes, packed without holes between classes.
pub(crate) struct Depths<'a> {
    base: [usize; 5],
    values: GuardedVec<'a, u32>,
}

impl<'a> Depths<'a> {
    fn new(src: &Tys<'_>, alloc: Alloc<'a>) -> Self {
        let r = src.type_count();
        let c = r + src.re.len();
        let l = c + src.ct.len();
        let mut values = GuardedVec::new_in(alloc);
        values.resize(l + src.list_start.len(), 0);
        Self { base: [0, r, c, l, values.len()], values }
    }

    pub(crate) fn get(&self, n: Node) -> u32 {
        let tag = ix(n.tag());
        self.values[self.base[tag]..self.base[tag + 1]][ix(n.index())]
    }

    fn set(&mut self, n: Node, value: u32) {
        let tag = ix(n.tag());
        self.values[self.base[tag]..self.base[tag + 1]][ix(n.index())] = value;
    }
}

#[cfg(test)]
#[test]
#[should_panic(expected = "index out of bounds")]
fn remap_cannot_read_the_first_region_as_a_type() {
    let alloc = blaze_own::testing::heap().alloc();
    let src = Tys::new_in(alloc);
    let mut target = Tys::new_in(alloc);
    let map = src.merge_into(&mut target).expect("empty arenas agree");
    let first_extra_type = target.param(0);
    map.ty(first_extra_type);
}

/// Worker handles translated to the destination arena of [`Tys::merge_into`].
pub struct TyRemap<'a> {
    rows: Depths<'a>,
    defs: GuardedVec<'a, u32>,
    scalars: GuardedVec<'a, u32>,
    lists: GuardedVec<'a, u32>,
}

impl TyRemap<'_> {
    pub fn node(&self, old: Node) -> Node {
        Node(self.rows.get(old) << 2 | old.tag())
    }

    pub fn ty(&self, old: Ty) -> Ty {
        self.node(old.node()).ty()
    }

    pub fn ty_list(&self, old: TyListId) -> TyListId {
        TyListId(self.lists[ix(old.0)])
    }

    pub fn def(&self, old: Def) -> Def {
        Def(self.defs[ix(old.0)])
    }

    fn word(&self, role: Role, word: u32) -> u32 {
        match role {
            Role::Child => self.node(Node(word)).bits(),
            Role::Def => self.defs[ix(word)],
            Role::Scalar => self.scalars[ix(word)],
            Role::None | Role::Raw => word,
        }
    }

    fn key(&self, src: &Tys<'_>, n: Node) -> (u8, u32, u32) {
        let (k, a, b) = src.raw(n);
        let d = src.desc(n);
        (k, self.word(d.a, a), self.word(d.b, b))
    }

    fn compare(&self, src: &Tys<'_>, a: Node, b: Node) -> Ordering {
        match a.tag().cmp(&b.tag()) {
            Ordering::Equal if a.tag() == TAG_LIST => {
                let mapped = |arg: &Arg| self.node(arg.node());
                src.list(a.list()).iter().map(mapped).cmp(src.list(b.list()).iter().map(mapped))
            }
            Ordering::Equal => self.key(src, a).cmp(&self.key(src, b)),
            order => order,
        }
    }
}

fn indices<'a>(count: usize, alloc: Alloc<'a>) -> GuardedVec<'a, u32> {
    let mut ids = GuardedVec::with_capacity_in(count, alloc);
    for i in 0..len32(count).expect("arena column exceeds u32") {
        ids.push(i);
    }
    ids
}

impl<'a> Tys<'a> {
    fn children(&self, n: Node, mut visit: impl FnMut(Node)) {
        if let Some(list) = n.as_list() {
            for arg in self.list(list) {
                visit(arg.node());
            }
        } else {
            let d = self.desc(n);
            let (_, a, b) = self.raw(n);
            if d.a == Role::Child {
                visit(Node(a));
            }
            if d.b == Role::Child {
                visit(Node(b));
            }
        }
    }

    /// Iterative postorder visits each edge twice even for shared, very deep terms.
    fn by_depth<'b>(&self, rows: &mut Depths<'b>) -> GuardedVec<'b, (u32, Node)> {
        let alloc = rows.values.allocator();
        let mut stack = GuardedVec::new_in(alloc);
        let mut order = GuardedVec::with_capacity_in(rows.values.len(), alloc);
        let counts = [self.type_count(), self.re.len(), self.ct.len(), self.list_start.len()];
        for tag in 0..=TAG_LIST {
            let count = len32(counts[ix(tag)]).expect("arena column exceeds u32");
            for i in PRESETS[ix(tag)]..count {
                stack.push((Node(i << 2 | tag), false));
                while let Some((n, expanded)) = stack.pop() {
                    if n.index() < PRESETS[ix(n.tag())] || rows.get(n) != 0 {
                        continue;
                    }
                    if expanded {
                        let mut depth = 1;
                        self.children(n, |child| depth = depth.max(rows.get(child) + 1));
                        rows.set(n, depth);
                        order.push((depth, n));
                    } else {
                        stack.push((n, true));
                        self.children(n, |child| stack.push((child, false)));
                    }
                }
            }
        }
        order.sort_unstable_by_key(|entry| entry.0);
        order
    }

    /// Append this worker's terms in canonical order, retaining existing destination ids.
    /// Workers must share a numbering domain for free variables. Solver marker caches stay
    /// local. A property contradiction stops the merge at the first conflicting fact.
    pub fn merge_into<'b>(&self, target: &mut Tys<'b>) -> Result<TyRemap<'b>, PropConflict> {
        self.merge_recording(target, None)
    }

    fn merge_recording<'b>(
        &self,
        target: &mut Tys<'b>,
        mut depths: Option<&mut Depths<'_>>,
    ) -> Result<TyRemap<'b>, PropConflict> {
        let alloc = target.allocator();
        let mut map = TyRemap {
            rows: Depths::new(self, alloc),
            defs: indices(self.items.len(), alloc),
            scalars: indices(self.scalars.len(), alloc),
            lists: indices(self.ty_slice_count(), alloc),
        };
        let mut defs = indices(self.items.len(), alloc);
        defs.sort_unstable_by_key(|i| self.items[ix(*i)]);
        for &i in defs.as_slice() {
            map.defs[ix(i)] = target.def(self.items[ix(i)]).index();
        }
        let mut scalars = indices(self.scalars.len(), alloc);
        scalars.sort_unstable_by_key(|i| self.scalar_value(*i));
        for &i in scalars.as_slice() {
            map.scalars[ix(i)] = target.scalar(self.scalar_value(i));
        }

        // Reuse the depth column for translated row numbers. All comparisons within a
        // level finish before inserting that level and only read earlier levels.
        let mut order = self.by_depth(&mut map.rows);
        for tag in 0..=TAG_LIST {
            for i in 0..PRESETS[ix(tag)] {
                map.rows.set(Node(i << 2 | tag), i);
            }
        }
        for i in 0..Ty::PRESET {
            target.merge_props(Ty(i), self, Ty(i))?;
        }
        let mut start = 0;
        while start < order.len() {
            let mut end = start + 1;
            while end < order.len() && order[end].0 == order[start].0 {
                end += 1;
            }
            order[start..end].sort_unstable_by(|a, b| map.compare(self, a.1, b.1));
            for &(depth, old) in &order[start..end] {
                let new = if let Some(list) = old.as_list() {
                    let mark = target.list_mark();
                    for arg in self.list(list) {
                        target.list_push(Arg(map.node(arg.node()).bits()));
                    }
                    target.list_finish(mark).node()
                } else {
                    let (k, a, b) = map.key(self, old);
                    target.intern_node(old.tag(), k, a, b)
                };
                map.rows.set(old, new.index());
                if let Some(column) = depths.as_deref_mut() {
                    column.set(new, depth);
                }
                if let Some(ty) = new.as_ty() {
                    target.merge_props(ty, self, old.ty())?;
                }
            }
            start = end;
        }

        let mut lists = indices(self.ty_slice_count(), alloc);
        lists.sort_unstable_by(|a, b| {
            let mapped = |t: &Ty| map.ty(*t);
            self.ty_slice(TyListId(*a)).iter().map(mapped)
                .cmp(self.ty_slice(TyListId(*b)).iter().map(mapped))
        });
        let mut members = GuardedVec::new_in(alloc);
        for &i in lists.as_slice() {
            members.clear();
            for &ty in self.ty_slice(TyListId(i)) {
                members.push(map.ty(ty));
            }
            map.lists[ix(i)] = target.intern_ty_slice(&members).0;
        }
        Ok(map)
    }

    /// Freeze worker-local numbering into a single partition-independent arena.
    /// Existing worker handles can be translated by merging into this arena again.
    pub fn merge_partitions_in(workers: &[&Tys<'_>], alloc: Alloc<'a>) -> Result<Tys<'a>, PropConflict> {
        let mut union = Tys::new_in(alloc);
        for worker in workers {
            worker.merge_into(&mut union)?;
        }
        let mut target = Tys::with_capacity_in(union.type_count(), alloc);
        union.merge_into(&mut target)?;
        Ok(target)
    }

    pub(crate) fn canonical(&self) -> Result<(Tys<'a>, Depths<'a>, TyRemap<'a>), PropConflict> {
        let mut target = Tys::with_capacity_in(self.type_count(), self.allocator());
        let mut depths = Depths::new(self, self.allocator());
        let remap = self.merge_recording(&mut target, Some(&mut depths))?;
        Ok((target, depths, remap))
    }
}
