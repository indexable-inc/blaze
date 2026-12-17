//! A value walked and built without recursion, so no depth a reader accepts can overflow the
//! stack: [`Walk`] visits a [`Value`] as a stream of [`Visit`]s with its open containers on a
//! stack in a scratch allocator, and [`Build`] makes a value from the same shape of events
//! with its open containers on such a stack. Every format's writer is a walk and every reader
//! a build, so there is one iterative traversal, here.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_own::{Erased, String, cap, replace_linear};

use crate::{ArrayBuilder, Map, Step, Value, path::write_step};
use crate::map::{INITIAL_ITEMS, MapBuildError, MapBuilder};

/// The order a walk visits a map's entries in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Order {
    /// As inserted.
    Insertion,
    /// By key bytes (code-point order).
    Sorted,
    /// The shorter key first, then by bytes: deterministic CBOR's order of text keys, whose
    /// encodings sort this way (RFC 8949, section 4.2.1).
    LengthFirst,
}

/// One step of a walk.
pub enum Visit<'v, A: Allocator> {
    /// A value that is no list or map.
    Leaf(&'v Value<A>),
    /// A list opens; its elements follow, each after an [`Visit::Item`].
    StartList(&'v [Value<A>]),
    /// The next element of the open list, by its index; its value follows.
    Item(usize),
    /// The open list closes; its length.
    EndList(usize),
    /// A map opens; its entries follow, each a [`Visit::Key`] then the value.
    StartMap(&'v Map<A>),
    /// The next entry of the open map: its place in the walk's order and its key.
    Key(usize, &'v str),
    /// The open map closes; its length.
    EndMap(usize),
}

enum Container<'v, A: Allocator> {
    List(&'v [Value<A>]),
    Map(&'v Map<A>),
}

// Keep the shared cursor outside the enum so a null slice pointer can tag a map.
struct Frame<'v, A: Allocator> {
    container: Container<'v, A>,
    next: usize,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Frame<'static, blaze_own::Alloc<'static>>>() == 24);

/// A value visited depth first; see the module documentation.
pub struct Walk<'v, A: Allocator, S: Allocator + Clone> {
    stack: cap::Vec<Frame<'v, A>>,
    indices: cap::Vec<usize>,
    pending: Option<&'v Value<A>>,
    order: Order,
    scratch: S,
}

impl<A: Allocator, S: Allocator + Clone> Drop for Walk<'_, A, S> {
    fn drop(&mut self) {
        replace_linear(&mut self.stack, cap::Vec::new()).drop_with_fn(&self.scratch, drop);
        replace_linear(&mut self.indices, cap::Vec::new()).drop_with_fn(&self.scratch, drop);
    }
}

impl<'v, A: Allocator, S: Allocator + Clone> Walk<'v, A, S> {
    pub fn new_in(value: &'v Value<A>, order: Order, scratch: S) -> Walk<'v, A, S> {
        Walk { stack: cap::Vec::new(), indices: cap::Vec::new(), pending: Some(value), order, scratch }
    }

    /// How many lists and maps are open.
    pub fn depth(&self) -> usize {
        self.stack.len()
    }

    /// The path to the value visited last (`a.b[3]`, empty at the root), as
    /// [`At::write_into`](crate::At::write_into) writes one.
    pub fn path_into<W: fmt::Write + ?Sized>(&self, out: &mut W) -> fmt::Result {
        self.path_after(out, false)
    }

    /// [`path_into`](Self::path_into) after a prefix: `before` says whether one was written,
    /// so the first key gets its `.`.
    pub fn path_after<W: fmt::Write + ?Sized>(&self, out: &mut W, mut before: bool) -> fmt::Result {
        // In length-first order the permutation stack concatenates the open maps in path order.
        let mut perm = 0usize;
        for Frame { container, next } in self.stack.as_slice() {
            if *next == 0 {
                continue;
            }
            let step = match container {
                Container::List(_) => Step::Index(*next - 1),
                Container::Map(map) => {
                    let (key, _) = self.entry(*map, perm, *next - 1).ok_or(fmt::Error)?;
                    if self.order == Order::LengthFirst {
                        perm += map.len();
                    }
                    Step::Key(key)
                }
            };
            before = write_step(out, step, before)?;
        }
        Ok(())
    }

    fn entry(&self, map: &'v Map<A>, perm: usize, i: usize) -> Option<(&'v str, &'v Value<A>)> {
        match self.order {
            Order::Insertion => map.entry_at(i),
            Order::Sorted => map.sorted_at(i),
            Order::LengthFirst => map.entry_at(*self.indices.as_slice().get(perm.checked_add(i)?)?),
        }
    }

    fn open(&mut self, value: &'v Value<A>) -> Visit<'v, A> {
        let storage = Erased::new(&self.scratch);
        match value {
            Value::List(list) => {
                with alloc = storage.handle() {
                    self.stack.push(Frame { container: Container::List(list.as_slice()), next: 0 });
                }
                Visit::StartList(list.as_slice())
            }
            Value::Map(map) => {
                let perm = self.indices.len();
                with alloc = storage.handle() {
                    if self.order == Order::LengthFirst {
                        self.indices.reserve(map.len());
                        for i in 0..map.len() {
                            self.indices.push(i);
                        }
                        // Only pushes have occurred since recording the old length.
                        let (_, indices) = self.indices.as_mut_slice().split_at_mut(perm);
                        indices.sort_unstable_by_key(|&i| map.entry_at(i).map(|(key, _)| (key.len(), key)));
                    }
                    self.stack.push(Frame { container: Container::Map(map), next: 0 });
                }
                Visit::StartMap(map)
            }
            Value::Null | Value::Bool(_) | Value::Int(_) | Value::Float(_)
            | Value::Text(_) | Value::Bytes(_) => Visit::Leaf(value),
        }
    }
}

impl<'v, A: Allocator, S: Allocator + Clone> Iterator for Walk<'v, A, S> {
    type Item = Visit<'v, A>;

    fn next(&mut self) -> Option<Visit<'v, A>> {
        if let Some(value) = self.pending.take() {
            return Some(self.open(value));
        }
        let order = self.order;
        let Frame { container, next } = self.stack.as_mut_slice().last_mut()?;
        let (visit, pending) = match container {
            Container::List(items) => {
                let items: &'v [Value<A>] = *items;
                match items.get(*next) {
                    Some(item) => {
                        *next += 1;
                        (Visit::Item(*next - 1), Some(item))
                    }
                    None => (Visit::EndList(items.len()), None),
                }
            }
            Container::Map(map) => {
                let map: &'v Map<A> = *map;
                let entry = match order {
                    Order::Insertion => map.entry_at(*next),
                    Order::Sorted => map.sorted_at(*next),
                    Order::LengthFirst => {
                        let perm = self.indices.len() - map.len();
                        self.indices.as_slice().get(perm + *next).and_then(|&i| map.entry_at(i))
                    }
                };
                match entry {
                    Some((key, value)) => {
                        *next += 1;
                        (Visit::Key(*next - 1, key), Some(value))
                    }
                    None => (Visit::EndMap(map.len()), None),
                }
            }
        };
        match pending {
            Some(value) => self.pending = Some(value),
            None => {
                if let Some(Frame { container: Container::Map(map), .. }) = self.stack.pop() {
                    if order == Order::LengthFirst {
                        self.indices.truncate(self.indices.len() - map.len());
                    }
                }
            }
        }
        Some(visit)
    }
}

enum Open<A: Allocator + Clone> {
    List(ArrayBuilder<A>),
    /// A map and the key whose value is due, if one is.
    Map(MapBuilder<A>, Option<String<A>>),
}

enum Root<A: Allocator> {
    Pending,
    Whole(Value<A>),
    AllocFailed,
    Invalid,
}

impl<A: Allocator> From<MapBuildError> for Root<A> {
    fn from(error: MapBuildError) -> Self {
        match error {
            MapBuildError::Alloc(_cause) => Self::AllocFailed,
            MapBuildError::InvalidIndex { index: _index, len: _len } => Self::Invalid,
        }
    }
}

/// A value made from events, its open containers on a stack in `S`. Malformed events or
/// refused allocations invalidate the build. Its `finish` then returns None.
pub struct Build<A: Allocator + Clone, S: Allocator> {
    open: cap::Vec<Open<A>>,
    scratch: S,
    root: Root<A>,
    alloc: A,
}

impl<A: Allocator + Clone, S: Allocator> Drop for Build<A, S> {
    fn drop(&mut self) {
        replace_linear(&mut self.open, cap::Vec::new()).drop_with_fn(&self.scratch, drop);
    }
}

impl<A: Allocator + Clone, S: Allocator> Build<A, S> {
    /// A build of a value in `alloc`, its stack in `scratch`.
    pub fn new_in(alloc: A, scratch: S) -> Build<A, S> {
        Build { open: cap::Vec::new(), scratch, root: Root::Pending, alloc }
    }

    /// The allocator the value is made in.
    pub fn alloc(&self) -> &A {
        &self.alloc
    }

    /// How many lists and maps are open.
    pub fn depth(&self) -> usize {
        self.open.len()
    }

    /// Whether an allocation failed while building this value.
    pub fn alloc_failed(&self) -> bool {
        matches!(self.root, Root::AllocFailed)
    }

    /// A whole value (a scalar, or a container made elsewhere) where one is due.
    pub fn value(&mut self, value: Value<A>) {
        if !self.value_due() {
            return;
        }
        match self.open.as_mut_slice().last_mut() {
            None => self.root = Root::Whole(value),
            Some(Open::List(list)) => {
                if list.try_push_value(value).is_err() {
                    self.root = Root::AllocFailed;
                }
            }
            Some(Open::Map(map, key)) => match key.take() {
                // `key` checked the key is new, or the caller asked the later value to win.
                Some(key) => {
                    if let Err(error) = map.try_insert(key, value) {
                        self.root = Root::from(error);
                    }
                }
                None => self.root = Root::Invalid,
            },
        }
    }

    pub fn start_list(&mut self, capacity: usize) {
        if self.value_due() {
            let list = ArrayBuilder::try_with_capacity(capacity.min(INITIAL_ITEMS), self.alloc.clone());
            self.start(list.map(Open::List));
        }
    }

    pub fn start_map(&mut self, capacity: usize) {
        if self.value_due() {
            let map = MapBuilder::new(capacity, self.alloc.clone());
            self.start(map.map(|map| Open::Map(map, None)));
        }
    }

    fn start(&mut self, frame: Result<Open<A>, blaze_own::AllocFailure>) {
        let storage = Erased::new(&self.scratch);
        let pushed = frame.and_then(|frame| {
            with alloc = storage.handle() { self.open.try_push(frame).map_err(|r| r.why) }
        });
        if pushed.is_err() {
            self.root = Root::AllocFailed;
        }
    }

    fn value_due(&mut self) -> bool {
        if matches!(self.root, Root::AllocFailed | Root::Invalid) {
            return false;
        }
        if !matches!(self.root, Root::Pending) || matches!(self.open.as_slice().last(), Some(Open::Map(_, None))) {
            self.root = Root::Invalid;
            return false;
        }
        true
    }

    /// The next key of the open map; refused, with the insertion index of the first, when the
    /// map has it. An out-of-sequence key or failed build returns `Err(usize::MAX)`,
    /// which cannot be an insertion index.
    pub fn key(&mut self, key: String<A>) -> Result<(), usize> {
        if matches!(self.root, Root::AllocFailed | Root::Invalid) {
            return Err(usize::MAX);
        }
        match self.open.as_mut_slice().last_mut() {
            Some(Open::Map(map, due @ None)) => {
                if let Some(first) = map.position(key.as_str()) {
                    return Err(first);
                }
                *due = Some(key);
                Ok(())
            }
            None | Some(Open::List(_)) | Some(Open::Map(_, Some(_))) => {
                self.root = Root::Invalid;
                Err(usize::MAX)
            }
        }
    }

    /// The next key of the open map, its value to replace an earlier one's under that key.
    pub fn key_last_wins(&mut self, key: String<A>) {
        if matches!(self.root, Root::AllocFailed | Root::Invalid) {
            return;
        }
        match self.open.as_mut_slice().last_mut() {
            Some(Open::Map(_, due @ None)) => *due = Some(key),
            None | Some(Open::List(_)) | Some(Open::Map(_, Some(_))) => {
                self.root = Root::Invalid;
            }
        }
    }

    /// The open list or map closes and takes its place in its parent.
    pub fn end(&mut self) {
        if matches!(self.root, Root::AllocFailed | Root::Invalid) {
            return;
        }
        let value = match self.open.pop() {
            Some(Open::List(list)) => list.build(),
            Some(Open::Map(map, None)) => match map.finish() {
                Ok(map) => Value::Map(map),
                Err(error) => {
                    self.root = Root::from(error);
                    return;
                }
            },
            Some(Open::Map(_, Some(_))) | None => {
                self.root = Root::Invalid;
                return;
            }
        };
        self.value(value);
    }

    /// Whether the top value is whole.
    pub fn is_whole(&self) -> bool {
        self.open.is_empty() && matches!(self.root, Root::Whole(_))
    }

    /// The value, once whole.
    pub fn finish(self) -> Option<Value<A>> {
        let mut build = self;
        match core::mem::replace(&mut build.root, Root::Pending) {
            Root::Whole(value) => Some(value),
            Root::Pending | Root::AllocFailed | Root::Invalid => None,
        }
    }
}
