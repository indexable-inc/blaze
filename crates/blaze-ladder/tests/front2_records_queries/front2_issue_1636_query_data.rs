//! Issue #1636 reproducer: `bevy_ecs 0.19 #[derive(QueryData)] #[query_data(mutable)]`
//! expanded 10-field shape (GATs `Item<'w, 's>` / `Fetch<'w>`, `ReadOnlyQueryData<State = Self::State>`,
//! `Option<&'static C>` / `&'static mut C` / `&'static C` fields, `ReleaseStateQueryData`,
//! RPITIT `iter_access` chaining 10 fields, and 10-element tuple `QueryData` impls).
//!
//! Runs standalone (`#![no_core]` + `Toolchain::none`) through the full front2 pipeline:
//! `blaze-scope` -> `blaze-typeck` (`blaze-solve`) -> `blaze-borrow` -> `blaze-flow`.

use crate::test_assert::Must;
use blaze_build::Panic;
use blaze_ladder::crates::{Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::project::{BodyRef, ProjectWorld};
use blaze_ladder::front2::tables::cost::{Cost, Gauge};
use blaze_ladder::refusal::SourceFile;

const EDITION: &str = "2021";

fn build_query_data_source(n: usize) -> String {
    let mut s = String::new();
    s.push_str(
        r#"#![feature(no_core, lang_items, auto_traits)]
#![no_core]
#![no_main]

#[lang = "sized"]
pub trait Sized {}

#[lang = "copy"]
pub trait Copy {}

pub trait Clone: Sized {
    fn clone(&self) -> Self;
}

pub unsafe auto trait Send {}
pub unsafe auto trait Sync {}

impl Copy for u32 {}
impl Copy for f32 {}
impl Copy for bool {}
impl Clone for u32 { fn clone(&self) -> Self { *self } }
impl Clone for f32 { fn clone(&self) -> Self { *self } }
impl Clone for bool { fn clone(&self) -> Self { *self } }
impl<T: ?Sized> Copy for &T {}
impl<T: ?Sized> Clone for &T { fn clone(&self) -> Self { *self } }

#[lang = "phantom_data"]
pub struct PhantomData<T: ?Sized>;
impl<T: ?Sized> Copy for PhantomData<T> {}
impl<T: ?Sized> Clone for PhantomData<T> { fn clone(&self) -> Self { PhantomData } }

pub enum Option<T> {
    None,
    Some(T),
}
use Option::{None, Some};

impl<T: Copy> Copy for Option<T> {}
impl<T: Clone> Clone for Option<T> {
    fn clone(&self) -> Self {
        match self {
            Some(v) => Some(v.clone()),
            None => None,
        }
    }
}

pub trait Iterator {
    type Item;
    fn next(&mut self) -> Option<Self::Item>;
    fn chain<U: Iterator<Item = Self::Item>>(self, other: U) -> Chain<Self, U>
    where
        Self: Sized,
    {
        Chain { a: self, b: other }
    }
}

pub struct Empty<T>(PhantomData<T>);
pub fn empty<T>() -> Empty<T> { Empty(PhantomData) }
impl<T> Iterator for Empty<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> { None }
}

pub struct Once<T>(Option<T>);
pub fn once<T>(v: T) -> Once<T> { Once(Some(v)) }
impl<T> Iterator for Once<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        None
    }
}

pub struct Chain<A, B> {
    a: A,
    b: B,
}
impl<A, B> Iterator for Chain<A, B>
where
    A: Iterator,
    B: Iterator<Item = A::Item>,
{
    type Item = A::Item;
    fn next(&mut self) -> Option<A::Item> {
        match self.a.next() {
            Some(v) => Some(v),
            None => self.b.next(),
        }
    }
}

pub struct Entity(pub u32);
impl Copy for Entity {}
impl Clone for Entity { fn clone(&self) -> Self { *self } }

pub struct TableRow(pub u32);
impl Copy for TableRow {}
impl Clone for TableRow { fn clone(&self) -> Self { *self } }

pub struct ComponentId(pub u32);
impl Copy for ComponentId {}
impl Clone for ComponentId { fn clone(&self) -> Self { *self } }

pub struct Tick(pub u32);
impl Copy for Tick {}
impl Clone for Tick { fn clone(&self) -> Self { *self } }

pub struct UnsafeWorldCell<'w>(PhantomData<&'w ()>);
impl<'w> Copy for UnsafeWorldCell<'w> {}
impl<'w> Clone for UnsafeWorldCell<'w> { fn clone(&self) -> Self { *self } }

pub struct EcsAccessType<'a>(pub &'a ComponentId);
impl<'a> Copy for EcsAccessType<'a> {}
impl<'a> Clone for EcsAccessType<'a> { fn clone(&self) -> Self { *self } }

pub struct Mut<'w, T: ?Sized> {
    pub value: &'w mut T,
}

pub trait Component: Send + Sync + 'static {}

pub unsafe trait WorldQuery {
    type Fetch<'w>: Clone;
    type State: Send + Sync + Sized;

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort>;

    unsafe fn init_fetch<'w>(
        world: UnsafeWorldCell<'w>,
        state: &Self::State,
        last_run: Tick,
        this_run: Tick,
    ) -> Self::Fetch<'w>;
}

pub unsafe trait QueryData: WorldQuery {
    const IS_READ_ONLY: bool;
    type ReadOnly: ReadOnlyQueryData<State = Self::State>;
    type Item<'w, 's>;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's>;

    unsafe fn fetch<'w, 's>(
        state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        entity: Entity,
        table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>>;

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>>;
}

pub unsafe trait ReadOnlyQueryData: QueryData {}

pub unsafe trait ReleaseStateQueryData: QueryData {
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static>;
}

pub struct ReadFetch<'w, T> {
    ptr: &'w T,
}
impl<'w, T> Clone for ReadFetch<'w, T> {
    fn clone(&self) -> Self { ReadFetch { ptr: self.ptr } }
}

unsafe impl<T: Component> WorldQuery for &T {
    type Fetch<'w> = ReadFetch<'w, T>;
    type State = ComponentId;

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {
        fetch
    }

    unsafe fn init_fetch<'w>(
        _world: UnsafeWorldCell<'w>,
        _state: &Self::State,
        _last_run: Tick,
        _this_run: Tick,
    ) -> Self::Fetch<'w> {
        loop {}
    }
}

unsafe impl<T: Component> QueryData for &T {
    const IS_READ_ONLY: bool = true;
    type ReadOnly = Self;
    type Item<'w, 's> = &'w T;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        item
    }

    unsafe fn fetch<'w, 's>(
        _state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        _entity: Entity,
        _table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        Some(fetch.ptr)
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        once(EcsAccessType(state))
    }
}

unsafe impl<T: Component> ReadOnlyQueryData for &T {}

unsafe impl<T: Component> ReleaseStateQueryData for &T {
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        item
    }
}

pub struct WriteFetch<'w, T> {
    marker: PhantomData<&'w mut T>,
}
impl<'w, T> Clone for WriteFetch<'w, T> {
    fn clone(&self) -> Self { WriteFetch { marker: PhantomData } }
}

unsafe impl<T: Component> WorldQuery for &mut T {
    type Fetch<'w> = WriteFetch<'w, T>;
    type State = ComponentId;

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {
        fetch
    }

    unsafe fn init_fetch<'w>(
        _world: UnsafeWorldCell<'w>,
        _state: &Self::State,
        _last_run: Tick,
        _this_run: Tick,
    ) -> Self::Fetch<'w> {
        WriteFetch { marker: PhantomData }
    }
}

unsafe impl<T: Component> QueryData for &mut T {
    const IS_READ_ONLY: bool = false;
    type ReadOnly = &'static T;
    type Item<'w, 's> = Mut<'w, T>;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        item
    }

    unsafe fn fetch<'w, 's>(
        _state: &'s Self::State,
        _fetch: &mut Self::Fetch<'w>,
        _entity: Entity,
        _table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        None
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        once(EcsAccessType(state))
    }
}

unsafe impl<T: Component> ReleaseStateQueryData for &mut T {
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        item
    }
}

pub struct OptionFetch<'w, T: WorldQuery> {
    fetch: T::Fetch<'w>,
    matches: bool,
}
impl<'w, T: WorldQuery> Clone for OptionFetch<'w, T> {
    fn clone(&self) -> Self {
        OptionFetch { fetch: self.fetch.clone(), matches: self.matches }
    }
}

unsafe impl<T: WorldQuery> WorldQuery for Option<T> {
    type Fetch<'w> = OptionFetch<'w, T>;
    type State = T::State;

    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {
        OptionFetch { fetch: T::shrink_fetch(fetch.fetch), matches: fetch.matches }
    }

    unsafe fn init_fetch<'w>(
        world: UnsafeWorldCell<'w>,
        state: &Self::State,
        last_run: Tick,
        this_run: Tick,
    ) -> Self::Fetch<'w> {
        OptionFetch {
            fetch: T::init_fetch(world, state, last_run, this_run),
            matches: false,
        }
    }
}

unsafe impl<T: QueryData> QueryData for Option<T> {
    const IS_READ_ONLY: bool = T::IS_READ_ONLY;
    type ReadOnly = Option<T::ReadOnly>;
    type Item<'w, 's> = Option<T::Item<'w, 's>>;

    fn shrink<'wlong: 'wshort, 'wshort, 's>(
        item: Self::Item<'wlong, 's>,
    ) -> Self::Item<'wshort, 's> {
        match item {
            Some(v) => Some(T::shrink(v)),
            None => None,
        }
    }

    unsafe fn fetch<'w, 's>(
        state: &'s Self::State,
        fetch: &mut Self::Fetch<'w>,
        entity: Entity,
        table_row: TableRow,
    ) -> Option<Self::Item<'w, 's>> {
        if fetch.matches {
            Some(T::fetch(state, &mut fetch.fetch, entity, table_row))
        } else {
            Some(None)
        }
    }

    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {
        T::iter_access(state)
    }
}

unsafe impl<T: ReadOnlyQueryData> ReadOnlyQueryData for Option<T> {}

unsafe impl<T: ReleaseStateQueryData> ReleaseStateQueryData for Option<T> {
    fn release_state<'w>(item: Self::Item<'w, '_>) -> Self::Item<'w, 'static> {
        match item {
            Some(v) => Some(T::release_state(v)),
            None => None,
        }
    }
}

"#,
    );

    // Components C1..=CN
    for i in 1..=n {
        s.push_str(&format!("pub struct C{i}(pub f32);\nimpl Component for C{i} {{}}\n"));
    }

    let field_ty = |i: usize| -> String {
        match i % 3 {
            0 => format!("&'static C{i}"),
            1 => format!("Option<&'static C{i}>"),
            _ => format!("&'static mut C{i}"),
        }
    };

    // Expanded #[derive(QueryData)] #[query_data(mutable)] pub struct Big
    s.push_str("\npub struct Big {\n");
    for i in 1..=n {
        s.push_str(&format!("    pub f{i}: {},\n", field_ty(i)));
    }
    s.push_str("}\n\n");

    // BigReadOnly
    s.push_str("pub struct BigReadOnly {\n");
    for i in 1..=n {
        s.push_str(&format!("    pub f{i}: <{} as QueryData>::ReadOnly,\n", field_ty(i)));
    }
    s.push_str("}\n\n");

    // BigItem<'w, 's>
    s.push_str("pub struct BigItem<'__w, '__s> {\n");
    for i in 1..=n {
        s.push_str(&format!("    pub f{i}: <{} as QueryData>::Item<'__w, '__s>,\n", field_ty(i)));
    }
    s.push_str("}\n\n");

    // BigReadOnlyItem<'w, 's>
    s.push_str("pub struct BigReadOnlyItem<'__w, '__s> {\n");
    for i in 1..=n {
        s.push_str(&format!(
            "    pub f{i}: <<{} as QueryData>::ReadOnly as QueryData>::Item<'__w, '__s>,\n",
            field_ty(i)
        ));
    }
    s.push_str("}\n\n");

    // BigFetch<'w>
    s.push_str("pub struct BigFetch<'__w> {\n");
    for i in 1..=n {
        s.push_str(&format!("    f{i}: <{} as WorldQuery>::Fetch<'__w>,\n", field_ty(i)));
    }
    s.push_str("}\n");
    s.push_str("impl<'__w> Clone for BigFetch<'__w> {\n    fn clone(&self) -> Self {\n        BigFetch {\n");
    for i in 1..=n {
        s.push_str(&format!("            f{i}: self.f{i}.clone(),\n"));
    }
    s.push_str("        }\n    }\n}\n\n");

    // BigReadOnlyFetch<'w>
    s.push_str("pub struct BigReadOnlyFetch<'__w> {\n");
    for i in 1..=n {
        s.push_str(&format!(
            "    f{i}: <<{} as QueryData>::ReadOnly as WorldQuery>::Fetch<'__w>,\n",
            field_ty(i)
        ));
    }
    s.push_str("}\n");
    s.push_str("impl<'__w> Clone for BigReadOnlyFetch<'__w> {\n    fn clone(&self) -> Self {\n        BigReadOnlyFetch {\n");
    for i in 1..=n {
        s.push_str(&format!("            f{i}: self.f{i}.clone(),\n"));
    }
    s.push_str("        }\n    }\n}\n\n");

    // BigState
    s.push_str("pub struct BigState {\n");
    for i in 1..=n {
        s.push_str(&format!("    f{i}: <{} as WorldQuery>::State,\n", field_ty(i)));
    }
    s.push_str("}\n\n");

    // WorldQuery for Big
    s.push_str(
        "unsafe impl WorldQuery for Big {\n    type Fetch<'__w> = BigFetch<'__w>;\n    type State = BigState;\n\n",
    );
    s.push_str("    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {\n        BigFetch {\n");
    for i in 1..=n {
        s.push_str(&format!("            f{i}: <{} as WorldQuery>::shrink_fetch(fetch.f{i}),\n", field_ty(i)));
    }
    s.push_str("        }\n    }\n\n");
    s.push_str("    unsafe fn init_fetch<'__w>(world: UnsafeWorldCell<'__w>, state: &Self::State, last_run: Tick, this_run: Tick) -> Self::Fetch<'__w> {\n        BigFetch {\n");
    for i in 1..=n {
        s.push_str(&format!(
            "            f{i}: <{} as WorldQuery>::init_fetch(world, &state.f{i}, last_run, this_run),\n",
            field_ty(i)
        ));
    }
    s.push_str("        }\n    }\n}\n\n");

    // QueryData for Big
    s.push_str(
        "unsafe impl QueryData for Big {\n    const IS_READ_ONLY: bool = false;\n    type ReadOnly = BigReadOnly;\n    type Item<'__w, '__s> = BigItem<'__w, '__s>;\n\n",
    );
    s.push_str("    fn shrink<'wlong: 'wshort, 'wshort, '__s>(item: Self::Item<'wlong, '__s>) -> Self::Item<'wshort, '__s> {\n        BigItem {\n");
    for i in 1..=n {
        s.push_str(&format!("            f{i}: <{} as QueryData>::shrink(item.f{i}),\n", field_ty(i)));
    }
    s.push_str("        }\n    }\n\n");
    s.push_str("    unsafe fn fetch<'__w, '__s>(state: &'__s Self::State, fetch: &mut Self::Fetch<'__w>, entity: Entity, table_row: TableRow) -> Option<Self::Item<'__w, '__s>> {\n");
    for i in 1..=n {
        s.push_str(&format!(
            "        let f{i} = match <{} as QueryData>::fetch(&state.f{i}, &mut fetch.f{i}, entity, table_row) {{ Some(v) => v, None => return None }};\n",
            field_ty(i)
        ));
    }
    s.push_str("        Some(BigItem {\n");
    for i in 1..=n {
        s.push_str(&format!("            f{i},\n"));
    }
    s.push_str("        })\n    }\n\n");
    s.push_str("    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {\n        empty()\n");
    for i in 1..=n {
        s.push_str(&format!(
            "            .chain(<{} as QueryData>::iter_access(&state.f{i}))\n",
            field_ty(i)
        ));
    }
    s.push_str("    }\n}\n\n");

    // WorldQuery + QueryData + ReadOnlyQueryData for BigReadOnly
    s.push_str(
        "unsafe impl WorldQuery for BigReadOnly {\n    type Fetch<'__w> = BigReadOnlyFetch<'__w>;\n    type State = BigState;\n\n",
    );
    s.push_str("    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {\n        BigReadOnlyFetch {\n");
    for i in 1..=n {
        s.push_str(&format!(
            "            f{i}: <<{} as QueryData>::ReadOnly as WorldQuery>::shrink_fetch(fetch.f{i}),\n",
            field_ty(i)
        ));
    }
    s.push_str("        }\n    }\n\n");
    s.push_str("    unsafe fn init_fetch<'__w>(world: UnsafeWorldCell<'__w>, state: &Self::State, last_run: Tick, this_run: Tick) -> Self::Fetch<'__w> {\n        BigReadOnlyFetch {\n");
    for i in 1..=n {
        s.push_str(&format!(
            "            f{i}: <<{} as QueryData>::ReadOnly as WorldQuery>::init_fetch(world, &state.f{i}, last_run, this_run),\n",
            field_ty(i)
        ));
    }
    s.push_str("        }\n    }\n}\n\n");

    s.push_str(
        "unsafe impl QueryData for BigReadOnly {\n    const IS_READ_ONLY: bool = true;\n    type ReadOnly = Self;\n    type Item<'__w, '__s> = BigReadOnlyItem<'__w, '__s>;\n\n",
    );
    s.push_str("    fn shrink<'wlong: 'wshort, 'wshort, '__s>(item: Self::Item<'wlong, '__s>) -> Self::Item<'wshort, '__s> {\n        BigReadOnlyItem {\n");
    for i in 1..=n {
        s.push_str(&format!(
            "            f{i}: <<{} as QueryData>::ReadOnly as QueryData>::shrink(item.f{i}),\n",
            field_ty(i)
        ));
    }
    s.push_str("        }\n    }\n\n");
    s.push_str("    unsafe fn fetch<'__w, '__s>(state: &'__s Self::State, fetch: &mut Self::Fetch<'__w>, entity: Entity, table_row: TableRow) -> Option<Self::Item<'__w, '__s>> {\n");
    for i in 1..=n {
        s.push_str(&format!(
            "        let f{i} = match <<{} as QueryData>::ReadOnly as QueryData>::fetch(&state.f{i}, &mut fetch.f{i}, entity, table_row) {{ Some(v) => v, None => return None }};\n",
            field_ty(i)
        ));
    }
    s.push_str("        Some(BigReadOnlyItem {\n");
    for i in 1..=n {
        s.push_str(&format!("            f{i},\n"));
    }
    s.push_str("        })\n    }\n\n");
    s.push_str("    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {\n        empty()\n");
    for i in 1..=n {
        s.push_str(&format!(
            "            .chain(<<{} as QueryData>::ReadOnly as QueryData>::iter_access(&state.f{i}))\n",
            field_ty(i)
        ));
    }
    s.push_str("    }\n}\n\n");
    s.push_str("unsafe impl ReadOnlyQueryData for BigReadOnly {}\n\n");

    // ReleaseStateQueryData for Big and BigReadOnly
    s.push_str("unsafe impl ReleaseStateQueryData for Big {\n    fn release_state<'__w>(item: Self::Item<'__w, '_>) -> Self::Item<'__w, 'static> {\n        BigItem {\n");
    for i in 1..=n {
        s.push_str(&format!("            f{i}: <{} as ReleaseStateQueryData>::release_state(item.f{i}),\n", field_ty(i)));
    }
    s.push_str("        }\n    }\n}\n\n");

    // Query and touch
    s.push_str(
        r#"
pub struct Query<'w, 's, D: QueryData> {
    state: &'s D::State,
    fetch: D::Fetch<'w>,
}

impl<'w, 's, D: QueryData> Query<'w, 's, D> {
    pub fn get_item(&mut self) -> Option<D::Item<'_, 's>> {
        let mut f = D::shrink_fetch(self.fetch.clone());
        unsafe { D::fetch(self.state, &mut f, Entity(0), TableRow(0)) }
    }
}

pub fn touch<'w, 's>(mut q: Query<'w, 's, Big>) {
    if let Some(item) = q.get_item() {
        let _ = &item.f1;
    }
}

pub fn touch_bad_option_static_control() -> Option<&'static C1> {
    let local = C1(1.0);
    Some(&local)
}

pub fn main() {}
"#,
    );

    s
}

#[test]
fn issue_1636_bevy_query_data_10_and_29_fields_typecheck_and_borrow_check() {
    struct NoopGauge;
    impl Gauge for NoopGauge {
        fn now_ns(&self) -> u64 {
            0
        }
        fn bytes(&self) -> u64 {
            0
        }
    }

    for n in [10usize, 29] {
        let mut source = build_query_data_source(n);
        // Add 2..=10 element tuple `WorldQuery` / `QueryData` / `ReadOnlyQueryData` impls.
        for arity in 2..=10usize {
            let ps: Vec<String> = (0..arity).map(|i| format!("F{i}")).collect();
            let tup = format!("({})", ps.join(", "));
            let wq_bounds: Vec<String> = (0..arity).map(|i| format!("F{i}: WorldQuery")).collect();
            let qd_bounds: Vec<String> = (0..arity).map(|i| format!("F{i}: QueryData")).collect();
            let ro_bounds: Vec<String> = (0..arity).map(|i| format!("F{i}: ReadOnlyQueryData")).collect();
            let fetches: Vec<String> = (0..arity).map(|i| format!("F{i}::Fetch<'__w>")).collect();
            let states: Vec<String> = (0..arity).map(|i| format!("F{i}::State")).collect();
            let ros: Vec<String> = (0..arity).map(|i| format!("F{i}::ReadOnly")).collect();
            let items: Vec<String> = (0..arity).map(|i| format!("F{i}::Item<'__w, '__s>")).collect();
            let shrink_fetches: Vec<String> = (0..arity).map(|i| format!("F{i}::shrink_fetch(fetch.{i})")).collect();
            let init_fetches: Vec<String> = (0..arity).map(|i| format!("F{i}::init_fetch(world, &state.{i}, last_run, this_run)")).collect();
            let shrinks: Vec<String> = (0..arity).map(|i| format!("F{i}::shrink(item.{i})")).collect();
            let fetches_let: String = (0..arity)
                .map(|i| format!("        let f{i} = match F{i}::fetch(&state.{i}, &mut fetch.{i}, entity, table_row) {{ Some(v) => v, None => return None }};\n"))
                .collect();
            let fetches_ret: Vec<String> = (0..arity).map(|i| format!("f{i}")).collect();
            let chains: String = (0..arity).map(|i| format!(".chain(F{i}::iter_access(&state.{i}))")).collect();
            source.push_str(&format!(
                "unsafe impl<{wq}> WorldQuery for {tup} {{\n    type Fetch<'__w> = ({fetches});\n    type State = ({states});\n    fn shrink_fetch<'wlong: 'wshort, 'wshort>(fetch: Self::Fetch<'wlong>) -> Self::Fetch<'wshort> {{ ({sf}) }}\n    unsafe fn init_fetch<'__w>(world: UnsafeWorldCell<'__w>, state: &Self::State, last_run: Tick, this_run: Tick) -> Self::Fetch<'__w> {{ ({inf}) }}\n}}\n",
                wq = wq_bounds.join(", "),
                fetches = fetches.join(", "),
                states = states.join(", "),
                sf = shrink_fetches.join(", "),
                inf = init_fetches.join(", "),
            ));
            source.push_str(&format!(
                "unsafe impl<{qd}> QueryData for {tup} {{\n    const IS_READ_ONLY: bool = false;\n    type ReadOnly = ({ros});\n    type Item<'__w, '__s> = ({items});\n    fn shrink<'wlong: 'wshort, 'wshort, '__s>(item: Self::Item<'wlong, '__s>) -> Self::Item<'wshort, '__s> {{ ({sh}) }}\n    unsafe fn fetch<'__w, '__s>(state: &'__s Self::State, fetch: &mut Self::Fetch<'__w>, entity: Entity, table_row: TableRow) -> Option<Self::Item<'__w, '__s>> {{\n{fl}        Some(({fr}))\n    }}\n    fn iter_access(state: &Self::State) -> impl Iterator<Item = EcsAccessType<'_>> {{ empty(){chains} }}\n}}\n",
                qd = qd_bounds.join(", "),
                ros = ros.join(", "),
                items = items.join(", "),
                sh = shrinks.join(", "),
                fl = fetches_let,
                fr = fetches_ret.join(", "),
            ));
            source.push_str(&format!("unsafe impl<{ro}> ReadOnlyQueryData for {tup} {{}}\n", ro = ro_bounds.join(", ")));
        }
        source.push_str(
            r#"
pub fn touch_tuple<'w, 's>(
    mut q: Query<'w, 's, (
        Option<&'static C1>,
        &'static mut C2,
        &'static C3,
        Option<&'static C4>,
        &'static mut C5,
        &'static C6,
        Option<&'static C7>,
        &'static mut C8,
        &'static C9,
        Option<&'static C10>,
    )>,
) {
    if let Some(item) = q.get_item() {
        let _ = &item.0;
    }
}
"#,
        );

        let alloc = blaze_own::testing::heap().alloc();
        let tc = Toolchain::none(alloc);
        let root = "/qd/src/main.rs";
        let files = [(root.to_owned(), source.clone())];
        let user = UserCrate {
            name: "qd",
            dir: "/qd/",
            root,
            files: &files,
            edition: edition::PackageEdition::of_manifest(EDITION).must("2021"),
            panic: Panic::Abort,
        };
        let inputs = Inputs::new(&user, &tc).must("inputs");
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).must("resolve");
        let sources = [SourceFile { path: "src/main.rs", text: &source }];
        let frame = blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer).must("frame");
        let gauge = NoopGauge;
        let cost = Cost::new(&gauge);
        let mut world = ProjectWorld::new(&names, &frame, &sources, alloc).must("world");
        world.set_cost(Some(&cost));
        let bodies = world.bodies(alloc);

        // Part B: every body of the N-field QueryData + 2..=10 tuple impl crate typechecks clean
        // with zero cycle reruns and bounded solver frames.
        for &(body, _) in &bodies {
            let label = match body {
                BodyRef::Free(k) => names.item_text(k).and_then(|t| t.name).unwrap_or("?").to_string(),
                BodyRef::Member { container, name, .. } => {
                    let c = names.item_text(container).map(|t| t.text.lines().next().unwrap_or("?")).unwrap_or("?");
                    format!("{c}::{name}")
                }
            };
            let v = world.check(body, alloc);
            assert!(v.is_clean(), "N={n} {label} typecheck must be clean: {v:?}");
        }
        let total = cost.spent();
        assert_eq!(total.solve.stats.reruns, 0, "N={n}: expected 0 solver cycle reruns");
        assert!(
            total.solve.stats.frames <= 25_000,
            "N={n}: expected <= 25,000 total solver frames across all {} bodies, got {}",
            bodies.len(),
            total.solve.stats.frames,
        );

        // Part A: borrow-check `touch`, `touch_tuple`, `Big::*`, `Option<T>::*`, `&T::fetch`,
        // `&mut T::shrink_fetch` (zero false E0515), plus negative control (must emit E0515).
        for name in ["touch", "touch_tuple", "touch_bad_option_static_control"] {
            let b = bodies
                .iter()
                .find_map(|&(body, _)| {
                    let BodyRef::Free(k) = body else { return None };
                    (names.item_text(k).and_then(|t| t.name) == Some(name)).then_some(body)
                })
                .unwrap_or_else(|| panic!("missing body {name}"));
            let (types, borrows) = world.check_borrows(b, alloc);
            assert!(types.is_clean(), "N={n} {name} types: {types:?}");
            if name == "touch_bad_option_static_control" {
                assert!(
                    borrows.findings.iter().any(|d| d.code == "E0515"),
                    "CONTROL N={n} {name} must emit E0515: {borrows:?}"
                );
            } else {
                assert!(borrows.is_clean(), "N={n} {name} borrows must be clean: {borrows:?}");
            }
        }
        if n == 10 {
            let mut checked_members = 0usize;
            for &(body, _) in &bodies {
                if let BodyRef::Member { container, name, .. } = body {
                    let head = names.item_text(container).map(|t| t.text.lines().next().unwrap_or("")).unwrap_or("");
                    let is_target = (head == "unsafe impl QueryData for Big {"
                        && matches!(name, "fetch" | "shrink" | "iter_access"))
                        || (head == "unsafe impl WorldQuery for Big {" && name == "init_fetch")
                        || (head == "unsafe impl ReleaseStateQueryData for Big {" && name == "release_state")
                        || (head == "unsafe impl<T: QueryData> QueryData for Option<T> {" && matches!(name, "fetch" | "shrink"))
                        || (head == "unsafe impl<T: Component> WorldQuery for &mut T {" && name == "shrink_fetch")
                        || (head == "unsafe impl<T: Component> QueryData for &T {" && name == "fetch");
                    if is_target {
                        checked_members += 1;
                        let (types, borrows) = world.check_borrows(body, alloc);
                        assert!(types.is_clean(), "{head}::{name} types: {types:?}");
                        assert!(borrows.is_clean(), "{head}::{name} borrows must be clean (no false E0515): {borrows:?}");
                    }
                }
            }
            assert_eq!(checked_members, 9, "expected to borrow-check all 9 core QueryData methods");
        }
    }
}
