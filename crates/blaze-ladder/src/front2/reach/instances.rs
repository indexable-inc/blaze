//! The impl fns the reach walk's trait fns resolve to where no body's call names one (reach.rs's
//! rounds), asked at the self types the walk meets: never every trait fn times every shape.
//!
//! THE QUESTION. A call of a trait's fn on a type parameter, on a projection, or at arguments
//! holding one below the top (`Target::AtInstance`), or on `dyn Trait` (`Target::AtObject`),
//! names no impl at its site; nor do the calls the builder makes on its own (drop glue's
//! `Drop::drop`, an overloaded index or dereference, `.await`'s `Future::poll`). The question
//! the walk answers for each is: for this trait fn and a self type the walk met, which impl's fn
//! is the callee. The walk is at fn grain: a generic body is checked once, in its own env, with
//! no instance's arguments, and every instance's self type is built from types the reached
//! bodies write; so a self type "met" by a trait fn is a shape the reached bodies' types hold AT
//! WHICH THE TRAIT HAS AN IMPL (the question at any other shape answers nothing an instance can
//! call but the blanket impls, and those are the answer at `Shape::Param`). A trait fn met only
//! on `dyn Trait` meets the types coerced to a `dyn` (an `Unsize` step of a reached body); its
//! vtable is made where the object is, from the coerced type.
//!
//! WHAT WAS ASKED BEFORE. The walk asked `ImplsOf(trait, shape)` for every trait fn reached at
//! an instance times every shape any checked body's types hold, keyed by the trait, the fn's
//! NAME as a string and the shape, kept to the walk's end: 1.8 million pairs, 457 MB, on a hello
//! world (port27/hello-1116/TABLES-NOTES.md, "Peak attribution", holder 1), and the answers
//! filled most of the buckets' answer cache (holder 2).
//!
//! NOW. A pair is `(the trait fn's own key, a shape)`: no string. For a trait fn met at an
//! instance or by the builder the shapes asked are `Param` (the blanket impls) and each shape a
//! reached body holds at which the impl index files an impl of the trait, or an impl whose trait
//! path was not read, or (read once the `Param` question lowered them) an impl filed under no
//! shape whose lowered header is an impl of the trait. Every other shape's answer is a subset of
//! the `Param` answer's (`Buckets::answer`: a blanket fits every shape; a concrete self type
//! fits its own shape alone), so the reached set is the one the product reached. Two classes
//! ask at every met shape, named: a trait whose `Param` question is a gap (a failed candidate
//! is admitted at `Param` and may be left out by a narrower shape's home, whose answer then
//! holds blankets the gap hid), and an impl index filed lazily (`Buckets::lazy`: its buckets are
//! not the whole library). A trait fn met only on `dyn` asks the shapes coerced to a `dyn`,
//! unless a coercion to a `dyn` whose principal is the trait or names it among its supertraits
//! came from a type the site does not know (a type parameter: `impl<E: Error> From<E> for
//! Box<dyn Error>`), which makes the trait's fn asked as at an instance.
//!
//! The set of pairs asked is the set met; each answer is the buckets' own (asked again, it is a
//! lookup), and nothing else is kept.

use std::alloc::Global;
use std::boxed::Box;
use std::format;
use std::vec::Vec;

use blaze_hash::HashMap;
use blaze_hash::cap::{Map, Set};
use blaze_own::{Alloc, cap::{String, Vec as CapVec}};
use blaze_typeck::{self as tc, Checked, ItemKey, PNode, PTy, Shape};

mod slots;

use self::slots::{IN_TABLE, Tables};
use super::{AMBIENT, Census, Reached, note_edges};
use crate::front2::back_needs::BackNeeds;
use crate::front2::buckets::shape_of;
use crate::front2::check::{Records, answer_impls};
use crate::front2::fill::want_of_key;
use crate::front2::keys::{KeyClash, MemberKind, Origin, checker_of};
use crate::guarded::{Covariant, OwnedVec, dedup_sorted, guard};

/// The most type nodes one coercion's source and target are walked through together (rule 18):
/// a type the checker wrote is far smaller; past it the coercion is read as from a type the
/// site does not know (every `dyn` trait's fn then asked as at an instance), never dropped.
const MOST_COERCE_STEPS: usize = 4096;

/// The most traits an open principal's supertrait closure holds (rule 18); past it every trait
/// fn met on `dyn` is asked as at an instance.
const MOST_SUPERTRAITS: usize = 1024;

/// How a trait fn was met: bits of [`Met::how`].
const AT_INSTANCE: u8 = 1;
const AT_OBJECT: u8 = 2;
const BY_BUILDER: u8 = 4;

/// One trait fn the round asks about.
struct Met {
    trait_: ItemKey,
    /// The trait fn's own key: the pair's key, and the source of each edge it queues (but a
    /// builder's question, queued from [`AMBIENT`]).
    f: ItemKey,
    /// Its name, to find each answering impl's fn of that name (read for this round only).
    name: Covariant<'static, String>,
    how: u8,
}

/// What the `Param` question of a trait left: a gap, or the shapes of the impls filed under no
/// shape whose lowered header is an impl of the trait.
enum AtParam {
    Gap,
    Lowered(Covariant<'static, CapVec<Shape>>),
}

/// The unsizing coercions to a `dyn` the walk met: the shapes coerced, and the principals of the
/// coercions whose source type the site does not know.
pub(super) struct Coerced {
    shapes: Covariant<'static, Set<Shape>>,
    /// Each `(principal, shape)` coerced: a table the program makes, whose every slot is reached
    /// at the shape (slots.rs).
    tables: Covariant<'static, Set<(ItemKey, Shape)>>,
    /// The principal of every `dyn` the read bodies' types hold: the tables whose slots are
    /// asked as at an instance when a coercion could not be read (`open_all`).
    named: HashMap<ItemKey, (), Global>,
    open: Covariant<'static, CapVec<ItemKey>>,
    /// A coercion that could not be read (a type the record does not hold, the step bound):
    /// every trait fn met on `dyn` is asked as at an instance.
    open_all: bool,
}

impl Default for Coerced {
    fn default() -> Self {
        let alloc = Alloc::global();
        Self {
            shapes: Covariant::new(Set::new(), alloc),
            tables: Covariant::new(Set::new(), alloc),
            named: HashMap::new_in(Global),
            open: Covariant::new(CapVec::new(), alloc),
            open_all: false,
        }
    }
}

impl Coerced {
    /// Reads every `Unsize` step of `c`: its source is the step before it on the same
    /// expression, else the expression's own type (columns.rs `Adjusts`: each expression's
    /// steps are consecutive and in order). The source and target are walked together through
    /// references, raw pointers and one ADT's arguments (`Box<T>` to `Box<dyn Tr>`, nested:
    /// rules/coerce_nested.rs) to the `dyn` the target holds.
    pub(super) fn read(&mut self, c: &Checked<'_>) {
        let t = c.types.view();
        slots::name_principals(t, &mut self.named);
        let exprs = c.adjusts.column::<0>();
        let kinds = c.adjusts.column::<1>();
        let tys = c.adjusts.column::<2>();
        let alloc = Alloc::global();
        let mut pairs = guard(CapVec::new(), alloc);
        let pairs = &mut pairs.0;
        let mut previous = None;
        for ((&expr, &ty), kind) in exprs.iter().zip(tys).zip(kinds) {
            let prior = previous.replace((expr, ty));
            if !matches!(kind, tc::AdjustKind::Unsize) {
                continue;
            }
            let source = match prior {
                Some((last, source)) if last == expr => Some(source),
                Some(_) | None => usize::try_from(expr.0).ok().and_then(|i| c.expr_ty.get(i)).copied(),
            };
            let Some(source) = source else {
                self.open_all = true;
                continue;
            };
            pairs.clear();
            with alloc = alloc {
                pairs.push((source, ty));
            }
            let mut steps = 0;
            while let Some((from, to)) = pairs.pop() {
                steps += 1;
                let (Some(a), Some(b)) = (t.get(from), t.get(to)) else {
                    self.open_all = true;
                    break;
                };
                if steps > MOST_COERCE_STEPS {
                    self.open_all = true;
                    break;
                }
                match (a, b) {
                    // An upcast: the vtable is made from the one the object holds, whose types
                    // were read where that object was made.
                    (PNode::Dynamic(_), PNode::Dynamic(_)) => {}
                    (_, PNode::Dynamic(l)) => match (shape_of(t, from), tc::object_principal(t, *l)) {
                        (Some(s), p) => with alloc = alloc {
                            self.shapes.insert(s);
                            if let Some(p) = p {
                                self.tables.insert((p, s));
                            }
                        },
                        (None, Some(p)) => with alloc = alloc { self.open.push(p) },
                        // A `dyn` of auto traits alone has no method in its vtable (the
                        // Reference, "Auto traits": they have no associated items): no trait fn
                        // is called through it.
                        (None, None) => {}
                    },
                    (PNode::Ref(_, x) | PNode::Ptr(_, x), PNode::Ref(_, y) | PNode::Ptr(_, y)) =>
                        with alloc = alloc { pairs.push((*x, *y)) },
                    (PNode::Adt(ka, la), PNode::Adt(kb, lb)) if ka == kb => match (t.list(*la), t.list(*lb)) {
                        (Ok(xs), Ok(ys)) if xs.len() == ys.len() => {
                            with alloc = alloc {
                                pairs.extend_from_iter(xs.iter().copied().zip(ys.iter().copied()));
                            }
                        }
                        (Ok(_), Ok(_)) | (Err(_), _) | (Ok(_), Err(_)) => {
                            self.open_all = true;
                            break;
                        }
                    },
                    // No `dyn` below: a slice's unsizing (`[T; N]` to `[T]`), or a part the two
                    // sides share.
                    (_, PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                        | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                        | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                        | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                        | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                        | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                        | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::ExTrait(..)
                        | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_)) => {}
                }
            }
        }
    }
}

/// The trait fns met at an instance, on `dyn` and by the builder, and the pairs asked of them.
pub(super) struct Instances {
    /// The `(trait fn, shape)` pairs asked: exactly the pairs met.
    asked: Covariant<'static, Set<(ItemKey, Shape)>>,
    /// Each shape a reached body's types hold (and `Param`).
    shapes: Covariant<'static, Set<Shape>>,
    /// The trait fns decided at the site ([`Reached::AtInstance`], [`Reached::AtObject`]) and
    /// not walked as a body yet. Remember the source already followed for auto hooks.
    pub(super) declared: HashMap<ItemKey, Option<ItemKey>, Global>,
    /// A failed filing can have the same key as an already walked function.
    key_failures: OwnedVec<'static, KeyClash>,
    /// Every trait fn a call site decided at an instance or on `dyn` (bits of [`Met::how`]),
    /// kept for the whole walk whatever became of the fn's census row. A PROVIDED trait fn is
    /// also a body (a concrete call whose impl leaves it out runs it, the Reference, Traits,
    /// "Associated functions"): walked as one, it is in `seen`, so a later site deciding it at
    /// an instance is dropped by the walk's pop, and an earlier site's `AtInstance` row is
    /// replaced by `Checked`. Read from the census alone, such a fn was never asked at its
    /// instances' shapes, and the impls overriding it were never reached (hello's stubs 15 and
    /// 220: `integer_min`/`integer_max` at `usize` reach `<impl PartialOrd for usize>::lt`;
    /// core calls `PartialOrd::lt` as a body through every derived `PartialOrd`).
    decided: Covariant<'static, Map<ItemKey, u8>>,
    /// How many of the census's bodies (and whether `firsts`) were read already.
    bodies_read: usize,
    first_read: bool,
    /// The impl index by trait: the shapes of its filed buckets, sorted; made from
    /// `by_trait_of` filed buckets ([`super::super::buckets::Buckets::trait_buckets`]).
    by_trait: Covariant<'static, Map<ItemKey, Covariant<'static, CapVec<Shape>>>>,
    by_trait_of: Option<usize>,
    /// The shapes holding an impl whose trait path was not read, sorted.
    unread_shapes: Covariant<'static, CapVec<Shape>>,
    at_param: Covariant<'static, Map<ItemKey, AtParam>>,
    coerced: Coerced,
    /// The slots of the tables the coercions make (slots.rs).
    tables: Tables,
}

impl Default for Instances {
    fn default() -> Self {
        let alloc = Alloc::global();
        Self {
            asked: Covariant::new(Set::new(), alloc),
            shapes: Covariant::new(Set::new(), alloc),
            declared: HashMap::new_in(Global),
            key_failures: OwnedVec::new_in(alloc),
            decided: Covariant::new(Map::new(), alloc),
            bodies_read: 0,
            first_read: false,
            by_trait: Covariant::new(Map::new(), alloc),
            by_trait_of: None,
            unread_shapes: Covariant::new(CapVec::new(), alloc),
            at_param: Covariant::new(Map::new(), alloc),
            coerced: Coerced::default(),
            tables: Tables::default(),
        }
    }
}

impl Instances {
    /// Notes `k` popped from the work list with the outcome `decided` at its site: a trait fn
    /// decided at an instance or on `dyn` is asked about in every round from now on
    /// ([`Instances::decided`]), whether or not the walk files this row.
    pub(super) fn note_decided(&mut self, k: ItemKey, decided: Option<&Reached>) {
        let how = match decided {
            Some(Reached::AtInstance) => AT_INSTANCE,
            Some(Reached::AtObject) => AT_OBJECT,
            Some(Reached::Checked | Reached::NoBody | Reached::Ctor | Reached::Failed { .. }) | None => return,
        };
        match (*self.decided).get_mut(&k) {
            Some(h) => *h |= how,
            None => with alloc = Alloc::global() {
                self.decided.insert(k, how);
            },
        }
    }

    pub(super) fn key_failure(&mut self, clash: KeyClash) {
        if !self.key_failures.iter().any(|old| old.key == clash.key) {
            self.key_failures.push_in(clash);
        }
    }

    /// Publish failures after the walk so neither visit deduplication nor a
    /// provided method replacing a declaration can discard a filing error.
    pub(super) fn finish(self, census: &mut Census<'_>) {
        for clash in self.key_failures.into_items() {
            let failed = Reached::Failed {
                class: Box::from(clash.reason()), detail: format!("{clash}").into_boxed_str(), refusal: None,
            };
            if let Some((_, outcome)) = census.fns.iter_mut().find(|(k, _)| *k == clash.key) {
                *outcome = failed;
            } else if census.fns.len() >= census.cap {
                census.capped = true;
                census.queued += 1;
                if census.waiting.len() < super::MOST_WAITING {
                    census.waiting.push(clash.key);
                }
            } else {
                census.fns.push((clash.key, failed));
            }
        }
        let mut out: Vec<(ItemKey, Shape), Global> = Vec::with_capacity_in(self.asked.len(), Global);
        out.extend(self.asked.iter().copied());
        out.sort_unstable();
        census.instance_pairs = out;
    }

    /// Queues the impl fns of the pairs met and not asked yet; whether it queued any. Each impl
    /// fn queued is an edge ([`Census::edges`]) from the trait's fn decided at the call, or from
    /// [`AMBIENT`] for a question the builder asks on its own (drop glue, an overloaded index or
    /// dereference, `.await`). `inits` holds the coercions the reached initializers make.
    pub(super) fn round(&mut self, r: &mut Records<'_, '_>, firsts: &[&Checked<'_>], census: &mut Census<'_>, needs: &BackNeeds, inits: &Coerced, queue: &mut Vec<(ItemKey, Option<Reached>), Global>) -> bool {
        let alloc = Alloc::global();
        let add = |tys: tc::PTys<'_>, shapes: &mut Set<Shape>| {
            with alloc = alloc {
                for i in (0..=u32::MAX).take(tys.len()) {
                    if let Some(s) = shape_of(tys, PTy(i)) {
                        shapes.insert(s);
                    }
                }
            }
        };
        if !self.first_read {
            self.first_read = true;
            // A type parameter's question is answered by the blanket impls alone.
            with alloc = alloc {
                self.shapes.insert(Shape::Param);
            }
            for first in firsts {
                add(first.types.view(), &mut self.shapes);
                self.coerced.read(first);
            }
        }
        for (_, c) in census.bodies.iter().skip(self.bodies_read) {
            add(c.types.view(), &mut self.shapes);
            self.coerced.read(c);
        }
        self.bodies_read = census.bodies.len();
        let fns = self.met(r, census, needs, inits);
        if fns.is_empty() {
            return false;
        }
        // The traits whose fns met on `dyn` alone are asked as at an instance (made only when
        // such a fn is met: the closure makes trait heads).
        let mut open = guard(CapVec::new(), alloc);
        let object_only = fns.iter().any(|m| m.how & (AT_INSTANCE | BY_BUILDER) == 0);
        let open_all = object_only && (self.coerced.open_all || inits.open_all || {
            with alloc = alloc {
                let mut principals = guard(CapVec::new(), alloc);
                principals.0.extend_from_slice(self.coerced.open.as_slice());
                principals.0.extend_from_slice(inits.open.as_slice());
                principals.0.sort_unstable();
                dedup_sorted(&mut principals.0);
                !supertrait_closure(r, principals.0.as_slice(), &mut open.0)
            }
        });
        open.0.sort_unstable();
        let mut coerced = guard(CapVec::new(), alloc);
        with alloc = alloc {
            coerced.0.extend_from_iter(self.coerced.shapes.iter().copied());
            coerced.0.extend_from_iter(inits.shapes.iter().copied());
        }
        coerced.0.sort_unstable();
        dedup_sorted(&mut coerced.0);
        let mut met_sorted = guard(CapVec::new(), alloc);
        let mut shapes = guard(CapVec::new(), alloc);
        let shapes = &mut shapes.0;
        let before = queue.len();
        for m in fns.iter() {
            let wide = m.how & (AT_INSTANCE | BY_BUILDER) != 0 || open_all || open.0.binary_search(&m.trait_).is_ok();
            shapes.clear();
            with alloc = alloc {
                if wide {
                    shapes.push(Shape::Param);
                    if self.every_met_shape(r, m.trait_) {
                        if met_sorted.0.is_empty() {
                            met_sorted.0.extend_from_iter(self.shapes.iter().copied());
                            met_sorted.0.sort_unstable();
                        }
                        shapes.extend_from_slice(met_sorted.0.as_slice());
                    } else {
                        let met = &self.shapes;
                        let filed: &[Shape] = (*self.by_trait).get(&m.trait_).map_or(&[], |v| v.as_slice());
                        let lowered = match (*self.at_param).get(&m.trait_) {
                            Some(AtParam::Lowered(v)) => v.as_slice(),
                            Some(AtParam::Gap) | None => &[],
                        };
                        shapes.extend_from_iter(filed.iter().chain(self.unread_shapes.iter()).chain(lowered.iter()).copied().filter(|s| met.contains(s)));
                    }
                } else if m.how & AT_OBJECT != 0 {
                    shapes.extend_from_slice(coerced.0.as_slice());
                } else {
                    // A slot fn no call names: the shapes coerced to a principal whose table holds it.
                    shapes.extend_from_slice(self.tables.shapes_of(m.f));
                }
            }
            shapes.sort_unstable();
            dedup_sorted(shapes);
            // A slot's fn is the table's (made where a body coerces, whichever it is): from
            // `AMBIENT`, so every entry's reach holds it.
            let source = match m.how & (BY_BUILDER | IN_TABLE) != 0 {
                true => AMBIENT,
                false => m.f,
            };
            // Provided default methods (`Clone::clone_from`, `PartialEq::ne`,
            // `Eq::assert_receiver_is_total_eq`, `Hash::hash_slice`) and `bstd`-owned
            // `#[blaze::auto_pub_struct(..)]` comptime `inline for` hooks (`blaze_auto_partial_eq`,
            // `blaze_auto_hash`, `blaze_auto_debug_fmt`) have no written impl item on Blaze-edition
            // all-`pub` structs: walk them into the reachability census when the trait method is
            // declared so both eager and lazy pipelines table and specialize them.
            if let Some(last_hook_source) = self.declared.get_mut(&m.f) {
                let paths = crate::resolve::Paths { names: r.names };
                let is_lang_trait = |li: tc::LangItem| {
                    crate::front2::langs::find(r.index, paths, li)
                        .ok()
                        .flatten()
                        .is_some_and(|lib| checker_of(lib) == m.trait_)
                };
                let is_auto_trait = [
                    tc::LangItem::Clone,
                    tc::LangItem::PartialEq,
                    tc::LangItem::Eq,
                    tc::LangItem::Hash,
                ]
                .into_iter()
                .any(is_lang_trait);
                if is_auto_trait && r.store.fns.get(&m.f).is_some_and(|h| h.has_body) {
                    queue.push((m.f, None));
                    note_edges(&mut census.edges, source, &[(m.f, None)], &[]);
                }
                let hook_lang = if m.name.as_str() == "eq" && is_lang_trait(tc::LangItem::PartialEq) {
                    Some("blaze_auto_partial_eq")
                } else if m.name.as_str() == "hash" && is_lang_trait(tc::LangItem::Hash) {
                    Some("blaze_auto_hash")
                } else if m.name.as_str() == "fmt" && is_lang_trait(tc::LangItem::FmtDebug) {
                    Some("blaze_auto_debug_fmt")
                } else {
                    None
                };
                // Required methods have no body to remove their declaration. Requeuing
                // their hook every round would keep an otherwise exhausted walk alive.
                if let Some(lang) = hook_lang.filter(|_| last_hook_source.replace(source) != Some(source)) {
                    if let Some(hook_lib) = r.index.lang(lang) {
                        let hook_key = match r.keys.file_asked_key(r.names, hook_lib) {
                            Ok(key) => {
                                queue.push((key, None));
                                key
                            }
                            Err(clash) => {
                                let key = clash.key;
                                self.key_failure(clash);
                                key
                            }
                        };
                        note_edges(&mut census.edges, source, &[(hook_key, None)], &[]);
                    }
                }
            }
            for &shape in shapes.iter() {
                let new_pair = with alloc = alloc { self.asked.insert((m.f, shape)) };
                if !new_pair {
                    continue;
                }
                // A question whose candidates refused stays a gap: the back half's asking it
                // refuses by name (`trait_gap`), so nothing here is dropped unseen.
                let Some(impls) = answer_impls(r, m.trait_, shape) else { continue };
                let mark = queue.len();
                for imp in impls {
                    match r.keys.filed_member(imp, MemberKind::Fn, m.name.as_str()) {
                        Some(k) => queue.push((k, None)),
                        // The impl leaves the fn out: its instance runs the trait's provided
                        // body with `Self` the impl's type (the Reference, Traits: "Associated
                        // functions"), walked once as the trait's own member. A required fn
                        // left out is the checker's E0046, never reached here.
                        None => {
                            if (self.declared.contains_key(&m.f) || m.how & IN_TABLE != 0) && r.store.fns.get(&m.f).is_some_and(|h| h.has_body) {
                                queue.push((m.f, None));
                            }
                        }
                    }
                }
                note_edges(&mut census.edges, source, queue.get(mark..).unwrap_or(&[]), &[]);
            }
        }
        queue.len() > before
    }

    /// The trait fns to ask about this round, each once, sorted by key, with how each was met.
    fn met(&mut self, r: &mut Records<'_, '_>, census: &mut Census<'_>, needs: &BackNeeds, inits: &Coerced) -> Covariant<'static, CapVec<Met>> {
        let alloc = Alloc::global();
        let mut fns: Vec<Met, Global> = Vec::new_in(Global);
        for (k, outcome) in census.fns.iter() {
            let how = match outcome {
                Reached::AtInstance => AT_INSTANCE,
                Reached::AtObject => AT_OBJECT,
                Reached::Checked | Reached::NoBody | Reached::Ctor | Reached::Failed { .. } => continue,
            };
            if let Some(Origin::Member { container, kind: MemberKind::Fn, name }) = r.keys.origin(*k) {
                with alloc = alloc {
                    let name = Covariant::new(String::from_str(name), alloc);
                    fns.push(Met { trait_: *container, f: *k, name, how });
                }
            }
        }
        // The sites' decisions the census no longer holds (a provided fn walked as a body too):
        // merged with the rows above by key below.
        for (k, &how) in self.decided.iter() {
            if let Some(Origin::Member { container, kind: MemberKind::Fn, name }) = r.keys.origin(*k) {
                with alloc = alloc {
                    let name = Covariant::new(String::from_str(name), alloc);
                    fns.push(Met { trait_: *container, f: *k, name, how });
                }
            }
        }
        // The questions the builder asks on its own, by the lang trait and its fn's name.
        let builder = [
            (true, "drop", "drop"),
            (true, "blaze_drop_with", "drop_with"),
            (true, "blaze_provide", "provide"),
            // Overloaded indexing and dereference are asked only once a reached body writes one.
            (needs.overloaded_index, "index", "index"),
            (needs.overloaded_index, "index_mut", "index_mut"),
            (needs.overloaded_deref, "deref", "deref"),
            (needs.overloaded_deref, "deref_mut", "deref_mut"),
            // The held future's poll; a coroutine's own poll is the builder's.
            (needs.awaits, "future_trait", "poll"),
        ];
        for (_, lang, name) in builder.into_iter().filter(|(needed, _, _)| *needed) {
            let Some(lib) = r.index.lang(lang) else { continue };
            match r.keys.item(lib).and_then(|tr| r.keys.member(tr, MemberKind::Fn, name).map(|f| (tr, f))) {
                Ok((tr, f)) => with alloc = alloc {
                    let name = Covariant::new(String::from_str(name), alloc);
                    fns.push(Met { trait_: tr, f, name, how: BY_BUILDER });
                },
                // Two origins under the fn's key: refused by name, as the walk's own entries are.
                Err(clash) => {
                    note_edges(&mut census.edges, AMBIENT, &[(clash.key, None)], &[]);
                    self.key_failure(clash);
                }
            }
        }
        // Every slot of every table the coercions make (the Reference, "Trait objects": the
        // vtable holds each method of the trait and its supertraits for the concrete type),
        // called or not.
        self.tables.add(r, [&self.coerced, inits], &mut fns);
        fns.sort_unstable_by_key(|m| m.f);
        with alloc = alloc {
            let mut out: Covariant<'static, CapVec<Met>> = Covariant::new(CapVec::with_capacity(fns.len()), alloc);
            for m in fns {
                match out.last_mut() {
                    Some(last) if last.f == m.f => last.how |= m.how,
                    Some(_) | None => out.push(m),
                }
            }
            out
        }
    }

    /// Whether `trait_` is asked at every met shape (its `Param` question is a gap, or the impl
    /// index is lazy: the two named classes of the module's doc); else its candidate shapes are
    /// ready in `by_trait`, `unread_shapes` and `at_param`.
    fn every_met_shape(&mut self, r: &mut Records<'_, '_>, trait_: ItemKey) -> bool {
        let alloc = Alloc::global();
        if !self.at_param.contains_key(&trait_) {
            // Asked first (it makes the buckets and lowers the shapeless candidates); the
            // round's own `(f, Param)` question is then a lookup.
            let state = match answer_impls(r, trait_, Shape::Param) {
                None => AtParam::Gap,
                Some(_) => {
                    with alloc = alloc {
                        let mut ks = guard(CapVec::new(), alloc);
                        if let Some(b) = r.buckets.as_ref() {
                            ks.0.extend_from_iter(b.shapeless_unread().into_items());
                            // Narrowed as the `(trait_, Param)` question just answered was.
                            ks.0.extend_from_slice(&b.negative_of(trait_, Shape::Param, b.home_of(trait_, Shape::Param)));
                        }
                        let view = r.store.tys.view();
                        let mut lowered = Covariant::new(CapVec::new(), alloc);
                        for &k in ks.0.iter() {
                            if let Some(h) = r.store.impls.get(&checker_of(k)) {
                                if h.trait_ == Some(trait_) {
                                    if let Some(s) = shape_of(view, h.self_ty) {
                                        lowered.push(s);
                                    }
                                }
                            }
                        }
                        lowered.sort_unstable();
                        dedup_sorted(&mut lowered);
                        AtParam::Lowered(lowered)
                    }
                }
            };
            with alloc = alloc {
                self.at_param.insert(trait_, state);
            }
        }
        if matches!((*self.at_param).get(&trait_), Some(AtParam::Gap)) {
            return true;
        }
        let Some(b) = r.buckets.as_ref() else { return true };
        if b.is_lazy() {
            return true;
        }
        let filed = b.trait_buckets();
        if self.by_trait_of != Some(filed) {
            self.by_trait.clear();
            let by_trait = &mut *self.by_trait;
            b.each_trait_bucket(|t, s| {
                with alloc = alloc {
                    match by_trait.get_mut(&t) {
                        Some(v) => v.push(s),
                        None => {
                            let mut v = Covariant::new(CapVec::new(), alloc);
                            v.push(s);
                            by_trait.insert(t, v);
                        }
                    }
                }
            });
            for v in self.by_trait.values_mut() {
                v.sort_unstable();
            }
            self.unread_shapes.clear();
            let unread = &mut self.unread_shapes;
            b.each_unread_shape(|s| with alloc = alloc { unread.push(s) });
            self.unread_shapes.sort_unstable();
            self.by_trait_of = Some(filed);
        }
        false
    }
}

/// Fills `out` with `principals` and every trait their supertrait clauses name, transitively (a
/// work list); whether it is whole (each trait's head made, within [`MOST_SUPERTRAITS`]).
fn supertrait_closure(r: &mut Records<'_, '_>, principals: &[ItemKey], out: &mut CapVec<ItemKey>) -> bool
using alloc: Alloc<'_> {
    let mut stack = guard(CapVec::new(), alloc);
    let stack = &mut stack.0;
    stack.extend_from_slice(principals);
    while let Some(t) = stack.pop() {
        if out.contains(&t) {
            continue;
        }
        if out.len() == MOST_SUPERTRAITS {
            return false;
        }
        out.push(t);
        if matches!(r.store.trait_defs.probe(t), super::super::heads::CacheHit::Unknown) {
            let Ok(want) = want_of_key(r.names, r.keys, t) else { return false };
            if r.store.ensure(r.names, r.keys, want).is_err() {
                return false;
            }
        }
        let Some(def) = r.store.trait_defs.probe(t).loaded() else { return false };
        for c in def.supertraits.iter() {
            match c {
                tc::PClause::Trait { trait_, .. } | tc::PClause::Projection { trait_, .. } => stack.push(*trait_),
                tc::PClause::Const { .. } | tc::PClause::ForFields { .. } | tc::PClause::TypeOutlives { .. } | tc::PClause::RegionOutlives { .. } | tc::PClause::RowLacks { .. } => {}
            }
        }
    }
    true
}
