//! The name-resolution records' promises (`ModuleDecls`, `ModuleScope`, `CrateRoot`): each
//! working form writes a record whose `from` is the same working form, a scope's bytes are a
//! function of its bindings and not of their order (with a planted-bug control), an export
//! digest moves only with its class, and a crate root refuses one name for two crates.

use std::format;

use blaze_format::Aligned;
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::scratch::ScratchVec;
use blaze_sim::{Broke, Config, Tape};

use super::{KRATE, NAMES, SPACES, file, key, name, small};
use crate::{
    AmbiguityKind, AnonImport, Binding, BindingState, BuildError, CallRole, CallShape, ChildModDecl,
    CrateRootBuilder, CrateRootHead, CrateRootView, DeclaredItem, DeclsBuilder, Def, DefKind, Dep,
    Edition, ExternCrateDecl, ExternTarget, MacroCallDecl, MacroRulesDecl, MacroShapes, MacroUse,
    ModuleDeclsView, ModuleInfo, NameList, Origin, Path, PathKind, Rename, ScopeBuilder, ScopeEntry, ScopeError, ScopeView,
    Site, TextualDef, TextualMark, Unresolved, UseDecl, UseForm, UseSite, Visibility, WrittenVis,
};

fn def(tape: &Tape) -> Def {
    let Ok(n) = u8::try_from(tape.below(200, "item")) else { panic!("item exceeds u8") };
    let kind = match tape.below(6, "kind") {
        0 => DefKind::Module,
        1 => DefKind::Enum,
        2 => DefKind::Trait,
        3 | 4 => DefKind::Macro(shapes(tape)),
        _ => DefKind::Other,
    };
    Def { key: key(n), kind }
}

/// A non-empty set of call shapes, optionally marked Macros 2.0.
fn shapes(tape: &Tape) -> MacroShapes {
    let Ok(byte) = u8::try_from(1 + tape.below(7, "shapes")) else { panic!("shapes exceed u8") };
    let Some(s) = MacroShapes::from_byte(byte) else { panic!("invalid shape set {byte}") };
    if tape.coin("macro2") { s.as_macro2() } else { s }
}

fn vis(tape: &Tape) -> Visibility {
    match tape.below(3, "vis") {
        0 => Visibility::Public,
        1 => Visibility::Crate(KRATE),
        _ => Visibility::Restricted(key(250)),
    }
}

/// A drawn scope's bindings: at most one per (namespace, name), in a drawn order.
pub(super) fn bindings(tape: &Tape) -> ScratchVec<'static, ScopeEntry<&'static str>> {
    with alloc = blaze_own::testing::heap().alloc() {
        draw_bindings(tape)
    }
}

fn draw_bindings(tape: &Tape) -> ScratchVec<'static, ScopeEntry<&'static str>> using alloc: Alloc<'static> {
    let mut out = ScratchVec::new_in(alloc);
    for ns in SPACES {
        for name in NAMES {
            if !tape.coin("bound") {
                continue;
            }
            let state = match tape.below(2, "state") {
                0 => BindingState::Determined,
                _ => BindingState::Ambiguous(AmbiguityKind::GlobVsGlob),
            };
            let origin = [Origin::Declared, Origin::Import, Origin::Glob, Origin::ExternCrate]
                [tape.index(4, "origin")];
            let Ok(expansion) = u16::try_from(tape.below(3, "expansion")) else {
                panic!("expansion exceeds u16")
            };
            let binding = Binding { def: def(tape), vis: vis(tape), origin, expansion, state };
            out.push(ScopeEntry { ns, name, binding });
        }
    }
    let turn = tape.index(out.len() + 1, "turn");
    out.rotate_left(turn);
    out
}

/// A bug planted in a scope's writer, which the order oracle must catch.
#[derive(Clone, Copy, Debug)]
pub(super) enum Plant {
    None,
    /// The writer's sorts are skipped: rows land in the order given.
    Unsorted,
}

/// The `ModuleScope` record of `key(200)` with `rows` and two children's marks, given out of
/// order.
pub(super) fn write_scope(rows: &[ScopeEntry<&str>], plant: Plant) -> std::vec::Vec<u8, Alloc<'static>> {
    let heap = blaze_own::testing::heap().alloc();
    with alloc = heap {
        let mut out = LinearGuard::new(ScopeBuilder::new(key(200)), |scope| scope.drop_with(heap));
        out.bindings.extend_from_slice(rows);
        out.marks.extend_from_slice(&[TextualMark { child: key(202), len: 1 }, TextualMark { child: key(201), len: 0 }]);
        match out.write_sorted(matches!(plant, Plant::None), heap) {
            Ok(bytes) => bytes,
            Err(error) => panic!("writing drawn scope failed: {error}"),
        }
    }
}

/// Two writers of one scope, given its bindings in two orders, write equal bytes; and the
/// scope answers each binding by its name.
fn scope_agrees(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let rows = bindings(tape);
    let reversed = ScratchVec::from_iter_in(rows.iter().rev().copied(), blaze_own::testing::heap().alloc());
    let bytes = write_scope(&rows, plant);
    if bytes != write_scope(&reversed, plant) {
        return Err(Broke::Oracle("two writers of one scope wrote different bytes".into()));
    }
    let buffer = Aligned::copy_from(&bytes);
    let view = ScopeView::read(&buffer).map_err(|error| Broke::Oracle(error.to_string()))?;
    for row in rows.iter() {
        if view.get(row.ns, row.name) != Some(row.binding) {
            return Err(Broke::Oracle(format!("the scope does not answer {row:?} by its name")));
        }
    }
    let marks = [TextualMark { child: key(201), len: 0 }, TextualMark { child: key(202), len: 1 }];
    if view.bindings().count() != rows.len() || !view.marks().eq(marks) {
        return Err(Broke::Oracle("the scope lists other bindings or marks than written".into()));
    }
    Ok(())
}

/// The invariant: a scope's bytes are a function of its bindings, not of their order, and
/// each binding is found by its namespace and name.
#[test]
fn a_scope_is_its_bindings_in_any_order() {
    blaze_sim::check(Config::cases(300), |tape| scope_agrees(tape, Plant::None));
}

/// The control: a writer that keeps the order it was given writes different bytes for two
/// orders, and the oracle must say so.
#[test]
fn the_oracle_catches_an_unsorted_scope() {
    blaze_sim::control(Config::cases(300), Plant::None, Plant::Unsorted, "wrote different bytes", scope_agrees);
}

/// A drawn path of every kind.
fn path<'alloc>(tape: &Tape) -> Path<'alloc, &'static str> using alloc: Alloc<'alloc> {
    let kind = match tape.below(6, "path kind") {
        0 => PathKind::Plain,
        1 => PathKind::Crate,
        2 => PathKind::SelfMod,
        3 => {
            let Ok(count) = u8::try_from(1 + tape.below(3, "supers")) else { panic!("super count exceeds u8") };
            PathKind::Super(count)
        }
        4 => PathKind::Abs,
        _ => PathKind::DollarCrate(CrateItemKey(ContentId([7; 32]))),
    };
    Path::from_segments(kind, (0..tape.below(4, "segments")).map(|_| name(tape)))
}

fn site(tape: &Tape) -> UseSite {
    let expansion = tape.coin("in an expansion").then(|| key(77));
    UseSite { expansion, index: small(tape, 9, "use index") }
}

/// A drawn scope with every list filled: bindings, an error of each shape, textual
/// definitions, marks, traits and expanded `#[macro_export]`s.
fn full_scope<'alloc>(tape: &Tape) -> ScopeBuilder<'alloc, &'static str> using alloc: Alloc<'alloc> {
    let mut out = LinearGuard::new(ScopeBuilder::new(key(200)), |builder| builder.drop_with(alloc));
    out.bindings.extend_from_slice(&bindings(tape));
    for _ in 0..tape.below(6, "errors") {
        let (ns, name_) = (SPACES[tape.index(SPACES.len(), "ns")], name(tape));
        let error = match tape.below(9, "error") {
            0 => ScopeError::Import { site: site(tape), path: path(tape), segment: small(tape, 4, "segment"), why: Unresolved::NotFound },
            1 => ScopeError::Macro {
                call: key(90),
                path: path(tape),
                segment: 0,
                why: if tape.coin("derive after") { Unresolved::DeriveAfterAttrMacro } else { Unresolved::Ambiguous(AmbiguityKind::GlobVsOuter) },
            },
            2 => ScopeError::ExternCrate { name: name_ },
            3 => ScopeError::RestrictedNotAncestor { path: path(tape) },
            4 => ScopeError::Duplicate { ns, name: name_, first: def(tape), second: def(tape) },
            5 => ScopeError::WiderReexport { site: site(tape), ns, name: name_, def: def(tape) },
            6 => ScopeError::Ambiguous { site: Site::Call(key(91)), ns, name: name_, kind: AmbiguityKind::MacroRulesVsModularized, first: def(tape), second: def(tape) },
            7 => ScopeError::Inconsistent { site: Site::Import(site(tape)), ns, name: name_, early: def(tape), last: def(tape) },
            _ => ScopeError::RecursionLimit { call: key(92) },
        };
        out.errors.push(error);
    }
    let Ok(textual) = u8::try_from(tape.below(4, "textual")) else { panic!("textual count exceeds u8") };
    for n in 0..textual {
        out.textual.push(TextualDef { name: name(tape), def: key(100 + n), expansion: 0, shapes: shapes(tape) });
    }
    let Ok(marks) = u8::try_from(tape.below(3, "marks")) else { panic!("mark count exceeds u8") };
    for n in 0..marks {
        out.marks.push(TextualMark { child: key(120 + n), len: small(tape, 4, "mark") });
    }
    if tape.coin("a trait import") {
        out.traits.push(AnonImport { site: site(tape), def: def(tape), vis: vis(tape) });
    }
    if tape.coin("an expanded export") {
        out.macro_exports.push(TextualDef { name: name(tape), def: key(130), expansion: 1, shapes: shapes(tape) });
    }
    LinearGuard::dismiss(out)
}

/// The round trip: a scope's record decodes to the scope (its lists sorted as the record
/// keeps them), and that writes the same bytes again.
#[test]
fn a_scope_round_trips_through_its_record() {
    let heap = blaze_own::testing::heap().alloc();
    blaze_sim::check(Config::cases(300), |tape| with alloc = heap {
        let mut scope = LinearGuard::new(full_scope(tape), |scope| scope.drop_with(heap));
        let bytes = scope.write(heap).map_err(|error| Broke::Oracle(error.to_string()))?;
        let buffer = Aligned::copy_from(&bytes);
        let view = ScopeView::read(&buffer).map_err(|error| Broke::Oracle(error.to_string()))?;
        let back = LinearGuard::new(ScopeBuilder::from(&view), |builder| builder.drop_with(heap));
        scope.bindings.sort_unstable_by(|a, b| (a.ns, a.name).cmp(&(b.ns, b.name)));
        scope.marks.sort_unstable_by_key(|m| m.child);
        if *back != *scope {
            return Err(Broke::Oracle(format!("read back otherwise:\n wrote {:?}\n read {:?}", &*scope, &*back)));
        }
        let again = back.write(heap).map_err(|error| Broke::Oracle(error.to_string()))?;
        match again == bytes {
            true => Ok(()),
            false => Err(Broke::Oracle("the decoded scope writes other bytes".into())),
        }
    });
}

#[test]
fn a_globs_digest_moves_with_every_input_and_nothing_else() {
    let edge = crate::GlobEdge { source: Def { key: key(3), kind: DefKind::Module }, vis: Visibility::Public, expansion: 0 };
    let krate = CrateItemKey(ContentId([7; 32]));
    let chain = [key(1), key(0)];
    let digest = |edges: &[crate::GlobEdge], chain: &[ItemKey]| crate::globs_digest(edges, krate, chain, blaze_own::testing::heap().alloc());
    let base = digest(&[edge], &chain);
    assert_eq!(base, digest(&[edge], &chain), "a digest is a function of its inputs");
    assert_ne!(base, digest(&[crate::GlobEdge { vis: Visibility::Restricted(key(0)), ..edge }], &chain));
    assert_ne!(base, digest(&[crate::GlobEdge { expansion: 1, ..edge }], &chain));
    assert_ne!(base, digest(&[], &chain));
    assert_ne!(base, digest(&[edge], &chain[..1]));
}

/// The round trip of a module's declarations: every list, every path kind and every written
/// visibility, in source order, and the module's place.
#[test]
fn module_decls_round_trip_in_source_order() {
    let heap = blaze_own::testing::heap().alloc();
    blaze_sim::check(Config::cases(300), |tape| with alloc = heap {
        let written = |tape: &Tape| with alloc = heap {
            match tape.below(7, "written vis") {
                0 => WrittenVis::Private,
                1 => WrittenVis::Pub,
                2 => WrittenVis::Crate,
                3 => WrittenVis::Super,
                4 => WrittenVis::SelfOnly,
                5 => WrittenVis::In(path(tape)),
                6.. => WrittenVis::WithoutIn(path(tape)),
            }
        };
        let rename = |tape: &Tape| match tape.below(3, "rename") {
            0 => Rename::Same,
            1 => Rename::To(name(tape)),
            _ => Rename::Underscore,
        };
        let mut decls = LinearGuard::new(DeclsBuilder::new(), |decls| decls.drop_with(heap));
        for _ in 0..tape.below(4, "items") {
            let ns = SPACES[tape.index(SPACES.len(), "ns")];
            decls.items.push(DeclaredItem { name: name(tape), ns, def: def(tape), vis: written(tape) });
        }
        let Ok(mods) = u8::try_from(tape.below(3, "mods")) else { panic!("module count exceeds u8") };
        for n in 0..mods {
            let macro_use = tape.coin("macro_use");
            decls.mods.push(ChildModDecl { name: name(tape), module: key(140 + n), vis: written(tape), macro_use, pos: u32::from(n) });
        }
        for n in 0..small(tape, 4, "uses") {
            let leaf = match tape.coin("glob") {
                true => UseForm::Glob,
                false => UseForm::Named { rename: rename(tape), types_only: tape.coin("types only") },
            };
            let pos = 10 + n;
            decls.uses.push(UseDecl { path: path(tape), leaf, vis: written(tape), pos });
        }
        if tape.coin("an extern crate") {
            let target = match tape.coin("self") {
                true => ExternTarget::SelfCrate,
                false => ExternTarget::Dep(name(tape)),
            };
            let macro_use = match tape.below(3, "extern_macro_use") {
                0 => MacroUse::None,
                1 => MacroUse::All,
                2.. => {
                    let names = (0..tape.below(3, "macro_use_names")).map(|_| name(tape));
                    MacroUse::Only(NameList::from_iter_in(names, heap))
                }
            };
            decls.extern_crates.push(ExternCrateDecl { target, rename: rename(tape), vis: written(tape), macro_use, pos: 15 });
        }
        if tape.coin("a macro_rules") {
            decls.macro_rules.push(MacroRulesDecl { name: name(tape), def: key(150), pos: 20, export: tape.coin("export"), shapes: shapes(tape) });
        }
        let Ok(calls) = u8::try_from(tape.below(3, "calls")) else { panic!("call count exceeds u8") };
        for n in 0..calls {
            let kind = [CallShape::FnLike, CallShape::Attr, CallShape::Derive][usize::from(n)];
            let item = (kind != CallShape::FnLike).then_some(u32::from(n));
            let role = match kind {
                CallShape::Attr => [CallRole::Call, CallRole::AfterDerive, CallRole::Keep, CallRole::AfterDeriveBeforeDerive]
                    [tape.index(4, "role")],
                CallShape::FnLike | CallShape::Derive => CallRole::Call,
            };
            decls.calls.push(MacroCallDecl { call: key(160 + n), path: path(tape), kind, pos: 30 + u32::from(n), item, role });
        }
        let info = ModuleInfo { krate: KRATE, parent: Some(key(199)), name: Some(name(tape)), no_implicit_prelude: tape.coin("nip") };
        let bytes = decls.write(key(200), &info, heap).map_err(|error| Broke::Oracle(error.to_string()))?;
        let buffer = Aligned::copy_from(&bytes);
        let view = ModuleDeclsView::read(&buffer).map_err(|error| Broke::Oracle(error.to_string()))?;
        let back = LinearGuard::new(DeclsBuilder::from(&view), |builder| builder.drop_with(heap));
        if view.module() != key(200) || view.info() != info || *back != *decls {
            return Err(Broke::Oracle(format!("read back otherwise:\n wrote {:?}\n read {:?}", &*decls, &*back)));
        }
        match back.write(key(200), &view.info(), heap) {
            Ok(again) if again == bytes => Ok(()),
            Ok(_) => Err(Broke::Oracle("the decoded declarations write other bytes".into())),
            Err(error) => Err(Broke::Oracle(error.to_string())),
        }
    });
}

#[test]
fn moved_names_keep_their_allocator_across_declarations_and_errors() {
    let heap = blaze_own::testing::heap().alloc();
    let names = blaze_own::Erased::new(blaze_own::testing::Counting::new(heap));
    let path = || with alloc = names.handle() { Path::from_segments(PathKind::Crate, ["m"]) };
    with alloc = heap {
        let mut scope = LinearGuard::new(ScopeBuilder::new(key(1)), |scope| scope.drop_with(heap));
        {
            let mut decls = LinearGuard::new(DeclsBuilder::new(), |decls| decls.drop_with(heap));
            decls.items.push(DeclaredItem {
                name: "m", ns: crate::Namespace::Types, def: Def::module(key(2)), vis: WrittenVis::In(path()),
            });
            decls.mods.push(ChildModDecl {
                name: "m", module: key(2), vis: WrittenVis::In(path()), macro_use: false, pos: 0,
            });
            decls.uses.push(UseDecl { path: path(), leaf: UseForm::Glob, vis: WrittenVis::In(path()), pos: 1 });
            decls.extern_crates.push(ExternCrateDecl {
                target: ExternTarget::Dep("dep"), rename: Rename::Same, vis: WrittenVis::In(path()),
                macro_use: MacroUse::Only(NameList::from_iter_in(["mac"], names.handle())), pos: 2,
            });
            decls.calls.push(MacroCallDecl {
                call: key(3), path: path(), kind: CallShape::FnLike, pos: 3, item: None, role: CallRole::Call,
            });
            let Some(call) = decls.calls.last_mut() else { panic!("missing macro call") };
            let mut moved = core::mem::replace(&mut call.path, path());
            moved.segments.push("mac");
            scope.errors.push(ScopeError::RestrictedNotAncestor { path: moved });
            assert_eq!(names.inner().live(), 8);
        }
        assert_eq!(names.inner().live(), 1);
    }
    assert_eq!(names.inner().check(), Ok(()));
}

#[test]
fn a_crate_root_reads_back_sorted_and_refuses_two_crates_of_one_name() -> Result<(), BuildError> {
    let heap = blaze_own::testing::heap().alloc();
    let head = CrateRootHead {
        krate: KRATE,
        root_module: key(200),
        root_file: file(0),
        edition: Edition::E2024,
        no_std: true,
        no_core: false,
        arbitrary_ints: true,
        recursion_limit: 256,
        prelude: Some(key(201)),
    };
    let core = Dep { name: "core", krate: CrateItemKey(ContentId([7; 32])), root: key(7) };
    let alloc_dep = Dep { name: "alloc", krate: CrateItemKey(ContentId([8; 32])), root: key(8) };
    let build = |deps: [Dep<&'static str>; 2]| with alloc = heap {
        let mut out = LinearGuard::new(CrateRootBuilder::new(head, heap), move |root| root.drop_with(heap));
        for dep in deps {
            out.extern_prelude.push((dep.name, dep.root));
            out.deps.push(dep);
        }
        out.extern_prelude.push(("me", key(200)));
        out.tools.extend_from_slice(&["blaze", "blaze"]);
        out.features.extend_from_slice(&["never_type", "default_field_values", "never_type"]);
        out.macro_use.push_all(key(7));
        out.macro_use.push_only(key(8), ["b", "a", "b"]);
        out.macro_use.push_only(key(9), []);
        out.macro_exports.push(("m", key(30), MacroShapes::ATTR.with(CallShape::FnLike)));
        out
    };
    with alloc = heap {
        let bytes = build([core, alloc_dep]).write(heap)?;
        assert_eq!(bytes, build([alloc_dep, core]).write(heap)?, "two orders, two records");
        let buffer = Aligned::copy_from(&bytes);
        let Ok(view) = CrateRootView::read(&buffer) else { panic!("invalid crate root") };
        assert_eq!(view.head(), head);
        assert!(view.externs().eq([("alloc", key(8)), ("core", key(7)), ("me", key(200))]));
        assert_eq!((view.extern_crate("core"), view.extern_crate("std")), (Some(key(7)), None));
        assert_eq!(view.dep("alloc"), Some(alloc_dep));
        assert!(view.tools().eq(["blaze"]) && view.macro_use().eq([key(7), key(8), key(9)]));
        assert_eq!(view.macro_use_at(0, "anything"), Some((key(7), true)));
        assert_eq!(view.macro_use_at(1, "a"), Some((key(8), true)));
        assert_eq!(view.macro_use_at(1, "c"), Some((key(8), false)));
        assert_eq!(view.macro_use_at(2, "a"), Some((key(9), false)));
        // The root's `#![feature(..)]` names, sorted and once each, found by name.
        assert!(view.features().eq(["default_field_values", "never_type"]));
        assert!(view.has_feature("default_field_values") && !view.has_feature("let_chains"));
        let back = LinearGuard::new(CrateRootBuilder::from(&view), |builder| builder.drop_with(heap));
        assert_eq!(back.write(heap)?, bytes, "the decoded root writes other bytes");

        // Replace a live prelude with one from a different allocator. The
        // root's ordinary columns still belong to the heap.
        let first = blaze_own::Erased::new(blaze_own::testing::Counting::new(heap));
        let second = blaze_own::Erased::new(blaze_own::testing::Counting::new(heap));
        {
            let mut root = LinearGuard::new(CrateRootBuilder::new(head, first.handle()), |root| root.drop_with(heap));
            root.features.push("never_type");
            root.macro_use.push_only(key(7), ["a"]);
            assert_eq!(first.inner().live(), 2);
            root.macro_use = crate::MacroUsePrelude::new(second.handle());
            assert_eq!(first.inner().check(), Ok(()));
            root.macro_use.push_only(key(8), ["b", "c"]);
            root.macro_use.push_only(key(9), ["d"]);
            assert_eq!(second.inner().live(), 2);
            assert_eq!(root.macro_use.get(1).map(|entry| entry.allows("d")), Some(true));
            assert_eq!(root.macro_use.get(1).map(|entry| entry.allows("c")), Some(false));
        }
        assert_eq!(second.inner().check(), Ok(()));

        let mut twice = LinearGuard::new(CrateRootBuilder::new(head, heap), |root| root.drop_with(heap));
        twice.extern_prelude.extend_from_slice(&[("core", key(7)), ("core", key(8))]);
        assert!(matches!(twice.write(heap).err(), Some(BuildError::Twice { .. })));
    }
    Ok(())
}

#[test]
fn macro_shapes_wire_bits_and_macro2_flag() {
    for byte in 0u8..=255 {
        let got = MacroShapes::from_byte(byte);
        match byte {
            1..=7 => {
                let Some(s) = got else { panic!("1..=7 are valid non-macro2 shape sets") };
                assert_eq!(s.byte(), byte);
                assert!(!s.is_macro2());
                assert!(s.in_macro_use_prelude());
            }
            9..=15 => {
                let Some(s) = got else { panic!("9..=15 are valid macro2 shape sets") };
                assert_eq!(s.byte(), byte);
                assert!(s.is_macro2());
                assert!(!s.in_macro_use_prelude());
            }
            _ => assert_eq!(got, None, "byte {byte} must be rejected"),
        }
    }
    let m2 = MacroShapes::FN_LIKE.as_macro2().with(CallShape::Attr);
    assert!(m2.is_macro2());
    assert!(!m2.in_macro_use_prelude());
    assert!(m2.accepts(CallShape::FnLike));
    assert!(m2.accepts(CallShape::Attr));
    assert!(!m2.accepts(CallShape::Derive));
    assert_eq!(MacroShapes::from_byte(m2.byte()), Some(m2));
}
