//! Native machine-code emission (`blaze-emit`), `bzcode10` sealing (`blaze-tier`), and
//! standalone Mach-O/ELF/PE32+ linking + structural verification (`blaze-export`).

use core::cell::RefCell;

use blaze_build::compiled_world::{CompiledWorldView, TableView, WorldFnId, WorldItemId};
use blaze_build::shape_mono::{Refusal, ShapeDeduper, TargetAbi};
use blaze_build::sink_bridge::{
    SinkBridgeError, is_verified_lir_direct_eligible, select_stage_b_cold_direct_isel,
};
use blaze_build::tls::index;
use blaze_build::{PositionGap, SiteGap};
use blaze_code::record::{Space, Symbol, Target, TrapSource};
use blaze_emit::opt::{emit_opt_record_with_profile, finish_stream};
use blaze_emit::opt::direct_isel::{DirectIselError, DirectIselOpts};
use blaze_emit::{CallMode, EmitError, EmitProfile, RecordEmitError, RoutinePlaces};
use blaze_export::{
    CExport, Data, DataPlace, Entry, Exported, ExportRunner, Panic, RecordFunction, RecordsProgramIn,
    ElfLinkMode, IncrementalLayoutConfig, SlotPadding, Tier, TlsRuntime, export_records_par_vec,
};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::{ContentId, Hasher};
use blaze_lir::body::{Bodies, BodyId};
use blaze_lir::func::{AsmOperandKind, FnAttrs, RefId, RefKind};
use blaze_lir::inline::{GuidedInlined, ImportedRef, InlineError, InlinePolicy, NoWeights, inline_guided};
use blaze_lir::simplify::{TrapOrigin, bind_traps, restore_traps};
use blaze_lir::{Op, Verified, View, verify_in};
use blaze_own::{Alloc, Bump, DropWith, Heap, HeapArena, LinearGuard, cap};
use blaze_tier::record::{Declare, DeclaredKind, Declares, FormError, RecordView, declare, encoded, read};
use blaze_tier::{Arch, Emitted, Named, Names, Outside, TierError};
use blaze_typeck::ItemKey;

use crate::cache::{COMPILER_CODEGEN_VERSION, FnCodeCache, compute_fn_cache_key};
use crate::error::{BootstrapError, fmt_msg};
use crate::front::{Binding, CompiledFn, CompiledProgram, EmitData, HAS_TRAPS, LazyBody};
use crate::guarded::Buffer;
use crate::target::TargetSpec;

/// Linked native executable bytes and summary metadata.
pub struct LinkedBinary<'a> {
    /// Retain the exporter's output allocation through the final executable write.
    pub bytes: Buffer<'a, u8>,
    pub exported: Exported,
    pub function_count: usize,
}

const COL_CHECKPOINT_STRIDE: usize = 256;

/// Built once per interned file, shared by all bodies that use it.
pub(crate) struct IndexedSource<'a> {
    text: &'a str,
    starts: Buffer<'a, usize>,
    // Absolute byte offset and number of preceding characters on this line.
    col_checkpoints: Buffer<'a, (u32, u32)>,
}

impl<'a> IndexedSource<'a> {
    pub(crate) fn new(text: &'a str, alloc: Alloc<'a>) -> Self {
        let mut starts = Buffer::new_in(alloc);
        let mut col_checkpoints = Buffer::new_in(alloc);
        let mut start = 0usize;
        for line in text.split('\n') {
            starts.push(start);
            let mut from = 0usize;
            let mut chars = 0u32;
            while line.len() - from > COL_CHECKPOINT_STRIDE {
                // Round down so the gap never exceeds the stride, even across UTF-8.
                let mut next = from + COL_CHECKPOINT_STRIDE;
                while !line.is_char_boundary(next) {
                    next -= 1;
                }
                // Source sites address only the first u32::MAX bytes.
                let Ok(byte) = u32::try_from(start + next) else { break };
                // chars <= next <= byte, whose conversion succeeded above.
                let Some(prefix) = line.get(from..next) else { break };
                let Ok(count) = u32::try_from(prefix.chars().count()) else { break };
                chars += count;
                col_checkpoints.push((byte, chars));
                from = next;
            }
            start += line.len() + 1;
        }
        Self { text, starts, col_checkpoints }
    }

    pub(crate) fn position(&self, at: usize) -> Option<(u32, u32)> {
        let offset = u32::try_from(at).ok()?;
        let line = self.starts.partition_point(|start: &usize| *start <= at);
        let mut from = *self.starts.get(line.checked_sub(1)?)?;
        let mut chars = 0usize;
        if !self.col_checkpoints.is_empty() {
            let end = self.col_checkpoints.partition_point(|cp: &(u32, u32)| cp.0 <= offset);
            if end > 0 {
                let &(byte, count) = self.col_checkpoints.get(end - 1)?;
                let byte = crate::index(byte);
                if byte >= from {
                    from = byte;
                    chars = crate::index(count);
                }
            }
        }
        let suffix = self.text.get(from..at)?;
        Some((u32::try_from(line).ok()?, u32::try_from(chars + suffix.chars().count() + 1).ok()?))
    }
}

fn source_position(
    view: &CompiledWorldView<'_, ()>,
    files: &[Result<IndexedSource<'_>, SiteGap>],
    key: u128,
    site: u32,
) -> Result<(u32, u32), SiteGap> {
    let item = ItemKey(key);
    let id = view.lookup_item(item).ok_or(SiteGap::NoRow { item })?;
    let row = view.outline(id).ok_or(SiteGap::NoRow { item })?;
    let source = match files.get(crate::index(row.file_id)).ok_or(SiteGap::NoAnchor { item })? {
        Ok(source) => source,
        Err(gap) => return Err(*gap),
    };
    let past = SiteGap::Placement { item, gap: PositionGap::PastText };
    // A bad relative offset can still land in valid text in the next item.
    if site > row.span_len {
        return Err(past);
    }
    let at = crate::index(row.span_start.checked_add(site).ok_or(past)?);
    source.position(at).ok_or(past)
}

#[cfg(test)]
#[test]
fn indexed_positions_match_counted_at_every_byte() {
    use blaze_expand::PlaceOf;

    let arena = HeapArena::new();
    for text in ["", "\n\n", "a\r\nβ\t🦀e\u{301}\n", "last"] {
        let source = IndexedSource::new(text, arena.alloc());
        for at in 0..=text.len() + 1 {
            let expected = PlaceOf::Line.counted(text, at).zip(PlaceOf::Column.counted(text, at));
            assert_eq!(source.position(at), expected);
        }
    }
}

#[cfg(test)]
#[test]
fn indexed_positions_round_checkpoints_to_utf8_boundaries() {
    let arena = HeapArena::new();
    let mut bytes = [b'x'; 600];
    bytes[255..259].copy_from_slice("🦀".as_bytes());
    bytes[520] = b'\n';
    let text = crate::must_ok(core::str::from_utf8(&bytes), "decode source fixture");
    let source = IndexedSource::new(text, arena.alloc());
    assert_eq!(source.col_checkpoints.as_slice(), &[(255, 255), (511, 508)]);
    assert_eq!(source.position(255), Some((1, 256)));
    for at in 256..259 {
        assert_eq!(source.position(at), None);
    }
    assert_eq!(source.position(259), Some((1, 257)));
    assert_eq!(source.position(511), Some((1, 509)));
    assert_eq!(source.position(521), Some((2, 1)));
}

#[cfg(test)]
#[test]
fn indexed_positions_bound_long_line_scans() {
    let arena = HeapArena::new();
    let bytes = [b'x'; 1300];
    let text = crate::must_ok(core::str::from_utf8(&bytes), "decode source fixture");
    let short = IndexedSource::new(&text[..COL_CHECKPOINT_STRIDE], arena.alloc());
    assert!(short.col_checkpoints.is_empty());
    let source = IndexedSource::new(text, arena.alloc());
    assert_eq!(source.col_checkpoints.len(), 5);
    for at in 0..=text.len() {
        assert_eq!(source.position(at), Some((1, crate::must_ok(u32::try_from(at), "source byte offset") + 1)));
    }
    assert_eq!(source.position(text.len() + 1), None);
}

/// AIR omits imports. The insertion point counts exactly the foreign places before this one.
fn resolve_place<'a>(
    foreign: &[(u32, &'a str)],
    deps: TableView<'_, WorldFnId>,
    place: u32,
) -> Option<Binding<'a>> {
    match foreign.binary_search_by_key(&place, |entry| entry.0) {
        Ok(i) => Some(Binding::Foreign(foreign.get(i)?.1)),
        Err(i) => Some(Binding::Local(deps.get(place.checked_sub(u32::try_from(i).ok()?)?)?)),
    }
}

#[cfg(test)]
#[test]
fn mixed_places_preserve_local_order_and_caller_sites() {
    use blaze_build::compiled_world::{AirRow, CheckedBodyRow, CompiledWorldBuilder, OutlineRow};

    let arena = HeapArena::new();
    let mut world = CompiledWorldBuilder::new_in(arena.alloc());
    for key in [11, 22] {
        crate::must_ok(world.push_outline(OutlineRow {
            item_key: key, parent_item: u32::MAX, span_start: 2, span_len: 3,
            ..OutlineRow::default()
        }), "add outline");
    }
    // Two instances of one definition. The position belongs to a different item.
    for id in 0..2 {
        crate::must_ok(
            world.push_checked_body(CheckedBodyRow::default(), &[], &[], &[], &[], &[]),
            "add checked body",
        );
        let air = AirRow { fn_id: id, stage_flags: id, ..AirRow::default() };
        let calls = [WorldFnId(1), WorldFnId(0), WorldFnId(1)];
        crate::must_ok(world.push_air(air, &[], if id == 0 { &calls } else { &[] }), "add AIR row");
    }
    let view = crate::must_ok(world.view(), "view compiled world");
    let deps = crate::must_some(view.fn_emit_view(WorldFnId(0)), "function emission row").air_deps;
    let imports = [(0, "a"), (2, "b"), (3, "c"), (6, "d")];
    for (place, name) in imports {
        assert!(matches!(resolve_place(&imports, deps, place), Some(Binding::Foreign(n)) if n == name));
    }
    for (place, id) in [(1, 1), (4, 0), (5, 1)] {
        assert!(matches!(resolve_place(&imports, deps, place), Some(Binding::Local(t)) if t.0 == id));
    }
    assert!(resolve_place(&imports, deps, 7).is_none());
    let mixed = [(1, "external")];
    assert!(matches!(resolve_place(&mixed, deps, 0), Some(Binding::Local(WorldFnId(1)))));
    assert!(matches!(resolve_place(&mixed, deps, 1), Some(Binding::Foreign("external"))));
    assert!(matches!(resolve_place(&mixed, deps, 2), Some(Binding::Local(WorldFnId(0)))));
    let flags = crate::must_some(view.fn_emit_view(WorldFnId(1)), "function emission row").air.stage_flags;
    assert_eq!(flags, HAS_TRAPS);
    assert!(!can_inline(FnAttrs::NAKED));
    assert!(can_inline(0));
    assert_eq!(emission_tier(FnAttrs::NAKED), Tier::Fast);
    assert_eq!(emission_tier(0), Tier::Optimized);
    let files = [Ok(IndexedSource::new("a\nbcd next", arena.alloc()))];
    assert_eq!(source_position(&view, &files, 22, 1), Ok((2, 2)));
    let gap = SiteGap::NoAnchor { item: ItemKey(22) };
    assert_eq!(source_position(&view, &[Err(gap)], 22, 1), Err(gap));
    assert_eq!(source_position(&view, &files, 22, 4), Err(SiteGap::Placement {
        item: ItemKey(22), gap: PositionGap::PastText,
    }));
}

#[derive(Clone, Copy)]
enum Definition {
    Function(WorldFnId),
    Data(Space, u128),
}

struct BootstrapDeclares<'p, 'a> {
    shapes: ShapeDeduper<'static, Alloc<'p>>,
    view: &'p CompiledWorldView<'p, ()>,
    program: &'p EmitData<'a>,
    files: Buffer<'p, Result<IndexedSource<'p>, SiteGap>>,
    descriptor: Symbol,
    getter: Symbol,
    items: Map<Symbol, Definition, FixedState, Alloc<'p>>,
}

impl BootstrapDeclares<'_, '_> {
    fn canonical(&self, i: usize) -> Option<usize> {
        Some(self.shapes.representative(i)?.0)
    }

    /// Finish the escape scan before interning even the first body. A later
    /// function, a promoted constant or a vtable can expose an earlier address.
    fn plan_shapes<'s>(
        &mut self, target: TargetSpec, output: Alloc<'s>,
    ) -> Option<Buffer<'s, Symbol>> using alloc: Alloc<'_> {
        let abi = match target {
            TargetSpec::MacosArm64 => TargetAbi::AppleArm64,
            TargetSpec::LinuxArm64 => TargetAbi::Aapcs64,
            TargetSpec::LinuxX86_64 => TargetAbi::SysV64,
            TargetSpec::WindowsArm64 => TargetAbi::WindowsArm64,
        };
        let mut taken = LinearGuard::new(
            cap::Vec::from_elem(false, self.program.functions.len()),
            move |v| v.drop_with(alloc),
        );
        for data in self.program.statics.iter() {
            for word in data.words.iter() {
                let Some(t) = word.target else { continue };
                if t.space != Space::Func { continue; }
                let id = self.function(BodyId(t.symbol.0))?;
                *taken.get_mut(crate::index(id.0))? = true;
            }
        }
        for (i, f) in self.program.functions.iter().enumerate() {
            let body = f.func.view();
            let deps = self.view.fn_emit_view(WorldFnId(u32::try_from(i).ok()?))?.air_deps;
            let mut mark = |reference: RefId| {
                let rec = body.refs.get(reference.index())?;
                if RefKind::from_word(rec.kind)? == RefKind::Func {
                    if let Binding::Local(id) = resolve_place(f.foreign, deps, rec.place)? {
                        *taken.get_mut(crate::index(id.0))? = true;
                    }
                }
                Some(())
            };
            for at in 0..body.len() {
                if body.op(at) == blaze_lir::Op::FuncAddr {
                    mark(body.operands(at).reference())?;
                }
            }
            for reloc in body.data_relocs {
                mark(RefId(reloc.target))?;
            }
            for op in body.asm_operands {
                if AsmOperandKind::from_byte(op.kind)? == AsmOperandKind::Sym {
                    mark(RefId(op.aux))?;
                }
            }
        }
        // The entry stub refers to these roots by their original symbols.
        let is_entry = |symbol: Symbol| match self.program.entry {
            Entry::CMain { main } | Entry::RustMain { main } => symbol == main,
            Entry::LangStart { main, lang_start } => symbol == main || symbol == lang_start,
            Entry::Hosted { start } => symbol == start,
        };
        // PE uses compact layout. Keep the escaped symbols past the lifetime of
        // declarations so that the linker's folding pass preserves them too.
        let mut pinned: Buffer<'s, Symbol> = Buffer::new_in(output);
        let functions = &self.program.functions;
        for (i, &escaped) in taken.iter().enumerate() {
            let f = functions.get(i)?;
            if target == TargetSpec::WindowsArm64 && (escaped || is_entry(f.symbol)) {
                pinned.push(f.symbol);
            }
            if escaped {
                self.shapes.push(Err(Refusal::AddressTaken));
            } else if f.export_c_name.is_some() || is_entry(f.symbol) {
                self.shapes.push(Err(Refusal::ExternallyVisible));
            } else if !f.traps.is_empty() || !f.statics.is_empty() || !f.thread_locals.is_empty()
                || !f.vtables.is_empty() || !f.foreign.is_empty()
            {
                self.shapes.push(Err(Refusal::UnknownBody));
            } else {
                // No imports: place p resolves to air_deps[p]. Require the
                // complete ordered bindings in addition to identical LIR.
                let deps = self.view.fn_emit_view(WorldFnId(u32::try_from(i).ok()?))?.air_deps;
                self.shapes.push_lowered(abi, f.func.verified(), deps, |first| {
                    let row = self.view.fn_emit_view(WorldFnId(u32::try_from(first).ok()?))?;
                    Some((functions.get(first)?.func.verified(), row.air_deps))
                });
            }
        }
        Some(pinned)
    }

    fn function(&self, body: BodyId) -> Option<WorldFnId> {
        match *self.items.get(&Symbol(body.0))? {
            Definition::Function(id) => Some(id),
            Definition::Data(_, _) => None,
        }
    }
}

#[cfg(test)]
#[test]
fn distinct_private_definitions_share_exact_lir_without_source_text() {
    use crate::front::CompiledStatic;
    use blaze_build::compiled_world::{AirRow, CheckedBodyRow, CompiledWorldBuilder, OutlineRow};
    use blaze_export::DataWord;
    use blaze_lir::builder::{DataReloc, Param, Variadic};
    use blaze_lir::func::Conv;
    use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};

    let arena = HeapArena::new();
    let alloc = arena.alloc();
    let mut world = CompiledWorldBuilder::new_in(alloc);
    for item_key in [1, 2] {
        crate::must_ok(world.push_outline(OutlineRow {
            item_key, parent_item: u32::MAX, ..OutlineRow::default()
        }), "add outline");
    }
    let mut functions = Buffer::new_in(alloc);
    let mut items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
    // Only 1 and 2 may share. Caller 3 takes the address of 0 and calls 2.
    // Other identities escape via static/vtable (4, 5), export (6), entry (7, 9)
    // or a relocation in the caller's own constant (8).
    for i in 0..10u32 {
        let symbol = Symbol([crate::must_ok(u8::try_from(i), "symbol byte"); 32]);
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let params = [Param::of(Ty::PTR)];
        let sig = b.sig(Conv::C, Variadic::No, &params, &params);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p = b.param(Ty::PTR);
        if i == 3 {
            let addr = b.reference(RefKind::Func, 0);
            let direct = b.reference(RefKind::Func, 1);
            let target = b.reference(RefKind::Func, 2);
            let datum = b.data(&[0; 8], 3, &[DataReloc { offset: 0, target, addend: 0 }]);
            let fp = b.func_addr(addr);
            b.call(Flags::NONE, direct, sig, &[fp]);
            let ptr = b.data_addr(datum);
            b.ret(&[ptr]);
        } else {
            b.ret(&[p]);
        }
        functions.push(CompiledFn {
            symbol, display_name: if i == 2 { "other" } else { "id" },
            export_c_name: (i == 6).then_some("public_id"),
            func: crate::must_ok(b.finish_verified(), "verify LIR body"),
            traps: &[], statics: &[], thread_locals: &[], vtables: &[], foreign: &[],
        });
        assert!(items.insert(symbol, Definition::Function(WorldFnId(i))).is_none());
        let checked = CheckedBodyRow { fn_item: u32::from(i == 2), ..CheckedBodyRow::default() };
        crate::must_ok(world.push_checked_body(checked, &[], &[], &[], &[], &[]), "add checked body");
        let deps = [WorldFnId(0), WorldFnId(2), WorldFnId(8)];
        let air = AirRow { fn_id: i, ..AirRow::default() };
        crate::must_ok(world.push_air(air, &[], if i == 3 { &deps } else { &[] }), "add AIR row");
    }
    let mut statics = Buffer::new_in(alloc);
    for (space, index) in [(Space::Static, 4usize), (Space::Vtable, 5usize)] {
        let symbol = Symbol([crate::must_ok(u8::try_from(index), "symbol byte") + 6; 32]);
        let item = ItemKey(crate::must_ok(u128::try_from(index), "item key"));
        let target = Target { space: Space::Func, symbol: functions[index].symbol };
        let word = DataWord { at: 0, target: Some(target), addend: 0 };
        statics.push(CompiledStatic {
            export_c_name: None,
            space, item, symbol, bytes: Buffer::from_slice_in(&[0; 8], alloc), align: 8,
            mutable: false, words: Buffer::from_slice_in(&[word], alloc), outside: Buffer::new_in(alloc),
        });
        assert!(items.insert(symbol, Definition::Data(space, item.0)).is_none());
    }
    let view = crate::must_ok(world.view(), "view compiled world");
    let program = EmitData {
        entry: Entry::LangStart { main: functions[7].symbol, lang_start: functions[9].symbol },
        functions,
        statics, files: Buffer::new_in(alloc),
        static_symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        vtable_symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
    };
    let mut runtime = BootstrapDeclares {
        shapes: ShapeDeduper::new_in(alloc), view: &view, program: &program,
        files: Buffer::new_in(alloc), items,
        descriptor: Symbol([11; 32]), getter: Symbol([12; 32]),
    };
    let pinned = with alloc = alloc { crate::must_some(runtime.plan_shapes(TargetSpec::WindowsArm64, alloc), "plan function shapes") };
    assert_eq!(pinned.as_slice(), &[0u8, 4, 5, 7, 8, 9].map(|i| Symbol([i; 32])));
    assert_eq!(runtime.canonical(0), Some(0));
    assert_eq!(runtime.canonical(1), Some(1));
    assert_eq!(runtime.canonical(2), Some(1));
    for index in 3..10 {
        assert_eq!(runtime.canonical(index), Some(index));
    }
    let stats = runtime.shapes.stats();
    assert_eq!((stats.nominal_instances, stats.canonical_shapes), (10, 9));
    assert_eq!((stats.address_taken, stats.externally_visible), (4, 3));
    assert_eq!(stats.ineligible, 8);
    assert_eq!(stats.dedup_ratio(), 1.0 / 10.0);
    let deps = crate::must_some(view.fn_emit_view(WorldFnId(3)), "function emission row").air_deps;
    let names = BootstrapNames {
        refs: (&program.functions[3], deps), imports: &[], runtime: &runtime,
    };
    assert_eq!(names.name(Outside::Func(0)), Some(Named::Symbol(program.functions[0].symbol)));
    assert_eq!(names.name(Outside::Func(1)), Some(Named::Symbol(program.functions[1].symbol)));
    assert_eq!(names.name(Outside::Func(2)), Some(Named::Symbol(program.functions[8].symbol)));
}

/// Bind before any rewrite that may prune, reorder or duplicate a sink.
pub(crate) struct TrapSources<'s, 'a> {
    origins: Buffer<'s, TrapOrigin>,
    sources: Buffer<'s, Option<&'a TrapSource>>,
}

impl<'s, 'a> TrapSources<'s, 'a> {
    pub(crate) fn new(alloc: Alloc<'s>) -> Self {
        Self { origins: Buffer::new_in(alloc), sources: Buffer::new_in(alloc) }
    }

    pub(crate) fn bind<'v>(
        &mut self, view: View<'_>, traps: &'a [TrapSource], scratch: Bump<'v>,
    ) -> Result<Option<(&'v [u8], &'v [u32])>, InlineError> {
        // Plain unsourced sinks can stay Unreachable. Restoration counts
        // them exactly like newly synthesized sinks.
        if traps.is_empty() && !view.ops.contains(&Op::Trap.to_byte()) {
            return Ok(None);
        }
        if view.ops.len() != view.data.len() {
            return Err(InlineError::Refused { inst: 0, what: "mismatched trap input columns" });
        }
        let ops = scratch.alloc_slice_copy(view.ops);
        let data = scratch.alloc_slice_copy(view.data);
        let base = self.sources.len();
        bind_traps(ops, data, |origin| {
            let key = u32::try_from(self.origins.len()).ok()?;
            let mapped = match origin {
                TrapOrigin::Explicit(code) => TrapOrigin::Explicit(code),
                TrapOrigin::Unreachable(_) => {
                    let index = u32::try_from(self.sources.len()).ok()?;
                    self.sources.push(None);
                    TrapOrigin::Unreachable(index)
                }
            };
            self.origins.push(mapped);
            Some(key)
        }).ok_or(InlineError::Refused { inst: 0, what: "too many inline trap identities" })?;
        // Sparse and unsorted inputs are legal. Match apply_trap_sources'
        // first-row rule for duplicate ordinals.
        for source in traps {
            let slot = base.checked_add(crate::index(source.ordinal)).and_then(|i| self.sources.get_mut(i))
                .ok_or(InlineError::Refused { inst: 0, what: "trap ordinal outside original inline body" })?;
            if slot.is_none() {
                *slot = Some(source);
            }
        }
        Ok(Some((ops, data)))
    }

    pub(crate) fn restore(
        &self, func: &mut blaze_lir::Func<Alloc<'s>>, alloc: Alloc<'s>,
    ) -> Result<Buffer<'s, TrapSource>, InlineError> {
        let mut traps = Buffer::new_in(alloc);
        if !self.origins.is_empty() {
            if func.ops.len() != func.data.len() {
                return Err(InlineError::Refused { inst: 0, what: "mismatched trap output columns" });
            }
            // Walk the actual splice, never the sorted, deduplicated read list.
            // Unsourced and synthetic sinks still consume a layout ordinal.
            let mut missing = None;
            restore_traps(&mut func.ops, &mut func.data, &self.origins, |inst, ordinal, index| {
                if let Some(index) = index {
                    // Every Unreachable origin stores the slot pushed by bind.
                    match self.sources.get(crate::index(index)).copied() {
                        Some(Some(source)) => traps.push(TrapSource { ordinal, ..*source }),
                        Some(None) => {}
                        None => missing = Some(inst),
                    }
                }
            }).ok_or(InlineError::Refused { inst: 0, what: "unknown inline trap identity or ordinal overflow" })?;
            if let Some(inst) = missing {
                return Err(InlineError::Refused { inst, what: "missing inline trap source slot" });
            }
        }
        Ok(traps)
    }
}

/// One namespace per inline plan. Only the two rewritten columns need to
/// outlive a lookup. Repeated calls share them, including calls via wrappers.
struct InlineTraps<'s, 'a> {
    columns: Map<BodyId, (&'s [u8], &'s [u32]), FixedState, Alloc<'s>>,
    mapping: TrapSources<'s, 'a>,
    error: Option<InlineError>,
}

struct InlineBodies<'s, 'r, 'p, 'a> {
    runtime: &'r BootstrapDeclares<'p, 'a>,
    scratch: Bump<'s>,
    policy: InlinePolicy,
    traps: RefCell<InlineTraps<'s, 'a>>,
}

impl<'s, 'r, 'p, 'a> InlineBodies<'s, 'r, 'p, 'a> {
    fn bind<'v>(&'v self, f: &'v CompiledFn<'a>) -> Result<View<'v>, InlineError> {
        let view = f.func.view();
        let id = BodyId(f.symbol.0);
        let mut state = self.traps.borrow_mut();
        if let Some(&(ops, data)) = state.columns.get(&id) {
            return Ok(View { ops, data, ..view });
        }
        let (ops, data) = match state.mapping.bind(view, f.traps, self.scratch)? {
            Some(columns) => columns,
            None => return Ok(view),
        };
        let _ = state.columns.insert(id, (ops, data));
        Ok(View { ops, data, ..view })
    }
}

impl Bodies for InlineBodies<'_, '_, '_, '_> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        let runtime = self.runtime;
        let id = runtime.function(from)?;
        let caller = runtime.program.functions.get(crate::index(id.0))?;
        let rec = caller.func.view().refs.get(reference.index())?;
        if RefKind::from_word(rec.kind)? != RefKind::Func {
            return None;
        }
        let deps = runtime.view.fn_emit_view(id)?.air_deps;
        let Binding::Local(to) = resolve_place(caller.foreign, deps, rec.place)? else { return None };
        let callee = runtime.program.functions.get(runtime.canonical(crate::index(to.0))?)?;
        let view = callee.func.view();
        if !can_inline(view.head.attrs) || !self.policy.admits_body(view) {
            return None;
        }
        match self.bind(callee) {
            Ok(body) => Some((BodyId(callee.symbol.0), body)),
            Err(err) => {
                // Bodies::callee cannot return an error. Fail the entire plan.
                self.traps.borrow_mut().error = Some(err);
                None
            }
        }
    }
}

struct BootstrapNames<'p, 'a> {
    refs: (&'p CompiledFn<'a>, TableView<'p, WorldFnId>),
    imports: &'p [ImportedRef],
    runtime: &'p BootstrapDeclares<'p, 'a>,
}

impl Names for BootstrapNames<'_, '_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        let program = self.runtime.program;
        // Guided inlining allocates fresh places per kind. A residual call
        // (including a foreign panic routine), static, vtable or TLS access
        // still belongs to the original callee's directory.
        let (kind, place) = match of {
            Outside::Func(p) => (RefKind::Func, p),
            Outside::Static(p) => (RefKind::Static, p),
            Outside::Vtable(p) => (RefKind::Vtable, p),
            Outside::Tls(p) => (RefKind::Tls, p),
            Outside::TlsDesc => return Some(Named::Symbol(self.runtime.descriptor)),
            Outside::TlsGetter => return Some(Named::Symbol(self.runtime.getter)),
        };
        // Keep the wire values in RefKind::ALL order.
        let word: u32 = match kind {
            RefKind::Func => 0,
            RefKind::Static => 1,
            RefKind::Tls => 2,
            RefKind::Data => 3,
            RefKind::Vtable => 4,
        };
        let ((body, deps), place) = match self.imports.binary_search_by_key(
            &(word, place), |r| (r.rec.kind, r.rec.place),
        ) {
            Ok(i) => {
                let import = self.imports.get(i)?;
                let id = self.runtime.function(import.source_body)?;
                let body = program.functions.get(crate::index(id.0))?;
                if import.source_ref == ImportedRef::DIRECT_BODY_REF {
                    let index = self.runtime.canonical(crate::index(id.0))?;
                    return (kind == RefKind::Func).then_some(Named::Symbol(program.functions.get(index)?.symbol));
                }
                let source = body.func.view().refs.get(import.source_ref.index())?;
                if source.kind != import.rec.kind {
                    return None;
                }
                let deps = self.runtime.view.fn_emit_view(id)?.air_deps;
                ((body, deps), source.place)
            }
            Err(_) => (self.refs, place),
        };
        match kind {
            RefKind::Data => None,
            RefKind::Func => {
                match resolve_place(body.foreign, deps, place)? {
                    Binding::Foreign(name) => Some(Named::C(name)),
                    Binding::Local(id) => {
                        let index = self.runtime.canonical(crate::index(id.0))?;
                        Some(Named::Symbol(program.functions.get(index)?.symbol))
                    }
                }
            }
            RefKind::Static => {
                program.static_symbols.get(body.statics.get(crate::index(place))?).copied()
            }
            RefKind::Vtable => {
                let table = body.vtables.get(crate::index(place))?;
                Some(Named::Symbol(*program.vtable_symbols.get(table)?))
            }
            RefKind::Tls => {
                let key = body.thread_locals.get(crate::index(place))?;
                match *program.static_symbols.get(key)? {
                    Named::Symbol(symbol) => Some(Named::Symbol(symbol)),
                    Named::C(_) | Named::WeakC(_) => None,
                }
            }
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

pub fn tls_getter() -> Symbol {
    Symbol(ContentId::of("blaze-bootstrap TLS runtime 1", b"getter").0)
}

pub fn tls_descriptor() -> Symbol {
    Symbol(ContentId::of("blaze-bootstrap TLS runtime 1", b"descriptor").0)
}

fn target_tls_descriptor(target: TargetSpec) -> Symbol {
    match target {
        TargetSpec::WindowsArm64 => blaze_code::tls::windows_descriptor(),
        TargetSpec::MacosArm64 | TargetSpec::LinuxArm64 | TargetSpec::LinuxX86_64 => tls_descriptor(),
    }
}

pub fn tls_ender() -> Symbol {
    Symbol(ContentId::of("blaze-bootstrap TLS runtime 1", b"ender").0)
}

fn tls_declaration(t: Target, getter: Symbol, descriptor: Symbol) -> Option<Declare<'static>> {
    if t.space == Space::Func && t.symbol == getter {
        return Some(Declare { kind: DeclaredKind::TlsGetter, item: 0, name: &[] });
    }
    if t.space == Space::Static && t.symbol == descriptor {
        return Some(Declare { kind: DeclaredKind::TlsDescriptor, item: 0, name: &[] });
    }
    None
}

// Bootstrap links by the canonical symbol, distinguishing instances of one item.
fn declaration(space: Space, symbol: &Symbol, item: u128) -> Option<Declare<'_>> {
    match space {
        Space::Func => Some(Declare { kind: DeclaredKind::Instance, item, name: &symbol.0 }),
        Space::Static => Some(Declare { kind: DeclaredKind::Static, item, name: &[] }),
        Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item, name: &symbol.0 }),
        Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item, name: &[] }),
        Space::Outside | Space::WeakOutside => None,
    }
}

impl Declares for BootstrapDeclares<'_, '_> {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        if let Some(row) = tls_declaration(t, self.getter, self.descriptor) {
            return Some(row);
        }
        let (symbol, &definition) = self.items.get_key_value(&t.symbol)?;
        let (space, item) = match definition {
            Definition::Function(id) => {
                let row = self.view.fn_emit_view(id)?;
                (Space::Func, self.view.outline(WorldItemId(row.checked.fn_item))?.item_key)
            }
            Definition::Data(space, item) => (space, item),
        };
        if t.space != space {
            return None;
        }
        declaration(space, symbol, item)
    }
}

// Keep naked assembly intact before the emitter takes its naked-function route.
fn emission_tier(attrs: u32) -> Tier {
    if attrs & FnAttrs::NAKED != 0 { Tier::Fast } else { Tier::Optimized }
}

fn can_inline(attrs: u32) -> bool {
    emission_tier(attrs) == Tier::Optimized
}

/// A cache hit never counts as a new emission, even after a Fast refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LazyEmitKind {
    CacheHit,
    FastDirect,
    FastEmit,
    OptFallback,
    OptRequested,
}

fn try_direct<'s, 'a>(
    func: Verified<'_>,
    names: &'s impl Names,
    traps: &[TrapSource],
    display_name: &str,
    target: TargetSpec,
    scratch: Alloc<'s>,
    alloc: Alloc<'a>,
) -> Result<Option<Emitted<'s>>, BootstrapError<'a>> {
    let machine = target.machine();
    // Match OptRecordAbiOpts::for_machine_fast (platform ABI, no private
    // clobber promises). Calls must stay indirect through the JIT's slots.
    let opts = DirectIselOpts::new(machine, CallMode::GotSlot);
    if machine.arch != Arch::Arm64
        || !is_verified_lir_direct_eligible(func, Some(machine.os), opts.internal_fast, scratch)
    {
        return Ok(None);
    }
    let mut emitted = match select_stage_b_cold_direct_isel(&func, names, opts, scratch) {
        Ok(out) => out.emitted,
        Err(SinkBridgeError::Direct(DirectIselError::UnsupportedOp { .. })) => return Ok(None),
        Err(err) => return Err(BootstrapError::Emit(fmt_msg(
            format_args!("direct selection failed for `{display_name}`: {err}"), alloc,
        ))),
    };
    finish_stream(func.view(), &mut emitted, traps, scratch).map_err(|err| BootstrapError::Emit(fmt_msg(
        format_args!("finishing direct record for `{display_name}`: {err}"), alloc,
    )))?;
    Ok(Some(emitted))
}

fn refused_op(err: &RecordEmitError) -> bool {
    use blaze_lir::legalize::LegalizeError;
    matches!(err,
        RecordEmitError::Emit(EmitError::Unsupported { .. })
        | RecordEmitError::Emit(EmitError::Selector {
            op: Some(_), error: TierError::Refused { .. }, ..
        })
        | RecordEmitError::Emit(EmitError::Legalize(LegalizeError::Refused { .. }))
        | RecordEmitError::Legalize(LegalizeError::Refused { .. })
    )
}

fn emit_record<'s>(
    func: Verified<'_>,
    names: &impl Names,
    tier: Tier,
    traps: &[TrapSource],
    target: TargetSpec,
    scratch: Alloc<'s>,
) -> Result<Emitted<'s>, RecordEmitError> {
    let (emitted, _, _) = emit_opt_record_with_profile(
        func,
        names,
        &RoutinePlaces::NONE,
        target.machine(),
        match tier {
            Tier::Fast => EmitProfile::Fast,
            Tier::Optimized => EmitProfile::MidOpt,
        },
        traps,
        scratch,
    )?;
    Ok(emitted)
}

fn seal_record<'s, 'a>(
    mut emitted: Emitted<'s>,
    declares: &dyn Declares,
    display_name: &str,
    target: TargetSpec,
    alloc: Alloc<'a>,
) -> Result<blaze_tier::record::Sealed<'s>, BootstrapError<'a>> {
    declare(&mut emitted, declares).map_err(|err| BootstrapError::Record(fmt_msg(
        format_args!("declare failed for `{display_name}`: {err}"), alloc,
    )))?;
    target.seal(emitted).map_err(|err| BootstrapError::Record(fmt_msg(
        format_args!("seal failed for `{display_name}`: {err}"), alloc,
    )))
}

/// The reference places of each generated TLS routine are its C imports in
/// blaze-build order. The host supplies the descriptor and startup code.
struct TlsNames<'a>(&'a [&'a str]);

impl Names for TlsNames<'_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        match of {
            Outside::Func(place) => Some(Named::C(*self.0.get(crate::index(place))?)),
            Outside::TlsDesc => Some(Named::Symbol(tls_descriptor())),
            Outside::TlsGetter => Some(Named::Symbol(tls_getter())),
            Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_) => None,
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

impl Declares for TlsNames<'_> {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        tls_declaration(t, tls_getter(), tls_descriptor())
    }
}

fn tls_record<'a>(
    func: Verified<'_>,
    imports: &[&str],
    display_name: &str,
    target: TargetSpec,
    alloc: Alloc<'a>,
) -> Result<Buffer<'a, u8>, BootstrapError<'a>> {
    let names = TlsNames(imports);
    let emitted = emit_record(func, &names, Tier::Optimized, &[], target, alloc)
        .map_err(|err| BootstrapError::Emit(fmt_msg(
            format_args!("native emit failed for `{display_name}`: {err}"), alloc,
        )))?;
    let sealed = seal_record(emitted, &names, display_name, target, alloc)?;
    let bytes = encoded(&sealed, alloc);
    Ok(Buffer::from_cap(bytes.into_vec(), alloc))
}

/// Emit the getter and destructor (in that order) when TLS is first required.
pub fn tls_records<'a>(
    target: TargetSpec,
    alloc: Alloc<'a>,
) -> Result<(Buffer<'a, u8>, Buffer<'a, u8>), BootstrapError<'a>> {
    let getter = index::getter(alloc).map_err(|err| BootstrapError::Emit(fmt_msg(
        format_args!("building thread-local getter: {err:?}"), alloc,
    )))?;
    let ender = index::ender(alloc).map_err(|err| BootstrapError::Emit(fmt_msg(
        format_args!("building thread-local destructor: {err:?}"), alloc,
    )))?;
    Ok((
        tls_record(getter.verified(), &index::GETTER_IMPORTS, "tls_getter", target, alloc)?,
        tls_record(ender.verified(), &index::ENDER_IMPORTS, "tls_ender", target, alloc)?,
    ))
}

const EMIT_PROGRESS_INTERVAL: usize = 16_384;

type Encoded<'a> = Result<(Buffer<'a, u8>, Tier, usize), BootstrapError<'a>>;

/// One exclusive lane in a batch. The host joins every lane before returning.
/// The shared declarations and all original bodies stay frozen for the batch.
/// Never allocate through their arena handles, even for an error message.
pub struct EmitWorker<'p, 'a> {
    runtime: &'p BootstrapDeclares<'p, 'a>,
    cache: Option<&'p dyn FnCodeCache>,
    target: TargetSpec,
    heap: &'a Heap,
    start: usize,
    end: usize,
    stride: usize,
    records: Buffer<'a, Option<Encoded<'a>>>,
}

impl EmitWorker<'_, '_> {
    /// Run this lane once. Only encoded records or diagnostics escape scratch.
    pub fn run(&mut self) {
        let mut arena = HeapArena::new();
        let mut i = self.start;
        while i < self.end {
            if self.runtime.canonical(i) != Some(i) {
                self.records.push(None);
                i += self.stride;
                continue;
            }
            let result = emit_one(self.runtime, i, self.target, arena.bump(), self.heap.alloc(), self.cache);
            self.records.push(Some(result));
            arena.reset();
            i += self.stride;
        }
    }
}

/// Keep residual references so wrappers can inline even if a nested
/// precondition call survives until MidOpt folds the guard.
fn inline_mid<'s, 'a>(
    compiled: &CompiledFn<'a>,
    runtime: &BootstrapDeclares<'_, 'a>,
    scratch: Bump<'s>,
) -> Result<(GuidedInlined<Alloc<'s>>, Buffer<'s, TrapSource>), InlineError> {
    let alloc = scratch.alloc();
    // No profile is available during bootstrap. Give hinted wrappers room
    // for 128 instructions and scale discretionary work with the original root.
    let policy = InlinePolicy {
        cost_threshold: 64,
        max_growth: 1024 + u32::try_from((compiled.func.view().len() / 2).min(3072))
            .map_err(|_| InlineError::Refused { inst: 0, what: "inline growth overflow" })?,
        ..InlinePolicy::default()
    };
    let bodies = InlineBodies {
        runtime, scratch, policy,
        traps: RefCell::new(InlineTraps {
            columns: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            mapping: TrapSources::new(alloc),
            error: None,
        }),
    };
    let mut result = inline_guided(
        bodies.bind(compiled)?, BodyId(compiled.symbol.0), &bodies, &NoWeights,
        bodies.policy, alloc,
    )?;
    let state = bodies.traps.into_inner();
    if let Some(error) = state.error {
        return Err(error);
    }
    let traps = state.mapping.restore(&mut result.func, alloc)?;
    Ok((result, traps))
}

// GuidedInlined promises caller_ref order. Only reorder the detached directory
// at the emission boundary, where names are keyed by kind and place.
fn emission_imports(imports: &mut [ImportedRef]) -> &[ImportedRef] {
    imports.sort_unstable_by_key(|r| (r.rec.kind, r.rec.place));
    imports
}

#[cfg(test)]
#[test]
fn midopt_inlines_ub_guard_through_wrapper_over_trivial_limit() {
    check_midopt_wrapper(false, false, None);
}

#[cfg(test)]
#[test]
fn midopt_inlines_open_wrapper_preserving_foreign_place() {
    check_midopt_wrapper(true, false, None);
}

#[cfg(test)]
#[test]
fn nested_inline_copies_preserve_sparse_trap_sources_and_explicit_codes() {
    check_midopt_wrapper(false, true, None);
}

#[cfg(test)]
#[test]
fn repeated_wrappers_are_costed_after_slot_elimination() {
    use blaze_lir::func::Inline;
    for hint in [Inline::None, Inline::Hint, Inline::Always] {
        check_midopt_wrapper(false, false, Some(hint));
        check_midopt_wrapper(false, true, Some(hint));
    }
}

#[cfg(test)]
#[test]
fn oversized_slot_wrapper_keeps_its_original_body() {
    use blaze_lir::builder::{MemAttrs, Param, Variadic};
    use blaze_lir::func::{Conv, Inline, SlotKind};
    use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};

    let arena = HeapArena::new();
    let alloc = arena.alloc();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let slot = b.slot(8, 3, SlotKind::Temp);
    let addr = b.slot_addr(slot);
    let value = b.iconst(Ty::I64, 1);
    for _ in 0..InlinePolicy::default().max_callee_insts {
        b.store(Flags::NONE, value, addr, 0, MemAttrs::aligned(3));
    }
    let output = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
    b.ret(&[output]);
    let raw = crate::must_ok(b.finish_verified(), "verify LIR body");
    let (prepared, _) = crate::must_ok(crate::front::prepare_inline_body(
        raw.verified(), &[], "large", &mut HeapArena::new(), arena.bump(), &mut [],
    ), "prepare inline body");
    assert_eq!(prepared.view(), raw.view());
}

#[cfg(test)]
fn check_midopt_wrapper(open: bool, sourced: bool, repeated: Option<blaze_lir::func::Inline>) {
    use blaze_build::compiled_world::{AirRow, CheckedBodyRow, CompiledWorldBuilder, OutlineRow};
    use blaze_code::record::TrapKind;
    use blaze_lir::builder::{MemAttrs, Param, Variadic};
    use blaze_lir::func::{Conv, Inline, SlotKind};
    use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};

    let arena = HeapArena::new();
    let alloc = arena.alloc();
    let mut world = CompiledWorldBuilder::new_in(alloc);
    crate::must_ok(world.push_outline(OutlineRow {
        item_key: 1, parent_item: u32::MAX, ..OutlineRow::default()
    }), "add outline");
    let before = TrapSource { ordinal: 0, kind: TrapKind::LetElse, site: Some((11, 5)), subject: None };
    let between = TrapSource { ordinal: 1, kind: TrapKind::LetElse, site: Some((11, 14)), subject: None };
    let after = TrapSource { ordinal: 2, kind: TrapKind::BodyEnd, site: Some((11, 23)), subject: None };
    let wrapper = TrapSource { ordinal: 1, kind: TrapKind::AfterPanic, site: Some((22, 7)), subject: None };
    let leaf = TrapSource { ordinal: 0, kind: TrapKind::MatchNoArm, site: Some((33, 9)), subject: None };
    let sources: [&[TrapSource]; 3] = [&[after, before, between], &[wrapper], &[leaf]];
    let mut functions = Buffer::new_in(alloc);
    let mut items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
    // Caller -> wrapper -> check_language_ub. In the open case a foreign
    // routine occupies place zero, which in the caller names the wrapper.
    for (i, display_name) in ["caller", "from_raw_parts", "check_language_ub"].into_iter().enumerate() {
        // Isolate the wrapper's remapped trap in the five-copy case.
        let sourced = sourced && (repeated.is_none() || i == 1);
        let id = WorldFnId(crate::must_ok(u32::try_from(i), "function index"));
        let symbol = Symbol([crate::must_ok(u8::try_from(i), "symbol byte"); 32]);
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I8)]);
        b.set_signature(sig);
        if i == 2 {
            b.set_attrs(FnAttrs::default().with_inline(Inline::Always));
        } else if i == 1 {
            if let Some(hint) = repeated {
                b.set_attrs(FnAttrs::default().with_inline(hint));
            }
        }
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        if sourced {
            let first = b.create_block(BlockKind::Cold);
            let next = b.create_block(BlockKind::Normal);
            let x = b.iconst(Ty::I8, 0);
            let skip = b.icmp(blaze_lir::IntCond::Eq, x, x);
            b.br(Flags::NONE, skip, (next, &[]), (first, &[]));
            b.begin(first);
            if i == 2 {
                b.trap(1);
            } else {
                b.unreachable();
            }
            b.begin(next);
        }
        let value = if i == 2 {
            b.iconst(Ty::I8, 0)
        } else {
            let local = b.reference(RefKind::Func, u32::from(open && i == 1));
            let mut result = b.call(Flags::NONE, local, sig, &[]);
            if repeated.is_some() && i == 0 {
                // Five uses, as in core's copy_from_slice_impl -> slice::len.
                for _ in 1..5 {
                    let again = b.call(Flags::NONE, local, sig, &[]);
                    result = b.binary(Op::Add, Flags::NONE, result, again);
                }
            } else if repeated.is_some() && i == 1 {
                let continuation = b.create_block(BlockKind::Normal);
                if repeated == Some(Inline::Hint) {
                    let empty = b.create_block(BlockKind::Normal);
                    let zero = b.iconst(Ty::I8, 0);
                    let check = b.icmp(blaze_lir::IntCond::Eq, result, zero);
                    b.br(Flags::NONE, check, (empty, &[]), (continuation, &[]));
                    b.begin(empty);
                    b.ret(&[zero]);
                } else {
                    b.jump((continuation, &[]));
                }
                b.begin(continuation);
                if sourced && repeated == Some(Inline::Hint) {
                    // Slot-free. Dead arithmetic pushes the raw body over
                    // 40, but its live chain alone exceeds the unhinted cap.
                    let base = result;
                    for _ in 0..24 {
                        let _ = b.binary(Op::Sub, Flags::NONE, result, base);
                        result = b.binary(Op::Add, Flags::NONE, result, base);
                    }
                } else {
                    let slot = b.slot(1, 0, SlotKind::Temp);
                    let addr = b.slot_addr(slot);
                    for _ in 0..20 {
                        b.store(Flags::NONE, result, addr, 0, MemAttrs::aligned(0));
                        result = b.load(Ty::I8, Flags::NONE, addr, 0, MemAttrs::aligned(0));
                    }
                }
            } else if sourced && i == 0 {
                let middle = b.create_block(BlockKind::Cold);
                let resume = b.create_block(BlockKind::Normal);
                let zero = b.iconst(Ty::I8, 0);
                let stop = b.icmp(blaze_lir::IntCond::Eq, result, zero);
                b.br(Flags::NONE, stop, (middle, &[]), (resume, &[]));
                b.begin(middle);
                b.unreachable();
                b.begin(resume);
                let again = b.call(Flags::NONE, local, sig, &[]);
                result = b.binary(Op::Add, Flags::NONE, result, again);
            } else if i == 1 && open {
                let foreign = b.reference(RefKind::Func, 0);
                let arg = b.call(Flags::NONE, foreign, sig, &[]);
                result = b.binary(Op::Add, Flags::NONE, result, arg);
            } else if i == 1 {
                let arg = b.iconst(Ty::I8, 1);
                for _ in 0..16 {
                    result = b.binary(Op::Add, Flags::NONE, result, arg);
                }
            }
            result
        };
        if sourced {
            let last = b.create_block(BlockKind::Cold);
            let exit = b.create_block(BlockKind::Normal);
            let zero = b.iconst(Ty::I8, 0);
            let ok = b.icmp(blaze_lir::IntCond::Eq, value, zero);
            b.br(Flags::NONE, ok, (exit, &[]), (last, &[]));
            b.begin(last);
            b.unreachable();
            b.begin(exit);
        }
        b.ret(&[value]);
        let raw = crate::must_ok(b.finish_verified(), "verify LIR body");
        let traps = if sourced { sources[i] } else { &[] };
        let (func, traps) = if repeated.is_some() && i == 1 {
            assert!(!blaze_lir::inline::tiny_body(raw.view()));
            let (compact, remapped) = crate::must_ok(crate::front::prepare_inline_body(
                raw.verified(), traps, display_name, &mut HeapArena::new(), arena.bump(), &mut [0; 2],
            ), "prepare inline body");
            assert!(blaze_lir::inline::tiny_body(compact.view()));
            assert_eq!(compact.view().head.attrs, raw.view().head.attrs);
            assert_eq!(compact.view().refs, raw.view().refs);
            if sourced {
                // The constant branch prunes the first, unsourced sink.
                assert_eq!(remapped, &[TrapSource { ordinal: 0, ..wrapper }]);
                if repeated == Some(Inline::Hint) {
                    assert!(compact.view().len() > blaze_lir::inline::TINY_INSTS);
                }
            }
            (compact, remapped)
        } else {
            (raw, traps)
        };
        functions.push(CompiledFn {
            symbol, display_name, export_c_name: None, func,
            traps, statics: &[], thread_locals: &[], vtables: &[],
            foreign: if i == 1 && open { &[(0, "external")] } else { &[] },
        });
        assert!(items.insert(symbol, Definition::Function(id)).is_none());
        crate::must_ok(
            world.push_checked_body(CheckedBodyRow::default(), &[], &[], &[], &[], &[]),
            "add checked body",
        );
        let dep = [WorldFnId(id.0 + 1)];
        let air = AirRow { fn_id: id.0, stage_flags: if sourced { HAS_TRAPS } else { 0 }, ..AirRow::default() };
        crate::must_ok(world.push_air(air, &[], if i == 2 { &[] } else { &dep }), "add AIR row");
    }
    let view = crate::must_ok(world.view(), "view compiled world");
    let program = EmitData {
        entry: Entry::RustMain { main: functions[0].symbol }, functions,
        statics: Buffer::new_in(alloc), files: Buffer::new_in(alloc),
        static_symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        vtable_symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
    };
    let mut runtime = BootstrapDeclares {
        shapes: ShapeDeduper::new_in(alloc),
        view: &view, program: &program, files: Buffer::new_in(alloc), items,
        descriptor: Symbol([3; 32]), getter: Symbol([4; 32]),
    };
    let caller = &program.functions[0];
    let target = if sourced { TargetSpec::WindowsArm64 } else { TargetSpec::LinuxArm64 };
    let pinned = with alloc = alloc { crate::must_some(runtime.plan_shapes(target, alloc), "plan function shapes") };
    if sourced {
        assert_eq!(pinned.as_slice(), &[caller.symbol]);
    } else {
        assert!(pinned.is_empty());
    }
    let row = crate::must_some(view.fn_emit_view(WorldFnId(0)), "function emission row");
    assert_eq!(emission_tier(caller.func.view().head.attrs), Tier::Optimized);
    let (result, traps) = crate::must_ok(inline_mid(caller, &runtime, arena.bump()), "inline wrapper");
    assert_eq!(result.read.as_slice(), &[BodyId([1; 32]), BodyId([2; 32])]);
    let body = crate::must_ok(verify_in(result.func.view(), alloc), "verify inlined body").view();
    if sourced && repeated.is_some() {
        assert_eq!(traps.len(), 5);
        for (index, trap) in traps.iter().enumerate() {
            let ordinal = crate::must_ok(u32::try_from(index), "trap ordinal");
            assert_eq!(*trap, TrapSource { ordinal, ..wrapper });
        }
    } else if sourced {
        // Each wrapper's unsourced first sink leaves a gap. Its leaf's
        // explicit trap consumes no ordinal, even with a colliding code.
        assert_eq!(traps.as_slice(), &[
            before, TrapSource { ordinal: 2, ..leaf }, TrapSource { ordinal: 3, ..wrapper },
            TrapSource { ordinal: 4, ..between },
            TrapSource { ordinal: 6, ..leaf }, TrapSource { ordinal: 7, ..wrapper },
            TrapSource { ordinal: 8, ..after },
        ]);
        assert_eq!((0..body.len()).filter(|&i| body.op(i) == Op::Trap && body.data[i] == 1).count(), 2);
        // Reuse the original wrapper as a root with a fresh identity space.
        let (second, rows) = crate::must_ok(
            inline_mid(&program.functions[1], &runtime, arena.bump()),
            "inline wrapper",
        );
        assert_eq!(second.read.as_slice(), &[BodyId([2; 32])]);
        assert_eq!(rows.as_slice(), &[TrapSource { ordinal: 1, ..leaf }, TrapSource { ordinal: 2, ..wrapper }]);
    } else {
        assert!(traps.is_empty());
    }
    assert_eq!((0..body.len()).filter(|&i| body.op(i) == Op::Call).count(), usize::from(open));
    assert_eq!(result.imported_refs.len(), usize::from(open));
    if !open {
        return;
    }
    let mut imports = result.imported_refs;
    let mut direct = imports[0];
    direct.source_ref = ImportedRef::DIRECT_BODY_REF;
    let names = BootstrapNames {
        refs: (caller, row.air_deps), imports: emission_imports(&mut imports), runtime: &runtime,
    };
    assert_eq!(names.name(Outside::Func(0)), Some(Named::Symbol(program.functions[1].symbol)));
    assert_eq!(names.name(Outside::Func(1)), Some(Named::C("external")));
    let direct_names = BootstrapNames { imports: &[direct], ..names };
    assert_eq!(direct_names.name(Outside::Func(1)), Some(Named::Symbol(program.functions[1].symbol)));
}

fn emit_one<'a>(
    runtime: &BootstrapDeclares<'_, '_>,
    i: usize,
    target: TargetSpec,
    arena: Bump<'_>,
    alloc: Alloc<'a>,
    cache: Option<&dyn FnCodeCache>,
) -> Encoded<'a> {
    let scratch = arena.alloc();
    let view = runtime.view;
    let program = runtime.program;
    let compiled = program.functions.get(i).ok_or_else(|| BootstrapError::Emit(fmt_msg(
        format_args!("missing LIR function {i}"), alloc,
    )))?;
    let display_name = compiled.display_name;
    let row = u32::try_from(i).ok().and_then(|id| view.fn_emit_view(WorldFnId(id))).ok_or_else(|| BootstrapError::Emit(fmt_msg(
        format_args!("missing compiled function {i} for `{display_name}`"), alloc,
    )))?;
    let mut names = BootstrapNames {
        refs: (compiled, row.air_deps),
        imports: &[],
        runtime,
    };
    // Only inlining needs the other bodies. MidOpt handles scalar replacement,
    // constant folding and dead code elimination during emission.
    let original = compiled.func.verified();
    let mut plan;
    let tier = emission_tier(original.view().head.attrs);
    let (verified, traps) = if !row.air_deps.is_empty() && can_inline(original.view().head.attrs) {
        plan = inline_mid(compiled, runtime, arena)
            .map_err(|err| BootstrapError::Emit(fmt_msg(
                format_args!("LIR inlining failed for `{display_name}`: {err}"), alloc,
            )))?;
        let (inlined, spliced) = &mut plan;
        if inlined.read.is_empty() {
            (original, compiled.traps)
        } else {
            names.imports = emission_imports(&mut inlined.imported_refs);
            let verified = verify_in(inlined.func.view(), scratch).map_err(|err| BootstrapError::Emit(fmt_msg(
                format_args!("invalid inlined LIR for `{display_name}`: {err}"), alloc,
            )))?;
            (verified, spliced.as_slice())
        }
    } else {
        (original, compiled.traps)
    };
    let position = |item, site| source_position(view, &runtime.files, item, site);
    let (bytes, _, code_len) = encode_function(
        verified, &names, runtime, tier, traps, display_name, target, cache, position, scratch, alloc,
    )?;
    Ok((bytes, tier, code_len))
}

/// Key the exact body and symbol directory consumed by the emitter, including
/// any imports and source positions introduced by the AOT inliner.
fn encode_function<'s, 'a>(
    verified: Verified<'_>,
    names: &'s impl Names,
    declares: &dyn Declares,
    requested: Tier,
    traps: &[TrapSource],
    display_name: &str,
    target: TargetSpec,
    cache: Option<&dyn FnCodeCache>,
    mut position: impl FnMut(u128, u32) -> Result<(u32, u32), SiteGap>,
    scratch: Alloc<'s>,
    alloc: Alloc<'a>,
) -> Result<(Buffer<'a, u8>, LazyEmitKind, usize), BootstrapError<'a>> {
    let mut tier = requested;
    let (emitted, kind, pending) = loop {
        let pending = if let Some(cache) = cache {
            let key = compute_fn_cache_key(
                COMPILER_CODEGEN_VERSION, target, tier, verified, names, declares, traps, &mut position, scratch,
            ).map_err(|err| BootstrapError::Record(fmt_msg(
                format_args!("function cache key for `{display_name}`: {err:?}"), alloc,
            )))?;
            if let Some((hit, code_len)) = cache.get(&key, alloc) {
                // Sync covers the cache, not the allocator inside its result.
                // Reject foreign storage here so it drops on the calling lane.
                if !hit.allocator().same(alloc) {
                    return Err(BootstrapError::Emit(fmt_msg(
                        format_args!("cache returned a record from a different allocator for `{display_name}`"), alloc,
                    )));
                }
                return Ok((hit, LazyEmitKind::CacheHit, code_len));
            }
            Some((cache, key))
        } else {
            None
        };
        // AOT requests Fast only for naked functions, which must stay on
        // their dedicated route even if the selector refuses an operation.
        let lazy_fast = tier == Tier::Fast && verified.view().head.attrs & FnAttrs::NAKED == 0;
        if lazy_fast {
            if let Some(record) = try_direct(verified, names, traps, display_name, target, scratch, alloc)? {
                break (record, LazyEmitKind::FastDirect, pending);
            }
        }
        // A direct subset miss still gets Fast streaming / fast allocation.
        // Only an unsupported operation retries with MidOpt. Re-enter the
        // cache lookup so only the actual emitting tier can own the bytes.
        match emit_record(verified, names, tier, traps, target, scratch) {
            Ok(record) => {
                let kind = match (requested, tier) {
                    (Tier::Fast, Tier::Optimized) => LazyEmitKind::OptFallback,
                    (Tier::Optimized, Tier::Optimized) => LazyEmitKind::OptRequested,
                    (Tier::Optimized | Tier::Fast, Tier::Fast) => LazyEmitKind::FastEmit,
                };
                break (record, kind, pending);
            }
            Err(err) if lazy_fast && refused_op(&err) => tier = Tier::Optimized,
            Err(err) => return Err(BootstrapError::Emit(fmt_msg(
                format_args!("native emit failed for `{display_name}` ({tier:?}): {err}"), alloc,
            ))),
        }
    };
    let sealed = seal_record(emitted, declares, display_name, target, alloc)?;
    // Resolve positions in the sealed storage before encoding. Sealing has
    // already proved that no slot overlaps a relocation.
    let sealed = blaze_export::materialize_sealed_record(sealed, position)
        .map_err(|err| BootstrapError::Record(fmt_msg(
            format_args!("caller positions in `{display_name}`: {err:?}"), alloc,
        )))?;
    let record_bytes = encoded(&sealed, scratch);
    // Scratch resets after each function. Keep a single exact-sized allocation on the heap.
    let out = Buffer::from_slice_in(record_bytes.as_slice(), alloc);
    if let Some((cache, key)) = pending {
        cache.put(&key, out.as_slice());
    }
    Ok((out, kind, sealed.record().code.len()))
}

/// Only the current function's edges are needed. Place indices address these
/// local directories directly, even when the callee has no body yet.
struct LazyDirectory<'s, 'a> {
    body: &'s LazyBody<'a>,
    items: Map<Symbol, ItemKey, FixedState, Alloc<'s>>,
    getter: Symbol,
    descriptor: Symbol,
}

impl Names for LazyDirectory<'_, '_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        match of {
            Outside::Func(p) => self.body.functions.get(crate::index(p)).copied(),
            Outside::Static(p) => self.body.static_names.get(crate::index(p)).copied(),
            Outside::Tls(p) => self.body.tls_names.get(crate::index(p)).copied(),
            Outside::Vtable(p) => self.body.vtable_names.get(crate::index(p)).copied().map(Named::Symbol),
            Outside::TlsDesc => Some(Named::Symbol(self.descriptor)),
            Outside::TlsGetter => Some(Named::Symbol(self.getter)),
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

impl Declares for LazyDirectory<'_, '_> {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        if let Some(row) = tls_declaration(t, self.getter, self.descriptor) {
            return Some(row);
        }
        let (symbol, item) = self.items.get_key_value(&t.symbol)?;
        declaration(t.space, symbol, item.0)
    }
}

/// Emit one demanded instance without inlining, planning shapes or walking
/// callees. The returned bytes use the same sealed record and cache as AOT.
pub fn emit_one_record<'a>(
    body: &LazyBody<'_>,
    target: TargetSpec,
    cache: Option<&dyn FnCodeCache>,
    requested: Tier,
    alloc: Alloc<'a>,
) -> Result<(Buffer<'a, u8>, LazyEmitKind), BootstrapError<'a>> {
    let arena = HeapArena::new();
    let scratch = arena.alloc();
    let mut items = Map::new(MapOpts {
        hasher: FixedState, alloc: scratch, capacity: Some(body.items.len()),
    });
    for &(symbol, item) in body.items.iter() {
        if items.insert(symbol, item).map_or(false, |old| old != item) {
            return Err(BootstrapError::Emit(fmt_msg(
                format_args!("conflicting declarations for {symbol:?} in `{}`", body.function.display_name), alloc,
            )));
        }
    }
    let dir = LazyDirectory { body, items, getter: tls_getter(), descriptor: target_tls_descriptor(target) };
    let f = &body.function;
    let verified = f.func.verified();
    let tier = if verified.view().head.attrs & FnAttrs::NAKED != 0 { Tier::Fast } else { requested };
    let position = |item, site| body.source_position(item, site);
    let (bytes, kind, _) = encode_function(
        verified, &dir, &dir, tier, f.traps, f.display_name, target, cache, position, scratch, alloc,
    )?;
    Ok((bytes, kind))
}

#[cfg(test)]
mod cache_tests {
    use super::{
        Alloc, BootstrapDeclares, Buffer, CompiledFn, Definition, EmitData, EntryKind, FixedState,
        FnCodeCache, HeapArena, ItemKey, LazyBody, LazyEmitKind, Map, MapOpts, Named, Op, RefKind,
        ShapeDeduper, Symbol, TargetSpec, Tier, TlsNames, TrapSource, WorldFnId, emit_one,
        emit_one_record, encode_function, read, try_direct,
    };
    use crate::cache::{FnCacheKey, FnCacheStats, decode_cache_entry, encode_cache_entry};
    use blaze_build::compiled_world::{AirRow, CheckedBodyRow, CompiledWorldBuilder, OutlineRow};
    use blaze_lir::builder::{Param, Variadic};
    use blaze_lir::func::Conv;
    use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};
    use blaze_own::{SpinMutex, SpinMutexOpts, Yield};

    struct Spin;

    impl Yield for Spin {
        fn yield_now(&self) {
            core::hint::spin_loop();
        }
    }

    struct Entry {
        frames: [[u8; 4096]; 2],
        lengths: [usize; 2],
        stats: FnCacheStats,
        hit_address: usize,
    }

    struct MemoryCache(SpinMutex<Entry, Spin>);

    impl FnCodeCache for MemoryCache {
        fn get<'a>(&self, key: &FnCacheKey, alloc: Alloc<'a>) -> Option<(Buffer<'a, u8>, usize)> {
            let mut entry = crate::must_some(self.0.try_lock(), "lock test cache");
            let hit = (0..2).find_map(|i| {
                decode_cache_entry(key, &entry.frames[i][..entry.lengths[i]], alloc)
            });
            if let Some((bytes, _)) = &hit {
                entry.hit_address = bytes.as_ptr().addr();
                entry.stats.hits += 1;
            } else {
                entry.stats.misses += 1;
            }
            hit
        }

        fn put(&self, key: &FnCacheKey, bytes: &[u8]) {
            let arena = HeapArena::new();
            let frame = crate::must_ok(encode_cache_entry(key, bytes, arena.alloc()), "encode cache frame");
            let mut entry = crate::must_some(self.0.try_lock(), "lock test cache");
            let slot = entry.stats.stores % 2;
            entry.frames[slot][..frame.len()].copy_from_slice(frame.as_slice());
            entry.lengths[slot] = frame.len();
            entry.stats.stores += 1;
        }

        fn stats(&self) -> FnCacheStats {
            crate::must_some(self.0.try_lock(), "lock test cache").stats
        }
    }

    // Rebuild the same world on every invocation, varying only the literal or target.
    fn emit<'a>(target: TargetSpec, literal: u128, cache: Option<&dyn FnCodeCache>, out: Alloc<'a>) -> Buffer<'a, u8> {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut world = CompiledWorldBuilder::new_in(alloc);
        crate::must_ok(world.push_outline(OutlineRow {
            item_key: 1, parent_item: u32::MAX, ..OutlineRow::default()
        }), "add outline");
        crate::must_ok(
            world.push_checked_body(CheckedBodyRow::default(), &[], &[], &[], &[], &[]),
            "add checked body",
        );
        crate::must_ok(world.push_air(AirRow::default(), &[], &[]), "add AIR row");
        let view = crate::must_ok(world.view(), "view compiled world");
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let external = b.reference(RefKind::Func, 0);
        let value = b.call(Flags::NONE, external, sig, &[]);
        let offset = b.iconst(Ty::I64, literal);
        let result = b.binary(Op::Add, Flags::NONE, value, offset);
        b.ret(&[result]);
        let symbol = Symbol([1; 32]);
        let mut functions = Buffer::new_in(alloc);
        functions.push(CompiledFn {
            symbol, display_name: "caller", export_c_name: None,
            func: crate::must_ok(b.finish_verified(), "verify LIR body"),
            traps: &[], statics: &[], thread_locals: &[], vtables: &[], foreign: &[(0, "external")],
        });
        let program = EmitData {
            entry: blaze_export::Entry::CMain { main: symbol }, functions,
            statics: Buffer::new_in(alloc), files: Buffer::new_in(alloc),
            static_symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            vtable_symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        };
        let mut items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        assert!(items.insert(symbol, Definition::Function(WorldFnId(0))).is_none());
        let mut runtime = BootstrapDeclares {
            shapes: ShapeDeduper::new_in(alloc),
            view: &view, program: &program, files: Buffer::new_in(alloc), items,
            descriptor: target_tls_descriptor(target), getter: tls_getter(),
        };
        let pinned = with alloc = alloc { crate::must_some(runtime.plan_shapes(target, alloc), "plan function shapes") };
        if target == TargetSpec::WindowsArm64 {
            assert_eq!(pinned.as_slice(), &[symbol]);
        } else {
            assert!(pinned.is_empty());
        }
        let (bytes, tier, code_len) = crate::must_ok(
            emit_one(&runtime, 0, target, arena.bump(), out, cache),
            "emit caller",
        );
        assert_eq!(tier, Tier::Optimized);
        assert_eq!(code_len, crate::must_ok(read(bytes.as_slice()), "read function record").code().len());
        bytes
    }

    fn memory_cache() -> MemoryCache {
        MemoryCache(SpinMutex::new(SpinMutexOpts {
            name: "bootstrap.test.cache", yielder: Spin, rounds: 0,
            value: Entry {
                frames: [[0; 4096]; 2], lengths: [0; 2], stats: FnCacheStats::default(), hit_address: 0,
            },
        }))
    }

    fn lazy_caller<'a>(first: Symbol, alloc: Alloc<'a>) -> LazyBody<'a> {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let callee = b.reference(RefKind::Func, 0);
        let value = b.call(Flags::NONE, callee, sig, &[]);
        b.ret(&[value]);
        LazyBody {
            function: CompiledFn {
                symbol: Symbol([1; 32]), display_name: "caller", export_c_name: None,
                func: crate::must_ok(b.finish_verified(), "verify LIR body"), traps: &[], statics: &[],
                thread_locals: &[], vtables: &[], foreign: &[],
            },
            functions: Buffer::from_slice_in(&[Named::Symbol(first)], alloc),
            items: Buffer::from_slice_in(&[(first, ItemKey(7))], alloc),
            statics: Buffer::new_in(alloc),
            static_names: Buffer::new_in(alloc),
            tls_names: Buffer::new_in(alloc),
            vtable_names: Buffer::new_in(alloc),
            positions: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        }
    }

    #[test]
    fn lazy_cache_keeps_fast_and_optimized_records_independently() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let callee = Symbol([2; 32]);
        let body = lazy_caller(callee, alloc);
        for (target, expected) in [
            (TargetSpec::LinuxArm64, LazyEmitKind::FastDirect),
            (TargetSpec::LinuxX86_64, LazyEmitKind::FastEmit),
        ] {
            let cache = memory_cache();
            let emit = |tier| crate::must_ok(
                emit_one_record(&body, target, Some(&cache), tier, alloc),
                "emit lazy caller",
            );
            let (fast, fast_kind) = emit(Tier::Fast);
            let (opt, opt_kind) = emit(Tier::Optimized);
            assert_eq!(fast_kind, expected);
            assert_eq!(opt_kind, LazyEmitKind::OptRequested);
            if fast_kind == LazyEmitKind::FastDirect {
                let record = crate::must_ok(read(fast.as_slice()), "read function record");
                assert!((0..record.relocs()).any(|i| record.reloc(i).kind == blaze_tier::RelocKind::GotPage21));
            }
            for (tier, bytes) in [(Tier::Fast, fast), (Tier::Optimized, opt)] {
                let (warm, kind) = emit(tier);
                assert_eq!(kind, LazyEmitKind::CacheHit);
                assert_eq!(warm.as_slice(), bytes.as_slice());
                let record = crate::must_ok(read(warm.as_slice()), "read cached record");
                assert_eq!(crate::must_some(record.declared_of(callee), "callee declaration").item, 7);
            }
            assert_eq!(cache.stats(), FnCacheStats { hits: 2, misses: 2, stores: 2, corrupt: 0 });
        }
    }

    #[test]
    fn arm64_backedge_stays_fast_outside_direct_selection() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let count = b.param(Ty::I64);
        b.jump((header, &[count]));
        b.begin(header);
        let remaining = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        let next = b.binary(Op::Sub, Flags::NONE, remaining, one);
        let again = b.icmp(blaze_lir::IntCond::Ult, one, remaining);
        b.br(Flags::NONE, again, (header, &[next]), (exit, &[]));
        b.begin(exit);
        b.ret(&[]);
        let f = crate::must_ok(b.finish_verified(), "verify LIR body");
        let names = TlsNames(&[]);
        let (bytes, kind, code_len) = crate::must_ok(encode_function(
            f.verified(), &names, &names, Tier::Fast, &[], "loop", TargetSpec::LinuxArm64,
            None, |_, _| panic!("loop has no source positions"), alloc, alloc,
        ), "encode loop");
        assert_eq!(kind, LazyEmitKind::FastEmit);
        assert_eq!(code_len, crate::must_ok(read(bytes.as_slice()), "read function record").code().len());
        assert_ne!(code_len, 0);
    }

    #[test]
    fn direct_arm64_preserves_source_traps_and_rejects_bad_ordinals() {
        use blaze_code::record::TrapKind;

        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.unreachable();
        let f = crate::must_ok(b.finish_verified(), "verify LIR body");
        let names = TlsNames(&[]);
        let source = TrapSource { ordinal: 0, kind: TrapKind::BodyEnd, site: Some((11, 23)), subject: None };
        let emit = |trap| try_direct(
            f.verified(), &names, &[trap], "trap", TargetSpec::LinuxArm64, alloc, alloc,
        );
        let record = crate::must_some(crate::must_ok(emit(source), "emit trap"), "direct record");
        assert_eq!(record.traps.len(), 1);
        assert_eq!(record.traps[0].site, source.site);
        assert_eq!(record.traps[0].kind, source.kind);
        assert!(emit(TrapSource { ordinal: 1, ..source }).is_err());
    }

    #[test]
    fn lazy_record_needs_only_a_callee_symbol_and_invalidates_on_rebinding() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let cache = memory_cache();
        let first = Symbol([2; 32]);
        let second = Symbol([3; 32]);
        let mut body = lazy_caller(first, alloc);
        let emit = |body: &LazyBody<'_>| {
            crate::must_ok(
                emit_one_record(body, TargetSpec::host_default(), Some(&cache), Tier::Fast, alloc),
                "emit lazy caller",
            ).0
        };
        let cold = emit(&body);
        let warm = emit(&body);
        assert_eq!(cold.as_slice(), warm.as_slice());
        let record = crate::must_ok(read(warm.as_slice()), "read cached record");
        assert_eq!(crate::must_some(record.declared_of(first), "callee declaration").item, 7);
        assert_eq!(cache.stats(), FnCacheStats { hits: 1, misses: 1, stores: 1, corrupt: 0 });
        body.functions[0] = Named::Symbol(second);
        body.items[0] = (second, ItemKey(7));
        let rebound = emit(&body);
        let record = crate::must_ok(read(rebound.as_slice()), "read function record");
        assert_eq!(crate::must_some(record.declared_of(second), "rebound callee declaration").item, 7);
        assert!(record.declared_of(first).is_none());
        assert_eq!(cache.stats(), FnCacheStats { hits: 1, misses: 2, stores: 2, corrupt: 0 });
    }

    #[test]
    fn warm_emit_returns_the_cached_record_and_literal_edits_miss() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let cache = memory_cache();
        let target = TargetSpec::LinuxArm64;
        let cold = emit(target, 2, Some(&cache), alloc);
        assert_eq!(cache.stats(), FnCacheStats { hits: 0, misses: 1, stores: 1, corrupt: 0 });
        let warm = emit(target, 2, Some(&cache), alloc);
        assert_eq!(cache.stats(), FnCacheStats { hits: 1, misses: 1, stores: 1, corrupt: 0 });
        // A fresh encoding would have a different allocation in this live arena.
        assert_eq!(warm.as_ptr().addr(), crate::must_some(cache.0.try_lock(), "lock test cache").hit_address);
        assert_eq!(warm.as_slice(), cold.as_slice());
        assert_eq!(warm.as_slice(), emit(target, 2, None, alloc).as_slice());
        assert_eq!(&warm[..8], b"bzcode10");
        let a = crate::must_ok(read(cold.as_slice()), "read function record");
        let b = crate::must_ok(read(warm.as_slice()), "read function record");
        assert_eq!(a.code(), b.code());
        assert!(a.relocs() > 0);
        assert_eq!(a.relocs(), b.relocs());
        for i in 0..a.relocs() {
            assert_eq!(a.reloc(i), b.reloc(i));
        }
        assert_eq!(a.unwind_frame(), b.unwind_frame());
        assert_eq!(a.unwind_rows(), b.unwind_rows());
        for i in 0..a.unwind_rows() {
            assert_eq!(a.unwind_row(i), b.unwind_row(i));
        }
        let edited = emit(target, 3, Some(&cache), alloc);
        assert_ne!(a.code(), crate::must_ok(read(edited.as_slice()), "read function record").code());
        assert_eq!(cache.stats(), FnCacheStats { hits: 1, misses: 2, stores: 2, corrupt: 0 });

        // The same LIR for a different ARM64 ABI must miss, then replay unchanged.
        let windows = emit(TargetSpec::WindowsArm64, 3, Some(&cache), alloc);
        assert_eq!(cache.stats(), FnCacheStats { hits: 1, misses: 3, stores: 3, corrupt: 0 });
        let replay = emit(TargetSpec::WindowsArm64, 3, Some(&cache), alloc);
        assert_eq!(cache.stats(), FnCacheStats { hits: 2, misses: 3, stores: 3, corrupt: 0 });
        assert_eq!(windows.as_slice(), replay.as_slice());
    }

    #[test]
    fn rejects_torn_corrupt_and_misdirected_frames() {
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let record = emit(TargetSpec::LinuxArm64, 2, None, alloc);
        let key = FnCacheKey([7; 32]);
        let mut frame = crate::must_ok(
            encode_cache_entry(&key, record.as_slice(), alloc),
            "encode cache frame",
        );
        let (decoded, code_len) = crate::must_some(decode_cache_entry(&key, &frame, alloc), "decode cache frame");
        assert_eq!(decoded.as_slice(), record.as_slice());
        assert_eq!(code_len, crate::must_ok(read(record.as_slice()), "read function record").code().len());
        let other = FnCacheKey([8; 32]);
        assert!(decode_cache_entry(&other, &frame, alloc).is_none());
        frame[8..40].copy_from_slice(&other.0);
        assert!(decode_cache_entry(&other, &frame, alloc).is_none());
        frame[8..40].copy_from_slice(&key.0);
        for end in 0..frame.len() {
            assert!(decode_cache_entry(&key, &frame[..end], alloc).is_none());
        }
        for i in [0, 8, 40, 44, 75, frame.len() - record.len(), frame.len() - 1] {
            frame[i] ^= 1;
            assert!(decode_cache_entry(&key, &frame, alloc).is_none());
            frame[i] ^= 1;
        }
        let invalid = crate::must_ok(
            encode_cache_entry(&key, b"invalid record", alloc),
            "encode cache frame",
        );
        assert!(decode_cache_entry(&key, &invalid, alloc).is_none());
    }
}

/// Emits every compiled LIR function to a sealed `bzcode10` record, links a standalone native
/// Mach-O/ELF/PE32+ executable via `blaze-export`, and structurally verifies the resulting image.
pub fn emit_and_link<'a, R: ExportRunner>(
    compiled: CompiledProgram<'a>,
    bin_name: &str,
    target: TargetSpec,
    trace: bool,
    progress: &mut dyn FnMut(&str) -> Result<(), BootstrapError<'a>>,
    heap: &'a Heap,
    jobs: usize,
    run: fn(&mut [EmitWorker<'_, 'a>]),
    runner: &R,
    cache: Option<&dyn FnCodeCache>,
) -> Result<LinkedBinary<'a>, BootstrapError<'a>> {
    let alloc = heap.alloc();
    let CompiledProgram { mut world, emit: program } = compiled;
    let view = world.view().map_err(BootstrapError::World)?;
    // PE supplies the per-thread template through the loader, without a getter or ender.
    let indexed_runtime = target != TargetSpec::WindowsArm64
        && program.statics.iter().any(|st| st.space == Space::Tls);
    let fn_count = program.functions.len() + if indexed_runtime { 2 } else { 0 };
    let mut encoded_records: Buffer<'a, (Symbol, Buffer<'a, u8>, Tier)> = Buffer::with_capacity_in(fn_count, alloc);
    // Only Mach-O consumes the function name table. Names are interned in the build arena.
    let named = target == TargetSpec::MacosArm64;
    let mut symbol_names: Buffer<'a, (Symbol, &str)> = Buffer::with_capacity_in(if named { fn_count } else { 0 }, alloc);
    let mut exports: Buffer<'a, CExport<'_>> = Buffer::new_in(alloc);

    if crate::index(view.air_bodies().len()) != program.functions.len() {
        return Err(BootstrapError::Emit(fmt_msg(format_args!(
            "AIR row count {} differs from LIR body count {}", view.air_bodies().len(), program.functions.len(),
        ), alloc)));
    }
    let declarations = HeapArena::new();
    let mut files = Buffer::with_capacity_in(program.files.len(), declarations.alloc());
    for &source in program.files.iter() {
        files.push(source.map(|text| IndexedSource::new(text, declarations.alloc())));
    }
    let mut runtime = BootstrapDeclares {
        shapes: ShapeDeduper::new_in(declarations.alloc()),
        view: &view,
        program: &program,
        files,
        descriptor: target_tls_descriptor(target),
        getter: tls_getter(),
        items: Map::new(MapOpts {
            hasher: FixedState,
            alloc: declarations.alloc(),
            capacity: Some(fn_count + program.statics.len()),
        }),
    };
    // Inlining can read a later callee before its own emission turn. Check the
    // split AIR/LIR trap facts and symbol directory before exposing any body.
    for (i, f) in program.functions.iter().enumerate() {
        let id = WorldFnId(u32::try_from(i).map_err(|_| BootstrapError::Emit(fmt_msg(
            format_args!("function index {i} exceeds u32"), alloc,
        )))?);
        let air = view.air_body(id).ok_or_else(|| BootstrapError::Emit(fmt_msg(
            format_args!("missing AIR row for `{}`", f.display_name), alloc,
        )))?;
        let has_traps = !f.traps.is_empty();
        if (air.stage_flags & HAS_TRAPS != 0) != has_traps {
            return Err(BootstrapError::Emit(fmt_msg(
                format_args!("AIR trap flag disagrees with LIR for `{}`", f.display_name), alloc,
            )));
        }
        if runtime.items.insert(f.symbol, Definition::Function(id)).is_some() {
            return Err(BootstrapError::Emit(fmt_msg(
                format_args!("duplicate function symbol for `{}`", f.display_name), alloc,
            )));
        }
    }
    for data in program.statics.iter() {
        let definition = Definition::Data(data.space, data.item.0);
        if runtime.items.insert(data.symbol, definition).is_some() {
            return Err(BootstrapError::Emit(fmt_msg(
                format_args!("duplicate data symbol for {:?}", data.item), alloc,
            )));
        }
    }

    let planned = with alloc = declarations.alloc() { runtime.plan_shapes(target, heap.alloc()) };
    let pinned = planned.ok_or_else(|| BootstrapError::Emit(
        fmt_msg(format_args!("invalid function reference during address escape analysis"), alloc),
    ))?;
    let stats = runtime.shapes.stats();
    if trace {
        progress(fmt_msg(format_args!(
            "blaze-bootstrap: nominal_instances={} canonical_shapes={} dedup_ratio={:.6} \
             address_taken={} externally_visible={} ineligible={} skipped_for_trait_or_typeid={}\n",
            stats.nominal_instances, stats.canonical_shapes, stats.dedup_ratio(),
            stats.address_taken, stats.externally_visible, stats.ineligible, stats.skipped_for_trait_or_typeid,
        ), alloc).as_str())?;
    }

    // Bound temporary results by the progress interval. Striping distributes
    // adjacent bodies across lanes without a shared queue or atomic cursor.
    let mut base = 0usize;
    let mut code_bytes = 0usize;
    let mut encoded_bytes = 0usize;
    while base < program.functions.len() {
        let end = (base + EMIT_PROGRESS_INTERVAL).min(program.functions.len());
        let stride = jobs.max(1).min(end - base);
        let mut workers: Buffer<'_, EmitWorker<'_, 'a>> = Buffer::with_capacity_in(stride, heap.alloc());
        for lane in 0..stride {
            let start = base + lane;
            let count = 1 + (end - 1 - start) / stride;
            workers.push(EmitWorker {
                runtime: &runtime,
                cache,
                target,
                heap,
                start,
                end,
                stride,
                records: Buffer::with_capacity_in(count, heap.alloc()),
            });
        }
        run(workers.as_mut_slice());

        // Invert the stripe in original WorldFnId order. This also selects
        // exactly the first serial diagnostic when several bodies fail.
        for i in base..end {
            let canonical = runtime.canonical(i).ok_or_else(|| BootstrapError::Emit(fmt_msg(
                format_args!("missing shape for function {i}"), alloc,
            )))?;
            if canonical != i {
                continue;
            }
            let offset = i - base;
            let result = workers.get_mut(offset % stride)
                .and_then(|lane| lane.records.get_mut(offset / stride))
                .and_then(|slot| slot.take())
                .ok_or_else(|| BootstrapError::Emit(fmt_msg(format_args!("missing emitted record {i}"), alloc)))?;
            let (bytes, tier, code_len) = result?;
            code_bytes += code_len;
            encoded_bytes += bytes.len();
            let compiled = program.functions.get(i).ok_or_else(|| BootstrapError::Emit(fmt_msg(
                format_args!("missing LIR function {i}"), alloc,
            )))?;
            encoded_records.push((compiled.symbol, bytes, tier));
            if named {
                symbol_names.push((compiled.symbol, compiled.display_name));
            }
            if let Some(cname) = compiled.export_c_name {
                exports.push(CExport { name: cname.as_bytes(), symbol: compiled.symbol });
            }
        }
        base = end;
        if trace {
            let line = fmt_msg(format_args!(
                "blaze-bootstrap: {end}/{} functions processed, {} records encoded, code_bytes={code_bytes} encoded_bytes={encoded_bytes}\n",
                program.functions.len(), encoded_records.len(),
            ), alloc);
            progress(line.as_str())?;
        }
    }

    if trace {
        if let Some(cache) = cache {
            let counts = cache.stats();
            progress(fmt_msg(format_args!(
                "blaze-bootstrap: fn_cache hits={} misses={} stores={} corrupt={}\n",
                counts.hits, counts.misses, counts.stores, counts.corrupt,
            ), alloc).as_str())?;
        }
    }

    let tls = if indexed_runtime {
        let ender_symbol = tls_ender();
        let (getter, ender) = tls_records(target, alloc)?;
        encoded_records.push((runtime.getter, getter, Tier::Optimized));
        encoded_records.push((ender_symbol, ender, Tier::Optimized));
        if named {
            symbol_names.push((runtime.getter, "tls_getter"));
            symbol_names.push((ender_symbol, "tls_ender"));
        }
        Some(TlsRuntime { descriptor: runtime.descriptor, ender: ender_symbol })
    } else {
        None
    };
    drop(runtime);
    drop(declarations);
    let fn_count = encoded_records.len();
    // The workers are joined and encoded records own their symbols. Let the process heap
    // reclaim LIR and world storage before allocating the final image.
    drop(world);
    drop(program.functions);
    drop(program.static_symbols);
    drop(program.vtable_symbols);
    drop(program.files);
    if trace {
        progress("blaze-bootstrap: phase=validate-records\n")?;
    }
    let mut record_fns: Buffer<'_, RecordFunction<'_>> = Buffer::with_capacity_in(fn_count, alloc);
    // Bound scratch space for decoded views. Workers borrow only the encoded
    // bytes and return errors unformatted so the first record wins in order.
    let mut first = 0;
    while first < fn_count {
        let end = (first + EMIT_PROGRESS_INTERVAL).min(fn_count);
        let mut checks: Buffer<'_, (&[u8], Option<Result<RecordView<'_>, FormError>>)> =
            Buffer::with_capacity_in(end - first, heap.alloc());
        let batch = encoded_records.get(first..end).ok_or_else(|| BootstrapError::Record(fmt_msg(
            format_args!("missing encoded records {first}..{end}"), alloc,
        )))?;
        for (_, bytes, _) in batch {
            checks.push((bytes.as_slice(), None));
        }
        runner.try_for_each_chunk_mut(checks.as_mut_slice(), 1, |_, chunk| {
            for slot in chunk.iter_mut() {
                slot.1 = Some(read(slot.0));
            }
        }).map_err(|err| BootstrapError::Record(fmt_msg(
            format_args!("validating records {first}..{end}: {err}"), alloc,
        )))?;
        for (offset, (slot, (symbol, _, tier))) in checks.iter_mut().zip(batch.iter()).enumerate() {
            let idx = first + offset;
            let record = slot.1.take().ok_or_else(|| BootstrapError::Record(fmt_msg(
                format_args!("missing validation for record {idx}"), alloc,
            )))?.map_err(|err| {
                BootstrapError::Record(fmt_msg(
                    format_args!("read-back verification failed for record {idx}: {err}"),
                    alloc,
                ))
            })?;
            record_fns.push(RecordFunction { symbol: *symbol, record, tier: *tier });
        }
        first = end;
    }

    let mut data_entries: Buffer<'_, Data<'_>> = Buffer::with_capacity_in(program.statics.len(), alloc);
    let mut data_exports = 0usize;
    for st in program.statics.iter() {
        let mut bytes = st.bytes.as_slice();
        if let Some(name) = st.export_c_name {
            // Blaze's TLS rows describe a runtime index and initialization
            // template. Neither is an addressable native TLS definition.
            if st.space == Space::Tls {
                return Err(BootstrapError::Export(fmt_msg(
                    format_args!("cannot export runtime-managed TLS static `{name}` as native data"), alloc,
                )));
            }
            // Ensure even an isolated ZST has an address inside a section.
            // Its symbol size is still the original Rust size.
            if bytes.is_empty() {
                bytes = &[0];
            }
            data_exports += 1;
        }
        let place = if st.mutable { DataPlace::Writable } else { DataPlace::ReadOnly };
        data_entries.push(Data {
            target: Target { space: st.space, symbol: st.symbol },
            bytes,
            align: st.align,
            words: st.words.as_slice(),
            outside: st.outside.as_slice(),
            place,
        });
    }

    let program_in = RecordsProgramIn {
        name: bin_name,
        functions: &record_fns,
        data: &data_entries,
        entry: program.entry,
        panic: Panic::Abort,
        personality: None,
        tls,
        profile: None,
        natives: None,
        exports: &exports,
        inits: &[],
        bootstrap_init: None,
        symbol_names: &symbol_names,
        producer: Some("blaze-bootstrap 0.0.0"),
    };

    let mut out_bytes = LinearGuard::new(cap::Vec::<u8>::new(), move |v| v.drop_with(alloc));
    if trace {
        progress("blaze-bootstrap: phase=link\n")?;
    }
    // PE keeps escaped and entry symbols distinct during compact folding.
    // Independent slots preserve escaped functions and prevent read-only
    // payload deduplication from aliasing distinct exported static objects.
    let need_placements = target != TargetSpec::WindowsArm64 && (stats.address_taken != 0 || data_exports != 0);
    let slots = need_placements
        .then_some(IncrementalLayoutConfig::padded_fixed(SlotPadding::None));
    let (mut exported, _, captured) = with alloc = alloc {
        export_records_par_vec(
            &program_in, &[], None, target.platform(), ElfLinkMode::DynamicGlibc,
            &mut out_bytes, slots, pinned.as_slice(), runner,
        )
    }.map_err(|err| BootstrapError::Export(fmt_msg(format_args!("{err}"), alloc)))?;
    if need_placements {
        let table = captured.as_ref().ok_or_else(|| BootstrapError::Export(fmt_msg(
            format_args!("missing link slot table"), alloc,
        )))?;
        if data_exports != 0 {
            let scratch = HeapArena::new();
            let mut rows: Buffer<'_, DataSymbol<'_>> = Buffer::with_capacity_in(data_exports, alloc);
            let mut identity = Hasher::new("blaze-bootstrap native data symbols 1");
            identity.part(&exported.identity);
            for st in program.statics.iter() {
                if let Some(raw) = st.export_c_name {
                    let name = crate::front::native_name(target == TargetSpec::MacosArm64, raw, scratch.bump());
                    let home = table.data_home(Target { space: st.space, symbol: st.symbol })
                        .ok_or_else(|| BootstrapError::Export(fmt_msg(
                            format_args!("no placement for exported static `{name}`"), alloc,
                        )))?;
                    let size = crate::len64(st.bytes.len());
                    identity.part(name.as_bytes()).part(&home.to_le_bytes()).part(&size.to_le_bytes());
                    rows.push(DataSymbol { name, home, size, writable: st.mutable });
                }
            }
            exported.identity = identity.finish().fingerprint().0.to_le_bytes();
            // Mach-O's external definitions are ordered by symbol name.
            rows.sort_unstable_by(|a, b| a.name.cmp(b.name));
            let layout_error = |why: &'static str| BootstrapError::Export(fmt_msg(format_args!("{why}"), alloc));
            with alloc = alloc {
                match target {
                    TargetSpec::WindowsArm64 => return Err(layout_error("PE does not use native link slots")),
                    TargetSpec::MacosArm64 => {
                        let text = macho_data_symbols(&mut out_bytes, &rows, &exported.identity, bin_name)
                            .map_err(layout_error)?;
                        match blaze_export::sign::sign_par(&mut out_bytes, bin_name, text, true, runner) {
                            Ok(true) => {}
                            Ok(false) => return Err(layout_error("Mach-O signing identifier or image size is unrepresentable")),
                            Err(err) => return Err(BootstrapError::Export(fmt_msg(
                                format_args!("signing Mach-O after adding data symbols: {err}"), alloc,
                            ))),
                        }
                    }
                    TargetSpec::LinuxArm64 | TargetSpec::LinuxX86_64 => {
                        elf_data_symbols(&mut out_bytes, &rows, &exported.identity).map_err(layout_error)?;
                    }
                }
            }
            exported.len = crate::len64(out_bytes.len());
        }
    }
    drop(captured);

    target.verify_image(out_bytes.as_slice(), alloc)?;

    Ok(LinkedBinary {
        bytes: Buffer::from_cap(LinearGuard::dismiss(out_bytes), alloc),
        exported,
        function_count: fn_count,
    })
}

// The executable writer exposes symbol names for functions only. Finish the
// ordinary native symbol tables from its exact placement directory. These
// readers operate exclusively on the just-linked, little-endian 64-bit image.
struct DataSymbol<'a> {
    name: &'a str,
    home: u64,
    size: u64,
    writable: bool,
}

// Slice lengths must fit in a signed pointer offset.
const MAX_IMAGE_LEN: usize = usize::MAX >> 1;

fn aligned_offset(offset: usize, alignment: usize) -> Option<usize> {
    if !alignment.is_power_of_two() {
        return None;
    }
    let mask = alignment - 1;
    offset.checked_add(mask).map(|value| value & !mask)
}

fn image_u16(bytes: &[u8], at: usize) -> Result<u16, &'static str> {
    let field = bytes.get(at..).and_then(|tail| tail.get(..2)).ok_or("missing 16-bit image field")?;
    Ok(u16::from_le_bytes(field.try_into().map_err(|_| "invalid 16-bit image field")?))
}

fn image_u32(bytes: &[u8], at: usize) -> Result<u32, &'static str> {
    let field = bytes.get(at..).and_then(|tail| tail.get(..4)).ok_or("missing 32-bit image field")?;
    Ok(u32::from_le_bytes(field.try_into().map_err(|_| "invalid 32-bit image field")?))
}

fn image_u64(bytes: &[u8], at: usize) -> Result<u64, &'static str> {
    let field = bytes.get(at..).and_then(|tail| tail.get(..8)).ok_or("missing 64-bit image field")?;
    Ok(u64::from_le_bytes(field.try_into().map_err(|_| "invalid 64-bit image field")?))
}

fn write_field(bytes: &mut [u8], at: usize, value: &[u8]) -> Result<(), &'static str> {
    let field = bytes.get_mut(at..).and_then(|tail| tail.get_mut(..value.len()))
        .ok_or("truncated native symbol table field")?;
    field.copy_from_slice(value);
    Ok(())
}

fn image_offset(bytes: &mut [u8], at: usize, value: usize) -> Result<(), &'static str> {
    let value = u32::try_from(value).map_err(|_| "native symbol table exceeds 32-bit offset range")?;
    write_field(bytes, at, &value.to_le_bytes())
}

/// Append a zeroed Elf64_Shdr and point sh_name into the growing .shstrtab.
fn elf_section(
    headers: &mut Buffer<'_, u8>,
    image: &mut cap::Vec<u8>,
    names_at: usize,
    name: &[u8],
    kind: u32,
) -> Result<u16, &'static str> using alloc: Alloc<'_> {
    let at = headers.len();
    if image.len() < names_at || name.len() >= MAX_IMAGE_LEN - image.len() {
        return Err("invalid ELF section name range");
    }
    headers.resize_with(at + 64, || 0);
    image_offset(headers, at, image.len() - names_at)?;
    write_field(headers, at + 4, &kind.to_le_bytes())?;
    image.extend_from_slice(name);
    image.push(0);
    u16::try_from(at / 64).map_err(|_| "ELF section index overflow")
}

/// Preserve the linker's non-allocated sections. Extend .shstrtab in place
/// and move the section headers to the end, outside all PT_LOAD ranges.
/// The ELF PIE's static data file offsets equal its unslid virtual addresses.
fn elf_data_symbols(
    image: &mut cap::Vec<u8>,
    rows: &[DataSymbol<'_>],
    identity: &[u8; 16],
) -> Result<(), &'static str> using alloc: Alloc<'_> {
    if image.len() < 64 {
        return Err("truncated ELF header");
    }
    let phoff = usize::try_from(image_u64(image, 32)?).map_err(|_| "ELF program offset overflow")?;
    let phnum = usize::from(image_u16(image, 56)?);
    let programs = image.get(phoff..).and_then(|tail| tail.get(..phnum * 56))
        .ok_or("truncated ELF program directory")?;
    let note = programs.chunks_exact(56).find(|entry| entry.starts_with(&4u32.to_le_bytes()))
        .ok_or("missing ELF build-id PT_NOTE")?;
    let note_at = usize::try_from(image_u64(note, 8)?).map_err(|_| "ELF note offset overflow")?;
    if note_at < phoff + programs.len() || image_u64(note, 32)? != 32 {
        return Err("invalid ELF build-id note range");
    }
    let header = image.get(note_at..).ok_or("missing ELF build-id note")?;
    if image_u32(header, 0)? != 4 || image_u32(header, 4)? != 16 || image_u32(header, 8)? != 3
        || header.get(12..16) != Some(b"GNU\0".as_slice())
    {
        return Err("invalid ELF GNU build-id note");
    }
    image.get_mut(note_at..).and_then(|tail| tail.get_mut(16..32))
        .ok_or("truncated ELF build-id")?.copy_from_slice(identity);

    let shoff = usize::try_from(image_u64(image, 40)?).map_err(|_| "ELF section offset overflow")?;
    let count = image_u16(image, 60)?;
    let names_index = image_u16(image, 62)?;
    let names = usize::from(names_index) * 64;
    if names_index >= count || count >= 0xff00 - 4 || shoff.checked_add(usize::from(count) * 64) != Some(image.len()) {
        return Err("unexpected ELF section directory");
    }
    let mut headers: Buffer<'_, u8> = Buffer::from_slice_in(image.get(shoff..).ok_or("truncated ELF sections")?, alloc);
    let names_at = usize::try_from(image_u64(&headers, names + 24)?).map_err(|_| "ELF name offset overflow")?;
    let size = usize::try_from(image_u64(&headers, names + 32)?).map_err(|_| "ELF name size overflow")?;
    let names_end = names_at.checked_add(size).ok_or("ELF name range overflow")?;
    if names_at < 64 || aligned_offset(names_end, 8) != Some(shoff) {
        return Err("expected ELF .shstrtab immediately before section headers");
    }
    image.truncate(names_end);
    let mut sections = [0u16; 2];
    for (index, slot) in sections.iter_mut().enumerate() {
        let writable = index != 0;
        if rows.iter().any(|row| row.writable == writable) {
            let name: &[u8] = if writable { b".data" } else { b".rodata" };
            *slot = elf_section(&mut headers, image, names_at, name, 1)?;
        }
    }
    let strings = elf_section(&mut headers, image, names_at, b".strtab", 3)?;
    let symbols = elf_section(&mut headers, image, names_at, b".symtab", 2)?;
    let names_len = crate::len64(image.len() - names_at);
    write_field(&mut headers, names + 32, &names_len.to_le_bytes())?;

    for (index, &section) in sections.iter().enumerate() {
        if section != 0 {
            let mut start = u64::MAX;
            let mut end = 0u64;
            for row in rows.iter().filter(|row| usize::from(row.writable) == index) {
                start = start.min(row.home);
                end = end.max(row.home.checked_add(row.size.max(1)).ok_or("ELF static end overflow")?);
            }
            if end > crate::len64(names_at) {
                return Err("exported static outside ELF file-backed data");
            }
            let at = usize::from(section) * 64;
            write_field(&mut headers, at + 8, &[if index == 0 { 2 } else { 3 }])?; // SHF_ALLOC, optional SHF_WRITE
            write_field(&mut headers, at + 16, &start.to_le_bytes())?;
            write_field(&mut headers, at + 24, &start.to_le_bytes())?;
            write_field(&mut headers, at + 32, &(end - start).to_le_bytes())?;
            write_field(&mut headers, at + 48, &[1])?;
        }
    }

    // Elf64_Sym[0] is the local, undefined symbol. All subsequent
    // STB_GLOBAL | STT_OBJECT entries refer to the physical data sections.
    let sym_at = aligned_offset(image.len(), 8).ok_or("ELF symbol alignment overflow")?;
    let sym_size = (rows.len() + 1).checked_mul(24).ok_or("ELF symbol table size overflow")?;
    let str_at = sym_at.checked_add(sym_size).ok_or("ELF string offset overflow")?;
    if str_at >= MAX_IMAGE_LEN { return Err("ELF symbol table too large"); }
    image.resize(str_at + 1, 0);
    for (i, row) in rows.iter().enumerate() {
        let at = sym_at + (i + 1) * 24;
        let name_offset = image.len() - str_at;
        image_offset(image, at, name_offset)?;
        write_field(image, at + 4, &[0x11])?;
        let section = sections.get(usize::from(row.writable)).ok_or("missing ELF data section")?;
        write_field(image, at + 6, &section.to_le_bytes())?;
        write_field(image, at + 8, &row.home.to_le_bytes())?;
        write_field(image, at + 16, &row.size.to_le_bytes())?;
        if row.name.len() >= MAX_IMAGE_LEN - image.len() {
            return Err("native symbol name exceeds image capacity");
        }
        image.extend_from_slice(row.name.as_bytes());
        image.push(0);
    }
    let sym = usize::from(symbols) * 64;
    write_field(&mut headers, sym + 40, &u32::from(strings).to_le_bytes())?;
    write_field(&mut headers, sym + 44, &[1])?; // sh_info: first non-local symbol
    write_field(&mut headers, sym + 56, &[24])?;
    for (section, offset, size, align) in [
        (strings, str_at, image.len() - str_at, 1u8),
        (symbols, sym_at, sym_size, 8u8),
    ] {
        let at = usize::from(section) * 64;
        write_field(&mut headers, at + 24, &crate::len64(offset).to_le_bytes())?;
        write_field(&mut headers, at + 32, &crate::len64(size).to_le_bytes())?;
        write_field(&mut headers, at + 48, &[align])?;
    }
    let new_shoff = aligned_offset(image.len(), 8).ok_or("ELF section alignment overflow")?;
    if new_shoff > MAX_IMAGE_LEN - headers.len() { return Err("ELF section directory too large"); }
    image.resize(new_shoff, 0);
    write_field(image, 40, &crate::len64(new_shoff).to_le_bytes())?;
    write_field(image, 60, &(symbols + 1).to_le_bytes())?;
    image.extend_from_slice(&headers);
    Ok(())
}

/// Insert external definitions between the local and undefined nlist rows.
/// Only __LINKEDIT grows. Move its indirect symbol and string tables together
/// with the undefined rows, then return the __TEXT file size for signing.
fn macho_data_symbols(
    image: &mut cap::Vec<u8>,
    rows: &[DataSymbol<'_>],
    identity: &[u8; 16],
    identifier: &str,
) -> Result<u64, &'static str> using alloc: Alloc<'_> {
    use blaze_export::{macho, sign};

    let mut symtab = None;
    let mut dysymtab = None;
    let mut signature = None;
    let mut linkedit = None;
    let mut text_len = None;
    let mut uuid = None;
    let mut read_only = None;
    let mut writable = None;
    let mut ordinal = 0u8;
    let mut cmd = 32usize;
    let commands_end = cmd.checked_add(crate::index(image_u32(image, 20)?))
        .ok_or("Mach-O load command directory overflow")?;
    if commands_end > image.len() {
        return Err("truncated Mach-O load command directory");
    }
    for _ in 0..image_u32(image, 16)? {
        if commands_end - cmd < 8 {
            return Err("truncated Mach-O load command");
        }
        let kind = image_u32(image, cmd)?;
        let size = crate::index(image_u32(image, cmd + 4)?);
        let minimum = match kind {
            0x19 => 72,
            0x02 | 0x1b => 24,
            0x0b => 80,
            0x1d => 16,
            _ => 8,
        };
        if size < minimum || size % 8 != 0 || size > commands_end - cmd {
            return Err("invalid Mach-O load command length");
        }
        if kind == 0x19 { // LC_SEGMENT_64
            let segment = image.get(cmd + 8..cmd + 24).ok_or("truncated Mach-O segment name")?;
            if segment.starts_with(b"__LINKEDIT\0") {
                linkedit = Some(cmd);
            } else if segment.starts_with(b"__TEXT\0") {
                text_len = Some(image_u64(image, cmd + 48)?);
            }
            let count = crate::index(image_u32(image, cmd + 64)?);
            if (size - 72) % 80 != 0 || count != (size - 72) / 80 {
                return Err("truncated Mach-O section directory");
            }
            for i in 0..count {
                ordinal = ordinal.checked_add(1).ok_or("too many Mach-O sections")?;
                let at = cmd + 72 + i * 80;
                let name = image.get(at..at + 16).ok_or("truncated Mach-O section name")?;
                let start = image_u64(image, at + 32)?;
                let end = start.checked_add(image_u64(image, at + 40)?).ok_or("Mach-O section overflow")?;
                let section = Some((ordinal, start, end));
                if segment.starts_with(b"__DATA_CONST\0") && name.starts_with(b"__const\0") {
                    read_only = section;
                } else if segment.starts_with(b"__DATA\0") && name.starts_with(b"__data\0") {
                    writable = section;
                }
            }
        } else if kind == 0x02 {
            symtab = Some(cmd);
        } else if kind == 0x0b {
            dysymtab = Some(cmd);
        } else if kind == 0x1b {
            uuid = Some(cmd + 8);
        } else if kind == 0x1d {
            signature = Some(cmd);
        }
        cmd += size;
    }
    if cmd != commands_end {
        return Err("inconsistent Mach-O load command count");
    }
    let sym = symtab.ok_or("missing Mach-O LC_SYMTAB")?;
    let dysym = dysymtab.ok_or("missing Mach-O LC_DYSYMTAB")?;
    let sig = signature.ok_or("missing Mach-O LC_CODE_SIGNATURE")?;
    let link = linkedit.ok_or("missing Mach-O __LINKEDIT")?;
    let text = text_len.ok_or("missing Mach-O __TEXT")?;
    let id = uuid.ok_or("missing Mach-O LC_UUID")?;
    let start = crate::index(image_u32(image, sym + 8)?);
    let count = crate::index(image_u32(image, sym + 12)?);
    let strings = crate::index(image_u32(image, sym + 16)?);
    let strings_end = strings.checked_add(crate::index(image_u32(image, sym + 20)?))
        .ok_or("Mach-O string table overflow")?;
    let undef = crate::index(image_u32(image, dysym + 24)?);
    let indirect = crate::index(image_u32(image, dysym + 56)?);
    let indirect_count = crate::index(image_u32(image, dysym + 60)?);
    if image_u32(image, dysym + 20)? != 0 || undef > count
        || start < cmd || strings_end > image.len()
        || count.checked_mul(16).and_then(|n| start.checked_add(n)) != Some(indirect)
        || indirect_count.checked_mul(4).and_then(|n| indirect.checked_add(n)) != Some(strings)
        || aligned_offset(strings_end, 16) != Some(crate::index(image_u32(image, sig + 8)?))
    {
        return Err("unexpected Mach-O executable symbol table layout");
    }

    let insert = start + undef * 16;
    let shift = rows.len().checked_mul(16).ok_or("Mach-O symbol table overflow")?;
    if shift > MAX_IMAGE_LEN - strings_end {
        return Err("Mach-O symbol table too large");
    }
    let new_strings = strings + shift;
    image_offset(image, sym + 12, count + rows.len())?;
    image_offset(image, sym + 16, new_strings)?;
    image_offset(image, dysym + 20, rows.len())?;
    image_offset(image, dysym + 24, undef + rows.len())?;
    image_offset(image, dysym + 56, indirect + shift)?;
    image.resize(strings_end + shift, 0);
    image.as_mut_slice().copy_within(insert..strings_end, insert + shift);
    for i in 0..indirect_count {
        let at = indirect + shift + i * 4;
        let old = crate::index(image_u32(image, at)?);
        // INDIRECT_SYMBOL_LOCAL and INDIRECT_SYMBOL_ABS are flags, not rows.
        if old & 0xc000_0000 == 0 && old >= undef {
            if old >= count || old + rows.len() >= 0x4000_0000 {
                return Err("invalid Mach-O indirect symbol index");
            }
            image_offset(image, at, old + rows.len())?;
        }
    }
    for (i, row) in rows.iter().enumerate() {
        let section = if row.writable { writable } else { read_only };
        let (section, lo, hi) = section.ok_or("missing Mach-O static data section")?;
        let value = macho::BASE.checked_add(row.home).ok_or("Mach-O static address overflow")?;
        let end = value.checked_add(row.size.max(1)).ok_or("Mach-O static end overflow")?;
        if value < lo || end > hi {
            return Err("exported static outside its Mach-O section");
        }
        let at = insert + i * 16;
        let name_offset = image.len() - new_strings;
        image_offset(image, at, name_offset)?;
        write_field(image, at + 4, &[0x0f, section, 0, 0])?; // N_SECT | N_EXT
        write_field(image, at + 8, &value.to_le_bytes())?;
        if row.name.len() >= MAX_IMAGE_LEN - image.len() {
            return Err("native symbol name exceeds image capacity");
        }
        image.extend_from_slice(row.name.as_bytes());
        image.push(0);
    }
    let end = aligned_offset(image.len(), 8).ok_or("Mach-O string alignment overflow")?;
    let limit = aligned_offset(end, 16).ok_or("Mach-O signature alignment overflow")?;
    image_offset(image, sym + 20, end - new_strings)?;
    image_offset(image, sig + 8, limit)?;
    if limit > MAX_IMAGE_LEN { return Err("Mach-O image too large"); }
    image.resize(limit, 0);
    let limit = crate::len64(limit);
    let signature_len = sign::len(identifier, limit);
    let size = usize::try_from(signature_len).map_err(|_| "Mach-O signature too large")?;
    image_offset(image, sig + 12, size)?;
    let signed = limit.checked_add(signature_len).ok_or("Mach-O signed size overflow")?;
    let link_size = signed.checked_sub(image_u64(image, link + 40)?).ok_or("invalid __LINKEDIT offset")?;
    let mapped = link_size.checked_add(macho::PAGE - 1).map(|n| n & !(macho::PAGE - 1)).ok_or("Mach-O segment alignment overflow")?;
    write_field(image, link + 32, &mapped.to_le_bytes())?;
    write_field(image, link + 48, &link_size.to_le_bytes())?;
    write_field(image, id, identity)?;
    Ok(text)
}

#[cfg(test)]
#[test]
fn windows_arm64_links_verified_lir_and_rejects_a_truncated_image_or_dll() {
    use blaze_build::compiled_world::{AirRow, CheckedBodyRow, CompiledWorldBuilder, OutlineRow};
    use blaze_export::{export_records, export_records_dylib};
    use blaze_lir::builder::{Param, Variadic};
    use blaze_lir::func::{BlockKind, Conv};
    use blaze_lir::{Builder, Full, Ty};

    let arena = HeapArena::new();
    let alloc = arena.alloc();
    let target = TargetSpec::parse("aarch64-pc-windows-msvc", alloc).unwrap();
    let mut builder = Builder::<Alloc<'_>, Full>::new_in(64, alloc);
    let params = [Param::of(Ty::I32), Param::of(Ty::PTR)];
    let sig = builder.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I32)]);
    builder.set_signature(sig);
    let entry = builder.create_block(BlockKind::Normal);
    builder.begin(entry);
    let _argc = builder.param(Ty::I32);
    let _argv = builder.param(Ty::PTR);
    let answer = builder.iconst(Ty::I32, 42);
    builder.ret(&[answer]);
    let func = builder.finish_verified().expect("verified C main");
    let main = Symbol::of_name("main");
    let mut world = CompiledWorldBuilder::new_in(alloc);
    world.push_outline(OutlineRow { item_key: 1, parent_item: u32::MAX, ..OutlineRow::default() }).unwrap();
    world.push_checked_body(CheckedBodyRow::default(), &[], &[], &[], &[], &[]).unwrap();
    world.push_air(AirRow::default(), &[], &[]).unwrap();
    let view = world.view().unwrap();
    let mut functions = Buffer::new_in(alloc);
    functions.push(CompiledFn {
        symbol: main, display_name: "main",
        export_c_name: None, func, traps: &[], statics: &[], thread_locals: &[], vtables: &[], foreign: &[],
    });
    let emit = EmitData {
        entry: Entry::CMain { main }, functions, statics: Buffer::new_in(alloc),
        static_symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        vtable_symbols: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
        files: Buffer::new_in(alloc),
    };
    let runtime = BootstrapDeclares {
        shapes: ShapeDeduper::new_in(alloc),
        view: &view, program: &emit, files: Buffer::new_in(alloc),
        descriptor: target_tls_descriptor(target),
        getter: tls_getter(),
        items: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(0) }),
    };
    let row = view.fn_emit_view(WorldFnId(0)).unwrap();
    let body = &emit.functions[0];
    let names = BootstrapNames { refs: (body, row.air_deps), imports: &[], runtime: &runtime };
    assert_eq!(names.name(Outside::TlsDesc), Some(Named::Symbol(blaze_code::tls::windows_descriptor())));
    let tier = emission_tier(body.func.view().head.attrs);
    let emitted = emit_record(body.func.verified(), &names, tier, &[], target, alloc).unwrap();
    let sealed = seal_record(emitted, &runtime, "main", target, alloc).unwrap();
    let record = encoded(&sealed, alloc);
    let functions = [RecordFunction { symbol: main, record: read(record.as_slice()).unwrap(), tier }];
    let program = RecordsProgramIn {
        name: "win_arm64",
        functions: &functions,
        data: &[],
        entry: emit.entry,
        panic: Panic::Abort,
        personality: None,
        tls: None,
        profile: None,
        natives: None,
        exports: &[],
        inits: &[],
        bootstrap_init: None,
        symbol_names: &[],
        producer: None,
    };
    let mut image = LinearGuard::new(cap::Vec::<u8>::new(), move |v| v.drop_with(alloc));
    with alloc = alloc { export_records(&program, target.platform(), &mut image) }.unwrap();
    target.verify_image(image.as_slice(), alloc).unwrap();
    assert!(target.verify_image(&image.as_slice()[..64], alloc).is_err());
    with alloc = alloc {
        export_records_dylib(&program, target.platform(), &[("main", main)], "example.dll", &mut image)
    }.unwrap();
    assert!(target.verify_image(image.as_slice(), alloc).is_err());

    // The escaping instance has the same code as two private instances. Only
    // the two whose addresses are unobserved may fold together.
    let escaped = Symbol::of_name("escaped");
    let copies = [main, escaped, Symbol::of_name("a"), Symbol::of_name("b")]
        .map(|symbol| RecordFunction { symbol, ..functions[0] });
    let twins = RecordsProgramIn { functions: &copies, ..program };
    let (result, _, slots) = with alloc = alloc {
        export_records_par_vec(
            &twins, &[], None, target.platform(), ElfLinkMode::DynamicGlibc,
            &mut image, None, &[escaped, main], &blaze_export::SequentialExportRunner,
        )
    }.unwrap();
    assert!(slots.is_none());
    assert_eq!(result.folded, 1);
    assert_eq!(blaze_export::pe::verify_pe32plus(image.as_slice()).unwrap().export_count, 0);
}
