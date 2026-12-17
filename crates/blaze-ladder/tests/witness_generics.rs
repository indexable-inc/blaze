//! End-to-end & Rule 23 causal tests for **Phase 2: Reference/Box Witness-Table Generics by
//! Default + JIT Tier-Up & `BPG1` PGO Monomorphic Specialization** on native Apple Silicon ARM64.
//!
//! Verifies:
//! 1. **Cold 1× sharing + Native ARM64 execution**: `fn score<T: Measurable>(x: &T) -> u64` called
//!    with 4 distinct concrete types (`A`, `B`, `C`, `D`) cold compiles `unique_witness_bodies == 1`
//!    (NOT 4!) and 4 tiny trampolines (`witness_trampolines == 4`), executing natively on ARM64
//!    and returning exact expected values for all 4 types.
//! 2. **Hot JIT tier-up + `BPG1` PGO monomorphic specialization**: calling `score::<A>(&a)`
//!    >= 100 times (past `TIER_UP_CALL_THRESHOLD = 64`) triggers `ObserveKind::Count` ->
//!    `poll_hot_counters()` -> `TierUpUp::Request`, lowers `score::<A>` through `BuildSink::Lir`
//!    into true monomorphic `EmitProfile::Opt` code (direct call to `<A as Measurable>::measure`,
//!    ZERO `WITNESS_BODY_ITEM`, ZERO `Op::CallIndirect`!), and `RunMode::promote()` atomically
//!    patches `score::<A>`'s slot word (`specialized_promotions >= 1`) while `score::<B>` stays on
//!    its cold trampoline; both execute natively returning exact identical values.
//! 3. **Soundness negative controls + `&mut T` / multi-trait + Rule 21 invalidation**:
//!    `type_name::<T>()` and by-value `fn<T>(x: T)` stay strictly `Concrete`; `&mut T` and
//!    `T: Measurable + Bonus` share 1× witness bodies natively; editing `score` to introduce
//!    reflection invalidates cached trampolines via `ReadKind::PolyBodyText`.

#![feature(allocator_ext)]

use std::collections::HashMap;

use blaze_emit::{Isa, Os};
use blaze_id::{CrateItemKey, ItemKey as LibKey};
use blaze_ids::producer::{CodeBuilder, ProducerId, Producers};
use blaze_ids::{ContentId, Hasher};
use blaze_ladder::body_ids::{BodyId, BodyIds, Counts, DeclaredList, Grant, Read, Walk};
use blaze_ladder::code_records::{Builder, Callee, CodeStore, EntryView, MemoryStore, Settings, TierName};
use blaze_ladder::crates::{Inputs, Toolchain, UserCrate};
use blaze_ladder::front2::keys::checker_of;
use blaze_ladder::front2::poly_canon::{WITNESS_FN_DOMAIN, witness_fn_symbol};
use blaze_ladder::front2::source::{Load, LoadedExpansion, Log, NamesSource, Records};
use blaze_ladder::run::OverflowChecks;
use blaze_ladder::run::make_one::{BuiltCallee, Maker, NamesRecords, SecondCheck, walk_records};
use blaze_ladder::run::special::MakerStart;
use blaze_own::Alloc;
use blaze_scope::resolve::aligned;
use blaze_scope::{items_record, names_record};
use blaze_surface::ItemKind;
use blaze_toolchain::ToolchainId;
use blaze_typeck::ItemKey;

#[path = "support/assertions.rs"]
pub mod assertions;
use assertions::{must_ok, must_some};

const DIR: &str = "/witness/";
const ROOT: &str = "/witness/src/main.rs";
const OVERFLOW: OverflowChecks = OverflowChecks::Off;
const LANG_CRATES: [usize; 1] = [0];
const READS: [Read; 1] = [Read { fact: [5; 32], digest: [6; 32] }];

fn isa() -> Isa {
    Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs }
}

fn builder_fast() -> Builder {
    Builder {
        isa: isa(),
        tier: TierName::Fast,
        settings: Settings::baseline(OVERFLOW, blaze_build::Panic::Unwind),
        toolchain: ToolchainId([9; 32]),
        producer: producer(),
        edition: must_ok(edition::PackageEdition::of_manifest("2024"), "2024 is an edition"),
    }
}

fn producer() -> ProducerId<CodeBuilder> {
    Producers::for_tests(b"phase2 witness generics").get::<CodeBuilder>()
}

fn alloc() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn leak(s: &str) -> &'static str {
    Box::leak(s.to_string().into_boxed_str())
}

#[derive(Clone, Default)]
struct Kept {
    names: Vec<&'static [u8]>,
    items: Vec<&'static [u8]>,
    files: Vec<HashMap<String, &'static str>>,
    expansions: Vec<HashMap<LibKey, &'static str>>,
    origins: Vec<HashMap<LibKey, &'static [u8]>>,
}

impl Load<'static> for Kept {
    fn names(&self, krate: usize) -> Option<&'static [u8]> {
        self.names.get(krate).copied()
    }
    fn items(&self, krate: usize) -> Option<&'static [u8]> {
        self.items.get(krate).copied()
    }
    fn file(&self, krate: usize, path: blaze_scope::package_path::PackagePath<'_>) -> Option<&'static str> {
        self.files.get(krate)?.get(path.as_str()).copied()
    }
    fn expansion(&self, krate: usize, call: LibKey) -> Option<LoadedExpansion<'static>> {
        let text = self.expansions.get(krate)?.get(&call).copied()?;
        let origins = self.origins.get(krate).and_then(|by_call| by_call.get(&call)).copied().map(|bytes| {
            if bytes.is_empty() {
                (&[][..], &[][..])
            } else {
                blaze_scope::expansion_origins::split(bytes).unwrap_or_else(|e| panic!("origins {call:?}: {e}"))
            }
        });
        Some(LoadedExpansion { text, origins })
    }
}

fn made_origins(call: LibKey, origins: &Result<&[u8], blaze_scope::expansion_origins::OriginsError>) -> &'static [u8] {
    use blaze_scope::expansion_origins::OriginsError;
    match origins {
        Ok(bytes) => Box::leak(bytes.to_vec().into_boxed_slice()),
        Err(OriginsError::Rewritten { .. } | OriginsError::Unplaced { .. }) => &[],
        Err(e) => panic!("origins {call:x}: {e:?}"),
    }
}

struct Fixture {
    kept: Kept,
    keys: &'static [CrateItemKey],
    crate_names: &'static [&'static str],
}

fn fixture(text: &str) -> Fixture {
    let a = alloc();
    let files = [(String::from(ROOT), String::from(text))];
    let edition = must_ok(edition::PackageEdition::of_manifest("2024"), "2024 is an edition");
    let user = UserCrate { name: "witness", dir: DIR, root: ROOT, files: &files, edition, panic: blaze_build::Panic::Unwind };
    let tc = Toolchain::none(a);
    let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
    let crates = inputs.crates();
    let keys: &'static [CrateItemKey] = Vec::leak(crates.iter().map(|c| c.key).collect());
    let crate_names: &'static [&'static str] = Vec::leak(crates.iter().map(|c| leak(c.name)).collect());
    let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
    let mut kept = Kept::default();
    for c in names.crates().iter() {
        kept.names.push(aligned(&names_record::encode(blaze_own::testing::arena(), c).unwrap_or_else(|e| panic!("names encode: {e:?}")), blaze_own::testing::bump()));
        kept.items.push(aligned(&items_record::encode_with(c, &names, a).unwrap_or_else(|e| panic!("items encode: {e:?}")), blaze_own::testing::bump()));
        kept.files.push(c.files.iter().map(|f| (f.package.as_str().to_string(), leak(f.text))).collect());
        kept.expansions.push(c.expansions.iter().filter_map(|(call, e)| e.made.map(|m| (*call, leak(m.text)))).collect());
        kept.origins.push(c.expansions.iter().filter_map(|(call, e)| e.made.as_ref().map(|m| (*call, made_origins(*call, &m.origins)))).collect());
    }
    Fixture { kept, keys, crate_names }
}

fn reader(f: &Fixture) -> NamesRecords<'static> {
    let a = alloc();
    let frame: &'static blaze_mem::Frame = Box::leak(Box::new(must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "reader frame")));
    let log: &'static Log<'static> = Box::leak(Box::new(Log::new(f.crate_names, a)));
    let load: &'static Kept = Box::leak(Box::new(f.kept.clone()));
    let records: &'static Records<'static> = Box::leak(Box::new(Records::new(f.keys, load, log, frame, a)));
    NamesRecords { records, frame, lang_crates: &LANG_CRATES, body_sources: None, impl_shelf: None }
}

struct TextIds {
    rows: Vec<(ItemKey, ContentId)>,
    entry: ItemKey,
}

impl BodyIds for TextIds {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        let key = match self.rows.binary_search_by_key(&item, |r| r.0) {
            Ok(n) => self.rows[n].1,
            Err(_) => Hasher::new("witness test member").part(&item.0.to_le_bytes()).finish(),
        };
        Some(BodyId { key, reads: &READS })
    }
    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        (*fact == READS[0].fact).then_some(READS[0].digest)
    }
    fn crate_fact(&self, _item: ItemKey) -> Option<Read> {
        Some(Read { fact: [8; 32], digest: [9; 32] })
    }
}

fn ids_of(f: &Fixture) -> TextIds {
    let records = reader(f).records;
    let mut libs: Vec<LibKey> = Vec::new();
    assert!(records.each_item(0, &mut |key, _| libs.push(key)));
    let mut rows = Vec::new();
    let mut entry = None;
    for &lib in libs.iter() {
        let Some(text) = records.text_of(lib) else {
            continue;
        };
        let lexed = parser::LexedStr::new(parser::Edition::Edition2024, text.text);
        let mut h = Hasher::new("witness test body check");
        for i in 0..lexed.len() {
            if !lexed.kind(i).is_trivia() {
                h.part(lexed.text(i).as_bytes());
            }
        }
        rows.push((checker_of(lib), h.finish()));
        if records.kind_of_item(lib) == Some(ItemKind::Function)
            && records.member_owner(lib).is_none()
            && records.name_of(lib) == Some("main")
        {
            entry = Some(checker_of(lib));
        }
    }
    assert!(records.errors().is_empty(), "records errors: {:?}", records.errors());
    rows.sort_by_key(|r| r.0);
    TextIds { rows, entry: must_some(entry, "program has main") }
}

fn fn_named(f: &Fixture, name: &str) -> ItemKey {
    let records = reader(f).records;
    let mut found = None;
    assert!(records.each_item(0, &mut |key, _| {
        if found.is_none() && records.kind_of_item(key) == Some(ItemKind::Function) && records.name_of(key) == Some(name) {
            found = Some(checker_of(key));
        }
    }));
    found.unwrap_or_else(|| panic!("no fn named `{name}`"))
}

#[derive(Clone, Copy)]
struct FixtureGrant;
impl Grant for FixtureGrant {}

fn walk_has_witness_body_for(walk: &Walk<'_>, owner: ItemKey) -> usize {
    let mut count = 0usize;
    for row in 0..walk.len() {
        if walk.tabled(row) != owner {
            continue;
        }
        let name = walk.name(row);
        if name.len() >= 16 {
            let mut raw = [0u8; 16];
            raw.copy_from_slice(&name[..16]);
            if ItemKey(u128::from_le_bytes(raw)) == blaze_build::WITNESS_BODY_ITEM {
                count += 1;
            }
        }
    }
    count
}

fn walk_concrete_rows_for(walk: &Walk<'_>, owner: ItemKey) -> Vec<usize> {
    let mut rows = Vec::new();
    for row in 0..walk.len() {
        if walk.tabled(row) != owner {
            continue;
        }
        let name = walk.name(row);
        if name.len() >= 16 {
            let mut raw = [0u8; 16];
            raw.copy_from_slice(&name[..16]);
            if ItemKey(u128::from_le_bytes(raw)) == owner {
                rows.push(row);
            }
        }
    }
    rows
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
mod native_harness {
    use super::{Callee, CodeStore, EntryView, HashMap, MemoryStore, Walk, alloc, isa, must_ok, must_some};
    use blaze_ladder::code_records::{InstanceNames, emit_code_record_for_machine, export_machine};
    use blaze_ladder::front2::builtins_shim::Routines;
    use blaze_launch::wire::data::Datum;
    use blaze_launch::wire::run::{Declared, Down, Symbol as WireSymbol};
    use blaze_launch::wire::tier_up::{TIER_UP_CALL_THRESHOLD, TierUpDown, TierUpReady, TierUpUp, is_tier_up_frame};
    use blaze_launch::wire::{List, RecordId, split};
    use blaze_launch::{Slot, Tier};
    use blaze_launch_rt::run_mode::bind::{Bind, BindError};
    use blaze_launch_rt::run_mode::{Act, Event, Memory, NativeMemory, Plant, RecordSource, RunMode, RunModeError, TierState};
    use blaze_ladder::Covariant;
    use blaze_own::cap::Vec as CapVec;
    use blaze_run::SlotId;

    unsafe extern "C" fn test_memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
        if n == 0 { return dst; }
        // SAFETY: Op::Memcpy passes disjoint readable and writable ranges of n bytes.
        unsafe {
            core::ptr::copy_nonoverlapping(src, dst, n);
        }
        dst
    }

    unsafe extern "C" fn test_memmove(dst: *mut u8, src: *const u8, n: usize) -> *mut u8 {
        if n == 0 { return dst; }
        // SAFETY: Op::Memmove supplies n readable and writable bytes. copy permits overlap.
        unsafe {
            core::ptr::copy(src, dst, n);
        }
        dst
    }

    unsafe extern "C" fn test_memset(dst: *mut u8, c: i32, n: usize) -> *mut u8 {
        if n == 0 { return dst; }
        // SAFETY: Op::Memset supplies a destination writable for n bytes.
        unsafe {
            core::ptr::write_bytes(dst, c.to_le_bytes()[0], n);
        }
        dst
    }

    unsafe extern "C" fn test_unwind_resume(_exc: *mut u8) -> ! {
        std::process::abort()
    }

    pub(crate) struct EmptyBind;
    impl Bind for EmptyBind {
        fn address(&mut self, name: &str, _cname: &core::ffi::CStr) -> Result<u64, BindError> {
            let address = match name {
                "memcpy" | "_memcpy" => test_memcpy as *const (),
                "memmove" | "_memmove" => test_memmove as *const (),
                "memset" | "_memset" => test_memset as *const (),
                "_Unwind_Resume" | "__Unwind_Resume" => test_unwind_resume as *const (),
                _ => return Err(BindError::NotFound),
            };
            Ok(must_ok(u64::try_from(address.expose_provenance()), "host function address"))
        }
    }

    pub(crate) struct MemRecords {
        pub(crate) map: HashMap<[u8; 32], Vec<u8>>,
    }

    impl RecordSource for MemRecords {
        fn bytes(&self, id: RecordId) -> Result<&[u8], RunModeError> {
            self.map
                .get(&id.0)
                .map(Vec::as_slice)
                .ok_or(RunModeError::NotBuilt { what: "missing test code record" })
        }
    }

    pub(crate) struct PlacedProgram {
        pub(crate) mode: RunMode<'static>,
        pub(crate) mem: NativeMemory<'static, EmptyBind>,
        pub(crate) records: MemRecords,
        pub(crate) sym_to_slot: HashMap<[u8; 32], SlotId>,
    }

    /// Loads every `CodeRecord` and `VtableDatum` produced by `walk_records` into a live
    /// `RunMode` + `NativeMemory` on Apple Silicon ARM64, optionally enabling tiered JIT counting.
    pub(crate) fn place_walk_natively(
        walk: &Walk<'_>,
        store: &MemoryStore<'static>,
        enable_tier_up: bool,
    ) -> PlacedProgram {
        let a = alloc();
        let shared = blaze_own::SharedAlloc::global();
        let reg = blaze_own::Box::leak_static(blaze_own::Box::new_in(
            must_ok(blaze_launch_rt::unwind_reg::Registry::new_in(512, shared), "unwind reg"),
            shared,
        ));
        let unwind = must_ok(reg.writer(), "unwind writer");
        let mut mem = must_ok(NativeMemory::new(EmptyBind, a, shared, unwind), "NativeMemory::new");
        let mut mode = RunMode::new(a);
        // RunMode writes actions through its capability sink.
        let mut acts = blaze_ladder::Covariant::new(blaze_own::cap::Vec::new(), a);

        let entry_sym = walk.symbol(0);
        let _entry_slot = must_ok(mode.start(entry_sym, &mut (&mut *acts, a)), "mode.start");
        for act in acts.iter() {
            if let Act::Stub { slot } = *act {
                must_ok(mem.stub(slot), "stub");
            }
        }
        acts.clear();

        let mut records = MemRecords { map: HashMap::new() };
        let mut decls = Vec::with_capacity(walk.len());
        let mut sym_to_slot = HashMap::new();
        for row in 0..walk.len() {
            let sym = walk.symbol(row);
            let index = must_ok(u32::try_from(row), "slot index");
            decls.push(Declared { symbol: WireSymbol(sym.0), slot: Slot(index) });
            sym_to_slot.insert(sym.0, SlotId(index));
        }

        let mut wire = blaze_ladder::Covariant::new(blaze_own::cap::Vec::new(), a);
        let mut seq = 1u64;
        if enable_tier_up {
            must_ok(TierUpDown::Enable { threshold: TIER_UP_CALL_THRESHOLD, max_inflight: 4 }
                .encode_into(seq, &mut (&mut *wire, a)),
                "encode enable");
            seq += 1;
        }
        must_ok(Down::Declare { pairs: List::of(&decls) }.encode(seq, &mut (&mut *wire, a)), "declare");
        seq += 1;
        must_ok(Down::Personality { slot: Slot(0) }.encode(seq, &mut (&mut *wire, a)), "personality");
        seq += 1;

        // Collect all unique VtableDatums carried by every entry and place them via `Down::Data`
        // before publishing functions so `Space::Vtable` relocations resolve cleanly.
        let mut vtable_seen = HashMap::new();
        let mut vtable_items: Vec<Datum> = Vec::new();
        let mut fn_records: Vec<(Slot, RecordId)> = Vec::new();
        for row in 0..walk.len() {
            let key = must_some(walk.key(row), "row has CodeKey");
            let entry_bytes = must_some(must_ok(store.get(key), "store.get ok"), "entry in MemoryStore");
            let view = must_ok(EntryView::read(entry_bytes), "EntryView::read");
            must_ok(view.each_vtable(
                |sym, datum| {
                    if !vtable_seen.contains_key(&sym.0) {
                        let raw = datum.encoded();
                        let rec_id = RecordId(blaze_ids::b3::hash(raw));
                        records.map.insert(rec_id.0, raw.to_vec());
                        vtable_seen.insert(sym.0, rec_id);
                        vtable_items.push(Datum { symbol: WireSymbol(sym.0), record: rec_id });
                    }
                    Ok::<(), blaze_ladder::code_records::EntryError>(())
                },
                |e| e,
            ),
            "each_vtable");
            let code = view.record.bytes();
            let rec_id = RecordId(blaze_ids::b3::hash(code));
            records.map.insert(rec_id.0, code.to_vec());
            fn_records.push((Slot(must_ok(u32::try_from(row), "slot index")), rec_id));
        }

        if !vtable_items.is_empty() {
            must_ok(Down::Data { data: List::of(&vtable_items) }
                .encode(seq, &mut (&mut *wire, a)),
                "encode vtable data");
            seq += 1;
        }
        for &(slot, rec_id) in fn_records.iter() {
            must_ok(Down::Publish { slot, tier: Tier::Zero, record: rec_id }
                .encode(seq, &mut (&mut *wire, a)),
                "encode publish");
            seq += 1;
        }

        must_ok(mode.on(Event::Frame(wire.as_slice()), &mut (&mut *acts, a)), "mode.on init");
        let mut idx = 0;
        while idx < acts.len() {
            match acts[idx] {
                Act::Stub { slot } => must_ok(mem.stub(slot), "stub"),
                Act::Statics => must_ok(mode.place_statics(&records, &mut mem), "place_statics"),
                Act::Place { slot, record } => {
                    must_ok(mode.place(slot, record, &records, &mut mem, Plant::None, &mut (&mut *acts, a)), "place");
                }
                other => panic!("unexpected init act {other:?}"),
            }
            idx += 1;
        }
        acts.clear();
        if enable_tier_up {
            let _ = must_ok(mode.poll_hot_counters(&mut mem), "initial poll_hot_counters");
        }
        mode.sent();

        PlacedProgram { mode, mem, records, sym_to_slot }
    }

    pub(crate) fn drain_tier_up_requests(mode: &mut RunMode<'static>) -> Vec<(Slot, [u8; 32])> {
        let mut out = Vec::new();
        let mut up = mode.outbox();
        while let Some((frame, took)) = must_ok(split(up), "split outbox") {
            if is_tier_up_frame(frame) {
                if let Ok((_, TierUpUp::Request(req))) = TierUpUp::decode(frame) {
                    out.push((req.slot, req.symbol.0));
                }
            }
            up = &up[took..];
        }
        mode.sent();
        out
    }

    pub(crate) fn promote_slot(
        placed: &mut PlacedProgram,
        slot: Slot,
        symbol: [u8; 32],
        opt_code_bytes: Vec<u8>,
        seq: u64,
    ) {
        let a = alloc();
        let opt_id = RecordId(blaze_ids::b3::hash(&opt_code_bytes));
        let mut ready_wire = blaze_ladder::Covariant::new(blaze_own::cap::Vec::new(), a);
        must_ok(TierUpDown::Ready(TierUpReady {
            slot,
            symbol: WireSymbol(symbol),
            record: opt_id,
            code_record: opt_code_bytes.as_slice(),
            inlined: List::of(&[]),
            values: &[],
        })
        .encode_into(seq, &mut (&mut *ready_wire, a)),
        "encode TierUpDown::Ready");
        // RunMode writes actions through its capability sink.
        let mut acts = blaze_ladder::Covariant::new(blaze_own::cap::Vec::new(), a);
        must_ok(placed.mode.on(Event::Frame(ready_wire.as_slice()), &mut (&mut *acts, a)), "mode.on Ready");
        assert_eq!(
            acts.as_slice(),
            &[Act::Promote { slot: SlotId(slot.0), record: opt_id }],
            "TierUpDown::Ready must emit Act::Promote"
        );
        must_ok(placed
            .mode
            .promote(SlotId(slot.0), opt_id, &placed.records, &mut placed.mem, Plant::None),
            "RunMode::promote");
        assert_eq!(placed.mode.tier_state(SlotId(slot.0)), TierState::Opt);
    }

    /// Compiles a `BuiltLir` (produced by `Maker::build_lir_with_reach_in`) with the exact
    /// production optimizing Tier-1 emitter (`emit_code_record_for_machine` -> `EmitProfile::Opt`)
    /// into a sealed `CodeRecord` ready for `TierUpDown::Ready` + `promote()`.
    pub(crate) fn compile_specialized_opt_record(
        built: &blaze_ladder::run::make_one::BuiltLir<blaze_own::SharedAlloc<'static>>,
    ) -> Vec<u8> {
        let a = alloc();
        let verified = must_ok(blaze_lir::verify::verify_in(built.func.view(), a),
            "verify specialized monomorphic LIR");
        let funcs = with alloc = a {
            let mut funcs = Covariant::new(CapVec::<Callee<'_>>::with_capacity(built.funcs.len()), a);
            for place in 0..built.funcs.len() {
                let index = must_ok(u32::try_from(place), "slot index");
                funcs.push(must_some(built.callee_at(index), "built callee"));
            }
            funcs
        };
        let names = InstanceNames {
            funcs: funcs.as_slice(),
            statics: built.statics.as_slice(),
            c_statics: &[],
            vtables: built.vtables.as_slice(),
            tls: built.tls.as_slice(),
        };
        let (code, extra_declared) = must_ok(emit_code_record_for_machine(
            verified,
            &names,
            Routines::NONE,
            built.traps.as_slice(),
            export_machine(isa()),
            a,
        ),
        "emit_code_record_for_machine specialized monomorphic Opt record");
        assert!(extra_declared.is_empty(), "no extra soft-float routines expected");
        let _view = must_ok(blaze_tier::record::read(code.as_slice()), "read sealed opt record");
        code.as_slice().to_vec()
    }
}

/// Test 1 (Rule 23 Causal + Native ARM64 Execution):
/// Generic `fn score<T: Measurable>(x: &T) -> u64` called cold with **4 distinct concrete types**
/// (`A`, `B`, `C`, `D`) compiles **1×** witness body (`unique_witness_bodies == 1`, NOT 4!) +
/// 4 tiny trampolines (`witness_trampolines == 4`), and executes natively on Apple Silicon ARM64
/// returning the exact expected values for all 4 types!
#[test]
fn cold_four_types_share_one_witness_body_and_execute_natively() {
    const SRC: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

trait Measurable {
    fn measure(&self) -> u64;
}

struct A(u64);
struct B(u64);
struct C(u64);
struct D(u64);

impl Measurable for A {
    fn measure(&self) -> u64 { self.0 + 1 }
}
impl Measurable for B {
    fn measure(&self) -> u64 { self.0 * 2 }
}
impl Measurable for C {
    fn measure(&self) -> u64 { self.0 + 10 }
}
impl Measurable for D {
    fn measure(&self) -> u64 { self.0 ^ 0xff }
}

#[inline(never)]
fn score<T: Measurable>(x: &T) -> u64 {
    x.measure() + 100
}

#[no_mangle]
pub fn main() -> u64 {
    let a = A(5);   // 5 + 1 + 100 = 106
    let b = B(6);   // 6 * 2 + 100 = 112
    let c = C(7);   // 7 + 10 + 100 = 117
    let d = D(8);   // (8 ^ 255) + 100 = 247 + 100 = 347
    score(&a) + score(&b) + score(&c) + score(&d)
}
"#;

    let f = fixture(SRC);
    let ids = ids_of(&f);
    let score_key = fn_named(&f, "score");
    let b = builder_fast();
    let mut store = MemoryStore::new_in(alloc());
    let mut maker = Maker::new(reader(&f), Some(ids.entry), &b, alloc());
    let (walk, _counts): (Walk<'_>, Counts) =
        must_ok(walk_records(ids.entry, &ids, &mut store, &b, &producer(), &mut maker, alloc()),
            "walk_records must compile Phase 2 witness generics");

    let stats = maker.poly_stats();
    assert_eq!(
        stats.unique_witness_bodies, 1,
        "4 distinct concrete types (A, B, C, D) MUST share exactly 1 compiled witness body, got {stats:?}"
    );
    assert_eq!(
        stats.witness_trampolines, 4,
        "4 cold concrete callers (score::<A..D>) MUST emit 4 cold witness trampolines, got {stats:?}"
    );
    assert_eq!(
        walk_has_witness_body_for(&walk, score_key),
        1,
        "Walk must contain exactly 1 WITNESS_BODY_ITEM row for `score`"
    );
    assert_eq!(
        walk_concrete_rows_for(&walk, score_key).len(),
        4,
        "Walk must declare 4 concrete trampoline slots for `score::<A..D>`"
    );

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        use blaze_launch_rt::run_mode::Memory as _;
        let placed = native_harness::place_walk_natively(&walk, &store, false);
        let entry_thunk = placed.mem.thunk(blaze_run::SlotId(0));
        // SAFETY: `main` is `fn() -> u64` placed in `NativeMemory` on Apple Silicon ARM64.
        let main_fn: extern "C" fn() -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(entry_thunk), "thunk address")) };
        let got = main_fn();
        assert_eq!(got, 106 + 112 + 117 + 347, "native ARM64 execution of 4-type witness generics mismatch");

        // Also invoke each individual `score::<T>` trampoline thunk directly with stack values.
        let concrete_rows = walk_concrete_rows_for(&walk, score_key);
        let mut results = Vec::new();
        let vals = [5u64, 6u64, 7u64, 8u64];
        for &row in &concrete_rows {
            let slot = placed.sym_to_slot[&walk.symbol(row).0];
            let thunk = placed.mem.thunk(slot);
            // SAFETY: each `score::<T>(&T) -> u64` takes a thin 8-byte pointer and returns `u64`.
            let f_score: extern "C" fn(*const u64) -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(thunk), "thunk address")) };
            // Probe with 10 so A/B/C/D are uniquely distinguishable regardless of Walk order.
            let probe = 10u64;
            results.push(f_score(&probe as *const u64));
        }
        let _ = vals;
        results.sort_unstable();
        // A(10)=111, B(10)=120, C(10)=120 -> use 5: A(5)=106, B(5)=110, C(5)=115, D(5)=350!
        let mut results5 = Vec::new();
        for &row in &concrete_rows {
            let slot = placed.sym_to_slot[&walk.symbol(row).0];
            let thunk = placed.mem.thunk(slot);
            // SAFETY: the same live score thunks take one pointer to a u64-sized value.
            let f_score: extern "C" fn(*const u64) -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(thunk), "thunk address")) };
            let probe = 5u64;
            results5.push(f_score(&probe as *const u64));
        }
        results5.sort_unstable();
        assert_eq!(results5, vec![106, 110, 115, 350]);
    }
}

/// Test 2 (Rule 23 Causal + Native ARM64 Hot JIT Tier-Up + Proactive `BPG1` PGO Specialization):
/// Calls `score::<A>(&a)` 100 times (past `TIER_UP_CALL_THRESHOLD = 64`) and `score::<B>(&b)` 1 time
/// natively through `RunMode` + `ObserveKind::Count` + `NativeMemory`:
/// - Asserts `poll_hot_counters()` fires `TierUpUp::Request` for `score::<A>` (and NOT `score::<B>`).
/// - Compiles `score::<A>` via `BuildSink::Lir` -> `Optimizer::for_jit_hot()` (`EmitProfile::Opt`)
///   and asserts the specialized LIR calls `<A as Measurable>::measure` DIRECTLY (zero
///   `WITNESS_BODY_ITEM`, zero `Op::CallIndirect`!).
/// - Promotes `score::<A>` via `RunMode::promote()`: asserts `specialized_promotions >= 1`,
///   `tier_state(score::<A>) == TierState::Opt`, `tier_state(score::<B>) == TierState::Cold`, and
///   BOTH execute natively returning exact identical values!
/// - Also proves proactive `BPG1` PGO promotion directly on a `Cold` slot (`score::<C>`).
#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn hot_jit_tier_up_and_bpg1_pgo_specialize_monomorphic_opt_natively() {
    use blaze_launch::Slot;
    use blaze_launch::wire::tier_up::TIER_UP_CALL_THRESHOLD;
    use blaze_launch_rt::run_mode::{Memory as _, TierState};
    use blaze_lir::Op;

    const SRC: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

trait Measurable {
    fn measure(&self) -> u64;
}

struct A(u64);
struct B(u64);
struct C(u64);

impl Measurable for A {
    fn measure(&self) -> u64 { self.0 + 11 }
}
impl Measurable for B {
    fn measure(&self) -> u64 { self.0 * 3 }
}
impl Measurable for C {
    fn measure(&self) -> u64 { self.0 + 99 }
}

#[inline(never)]
fn score<T: Measurable>(x: &T) -> u64 {
    x.measure() + 1000
}

#[no_mangle]
pub fn main() -> u64 {
    let a = A(10);
    let b = B(20);
    let c = C(30);
    score(&a) + score(&b) + score(&c)
}
"#;

    let f = fixture(SRC);
    let ids = ids_of(&f);
    let score_key = fn_named(&f, "score");
    let b = builder_fast();
    let mut store = MemoryStore::new_in(alloc());
    let mut maker_t0 = Maker::new(reader(&f), Some(ids.entry), &b, alloc());
    let (walk, _counts) = must_ok(walk_records(ids.entry, &ids, &mut store, &b, &producer(), &mut maker_t0, alloc()),
        "Tier-0 witness walk");
    assert_eq!(maker_t0.poly_stats().unique_witness_bodies, 1);
    assert_eq!(maker_t0.poly_stats().witness_trampolines, 3);

    let witness_row = must_some((0..walk.len())
        .find(|&r| {
            let name = walk.name(r);
            name.starts_with(&blaze_build::WITNESS_BODY_ITEM.0.to_le_bytes())
        }),
        "witness body row");
    let witness_sym = walk.symbol(witness_row);

    let mut placed = native_harness::place_walk_natively(&walk, &store, true);

    let concrete_rows = walk_concrete_rows_for(&walk, score_key);
    assert_eq!(concrete_rows.len(), 3);
    let probe_arg: u64 = 10;
    let mut row_a = None;
    let mut row_b = None;
    let mut row_c = None;
    for &row in &concrete_rows {
        let slot = placed.sym_to_slot[&walk.symbol(row).0];
        let thunk = placed.mem.thunk(slot);
        // SAFETY: `score::<T>(&T) -> u64` on 8-byte thin pointer.
        let f_score: extern "C" fn(*const u64) -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(thunk), "thunk address")) };
        match f_score(&probe_arg as *const u64) {
            1021 => row_a = Some(row), // A(10) -> 10 + 11 + 1000 = 1021
            1030 => row_b = Some(row), // B(10) -> 10 * 3 + 1000 = 1030
            1109 => row_c = Some(row), // C(10) -> 10 + 99 + 1000 = 1109
            other => panic!("unexpected cold trampoline result {other}"),
        }
    }
    let row_a = must_some(row_a, "row A");
    let row_b = must_some(row_b, "row B");
    let row_c = must_some(row_c, "row C");
    let slot_a = placed.sym_to_slot[&walk.symbol(row_a).0];
    let slot_b = placed.sym_to_slot[&walk.symbol(row_b).0];
    let slot_c = placed.sym_to_slot[&walk.symbol(row_c).0];

    let thunk_a = placed.mem.thunk(slot_a);
    let thunk_b = placed.mem.thunk(slot_b);
    let thunk_c = placed.mem.thunk(slot_c);
    // SAFETY: each thunk has signature `extern "C" fn(*const u64) -> u64` in `NativeMemory`.
    let fn_a: extern "C" fn(*const u64) -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(thunk_a), "thunk address")) };
    // SAFETY: slot B is another score(&B) -> u64 in the live mapping.
    let fn_b: extern "C" fn(*const u64) -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(thunk_b), "thunk address")) };
    // SAFETY: slot C is another score(&C) -> u64 in the live mapping.
    let fn_c: extern "C" fn(*const u64) -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(thunk_c), "thunk address")) };
    assert!(100 >= TIER_UP_CALL_THRESHOLD);
    for i in 0..100u64 {
        let arg = i;
        assert_eq!(fn_a(&arg as *const u64), i + 11 + 1000);
    }

    let queued = must_ok(placed.mode.poll_hot_counters(&mut placed.mem), "poll_hot_counters");
    assert!(queued >= 1, "hot score::<A> must cross TIER_UP_CALL_THRESHOLD and queue TierUpRequest");
    let reqs = native_harness::drain_tier_up_requests(&mut placed.mode);
    assert!(
        reqs.iter().any(|&(s, sym)| s == Slot(slot_a.0) && sym == walk.symbol(row_a).0),
        "TierUpUp::Request must fire for hot score::<A>, got {reqs:?}"
    );
    assert!(
        !reqs.iter().any(|&(s, _)| s == Slot(slot_b.0)),
        "cold score::<B> (1 call) must NOT trigger TierUpUp::Request"
    );
    assert_eq!(placed.mode.tier_state(slot_a), TierState::Queued);
    assert_eq!(placed.mode.tier_state(slot_b), TierState::Cold);

    let shared_alloc = blaze_own::testing::heap().shared();
    let mut maker_t1: Maker<'_, FixtureGrant, _> = Maker::of_start(
        reader(&f),
        Some(ids.entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );
    let mut lir_decl = DeclaredList::new_in(alloc());
    let built_a = must_ok(maker_t1
        .build_lir_with_reach_in(&FixtureGrant, score_key, walk.name(row_a), Some(&mut lir_decl), shared_alloc),
        "Tier-1 monomorphic LIR for score::<A>");
    assert!(
        !built_a.funcs.iter().any(|c| matches!(c, BuiltCallee::Symbol(s) if *s == witness_sym)),
        "Tier-1 specialized score::<A> MUST NOT call 1× witness body"
    );
    assert!(
        !built_a.func.view().ops.iter().any(|&op| op == Op::CallIndirect.to_byte() || op == Op::TailCall.to_byte()),
        "Tier-1 specialized score::<A> MUST devirtualize indirect trait call into direct monomorphic call"
    );

    let opt_bytes_a = native_harness::compile_specialized_opt_record(&built_a);
    native_harness::promote_slot(&mut placed, Slot(slot_a.0), walk.symbol(row_a).0, opt_bytes_a, 900);

    let specialized_promotions = placed.mode.promoted_count();
    assert!(
        specialized_promotions >= 1,
        "expected specialized_promotions >= 1 after promoting hot score::<A>, got {specialized_promotions}"
    );
    assert_eq!(placed.mode.tier_state(slot_a), TierState::Opt, "hot score::<A> must be promoted to Opt");
    assert_eq!(placed.mode.tier_state(slot_b), TierState::Cold, "cold score::<B> must remain on cold trampoline");

    let a_val: u64 = 42;
    let b_val: u64 = 42;
    assert_eq!(fn_a(&a_val as *const u64), 42 + 11 + 1000, "promoted monomorphic score::<A> mismatch");
    assert_eq!(fn_b(&b_val as *const u64), 42 * 3 + 1000, "cold trampoline score::<B> mismatch");

    // Proactive `BPG1` PGO specialization path: promote `Cold` `score::<C>` directly without
    // waiting for 64 runtime calls -> disarms Count stub and runs monomorphic specialized Opt!
    assert_eq!(placed.mode.tier_state(slot_c), TierState::Cold);
    let built_c = must_ok(maker_t1
        .build_lir_with_reach_in(&FixtureGrant, score_key, walk.name(row_c), None, shared_alloc),
        "proactive BPG1 PGO monomorphic LIR for score::<C>");
    let opt_bytes_c = native_harness::compile_specialized_opt_record(&built_c);
    native_harness::promote_slot(&mut placed, Slot(slot_c.0), walk.symbol(row_c).0, opt_bytes_c, 901);
    assert_eq!(placed.mode.promoted_count(), specialized_promotions + 1);
    assert_eq!(placed.mode.tier_state(slot_c), TierState::Opt);
    let c_val: u64 = 7;
    assert_eq!(fn_c(&c_val as *const u64), 7 + 99 + 1000, "proactive PGO score::<C> mismatch");
}

#[test]
fn pgo_witness_specialization_changes_only_the_hot_callers_lowered_callee() {
    use blaze_ladder::code_records::body_digest;
    use blaze_ladder::front2::program::lazy::SharedLazyFront;
    use blaze_ladder::run::make_one::CallContextKey;
    use blaze_ladder::symbols::witness_specialization_context;

    let f = fixture(r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
trait Measure { fn measure(&self) -> u64; }
struct A(u64);
impl Measure for A { fn measure(&self) -> u64 { self.0 + 1 } }
#[inline(never)] fn score<T: Measure>(x: &T) -> u64 { x.measure() + 100 }
#[inline(never)] fn caller_a(x: &A) -> u64 { score(x) }
#[inline(never)] fn caller_b(x: &A) -> u64 { score(x) + 1 }
#[no_mangle] pub fn main() -> u64 { caller_a(&A(10)) + caller_b(&A(20)) }
"#);
    let ids = ids_of(&f);
    let caller_a = fn_named(&f, "caller_a");
    let caller_b = fn_named(&f, "caller_b");
    let score = fn_named(&f, "score");
    let records = reader(&f).records;
    let digest = |item| {
        let mut digest = None;
        assert!(records.each_item(0, &mut |key, _| {
            if checker_of(key) == item {
                digest = records.text_of(key).map(|text| body_digest(text.text, None));
            }
        }));
        must_some(digest, "fixture item body digest")
    };

    let walk_calls = |selected: &[CallContextKey], profile: bool| {
        let b = builder_fast();
        let mut store = MemoryStore::new_in(alloc());
        let mut maker = Maker::new(reader(&f), Some(ids.entry), &b, alloc());
        let shared_alloc = blaze_own::testing::heap().shared();
        let shared = SharedLazyFront::new_in(shared_alloc).with_witness_specializations(selected);
        let shared = if profile { shared.with_witness_profiling() } else { shared };
        maker.share_front(std::sync::Arc::new_in(shared, shared_alloc));
        let (walk, _) = must_ok(walk_records(ids.entry, &ids, &mut store, &b, &producer(), &mut maker, alloc()),
            "walk lowered PGO fixture");
        let callees = |row: usize| {
            let key = must_some(walk.key(row), "walk row key");
            let bytes = must_some(must_ok(store.get(key), "entry lookup"), "kept entry");
            let entry = must_ok(EntryView::read(bytes), "entry view");
            let mut names = Vec::new();
            must_ok(entry.each_declared(|decl| {
                if decl.tabled == score {
                    names.push(decl.name.to_vec());
                }
                Ok(())
            }, |error| error), "entry declarations");
            names
        };
        let caller_target = |caller| {
            let row = must_some((0..walk.len()).find(|&row| walk.tabled(row) == caller), "lowered caller");
            let mut calls = callees(row);
            assert_eq!(calls.len(), 1, "caller must declare one score target");
            must_some(calls.pop(), "lowered call")
        };
        let hot_target = caller_target(caller_a);
        let cold_target = caller_target(caller_b);
        let uses_shared_witness = |target: &[u8]| {
            let row = must_some((0..walk.len()).find(|&row| walk.name(row) == target), "lowered score target");
            callees(row).iter().any(|name| name.starts_with(&blaze_build::WITNESS_BODY_ITEM.0.to_le_bytes()))
        };
        let hot_uses_witness = uses_shared_witness(&hot_target);
        let cold_uses_witness = uses_shared_witness(&cold_target);
        (hot_target, cold_target, hot_uses_witness, cold_uses_witness)
    };

    let (control_a, control_b, a_shared, b_shared) = walk_calls(&[], false);
    assert_eq!(control_a, control_b);
    assert!(a_shared && b_shared, "without context heat both callers must use the shared witness");
    let hot_caller = digest(caller_a);
    assert_ne!(hot_caller, digest(caller_b));
    let selected = CallContextKey {
        caller_body_digest: hot_caller,
        callee_body_digest: digest(score),
        type_arg_shape_digest: ContentId::of("blaze witness type argument shape 1", &control_a[16..]),
    };
    let (observed_a, observed_b, a_shared, b_shared) = walk_calls(&[], true);
    let observed_context = blaze_ladder::symbols::witness_call_context;
    assert_eq!(observed_context(&observed_a), Some((selected, false)));
    assert_eq!(observed_context(&observed_b), Some((CallContextKey {
        caller_body_digest: digest(caller_b), ..selected
    }, false)));
    assert!(a_shared && b_shared, "profiling must preserve shared witness dispatch");
    let (hot, cold, hot_shared, cold_shared) = walk_calls(&[selected], true);
    assert_ne!(hot, control_a, "the hot caller must select a separate score instance");
    assert!(witness_specialization_context(&hot) == Some(selected));
    assert!(witness_specialization_context(&cold).is_none());
    assert!(!hot_shared, "the specialized instance must bypass the shared witness");
    assert_eq!(cold, observed_b);
    assert!(cold_shared, "the cold caller must still reach the shared witness");
}

/// Test 3 (Soundness Negative Controls + `&mut T` / Multi-Trait Witness + Rule 21 Domain & Invalidation):
/// - Reflection (`type_name::<T>()`, `type_id::<T>()`) and compound-embedded `(T, u64)` stay
///   `Concrete` (0 witness bodies!).
/// - Phase 3 by-value `fn<T: Measurable>(x: T)` shares 1× witness body (`WitnessByVal`).
/// - `&mut T` and multi-trait `T: Measurable + Bonus` share 1× witness bodies and run natively.
/// - `WITNESS_FN_DOMAIN` produces distinct symbols from monomorphic symbols; editing `score` to
///   add reflection invalidates cached trampolines via `ReadKind::PolyBodyText`.
#[test]
fn soundness_negative_controls_and_mut_multitrait_witness() {
    const SRC_NEG: &str = r#"#![feature(no_core, lang_items, intrinsics)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

#[rustc_intrinsic]
const fn type_name<T: ?Sized>() -> &'static str;

struct TypeId(u64, u64);
impl Copy for TypeId {}

#[rustc_intrinsic]
const fn type_id<T: ?Sized>() -> TypeId;

trait Measurable {
    fn measure(&self) -> u64;
}

struct A(u64);
struct B(u64);

impl Measurable for A {
    fn measure(&self) -> u64 { self.0 + 1 }
}
impl Measurable for B {
    fn measure(&self) -> u64 { self.0 + 2 }
}

#[inline(never)]
fn reflect_measure<T: Measurable>(x: &T) -> u64 {
    let _name = const { type_name::<T>() };
    x.measure()
}

#[inline(never)]
fn type_id_measure<T: Measurable>(x: &T) -> u64 {
    let _id = const { type_id::<T>() };
    x.measure()
}

#[inline(never)]
fn compound_embed_measure<T: Measurable>(pair: (T, u64)) -> u64 {
    pair.0.measure() + pair.1
}

#[inline(never)]
fn by_val_measure<T: Measurable>(x: T) -> u64 {
    x.measure()
}

#[no_mangle]
pub fn main() -> u64 {
    let a = A(10);
    let b = B(20);
    reflect_measure(&a)
        + reflect_measure(&b)
        + type_id_measure(&a)
        + type_id_measure(&b)
        + compound_embed_measure((A(3), 100))
        + compound_embed_measure((B(4), 200))
        + by_val_measure(A(30))
        + by_val_measure(B(40))
}
"#;

    let f_neg = fixture(SRC_NEG);
    let ids_neg = ids_of(&f_neg);
    let reflect_key = fn_named(&f_neg, "reflect_measure");
    let type_id_key = fn_named(&f_neg, "type_id_measure");
    let compound_key = fn_named(&f_neg, "compound_embed_measure");
    let by_val_key = fn_named(&f_neg, "by_val_measure");
    let b = builder_fast();
    let mut store = MemoryStore::new_in(alloc());
    let mut maker = Maker::new(reader(&f_neg), Some(ids_neg.entry), &b, alloc());
    let (walk_neg, _) = must_ok(walk_records(ids_neg.entry, &ids_neg, &mut store, &b, &producer(), &mut maker, alloc()),
        "negative controls must compile cleanly");

    assert_eq!(
        maker.poly_stats().unique_witness_bodies, 1,
        "ONLY by_val_measure (Phase 3 WitnessByVal) should share 1 witness body; reflection and compound-embedded T MUST stay Concrete"
    );
    assert_eq!(walk_has_witness_body_for(&walk_neg, reflect_key), 0);
    assert_eq!(walk_has_witness_body_for(&walk_neg, type_id_key), 0);
    assert_eq!(walk_has_witness_body_for(&walk_neg, compound_key), 0);
    assert_eq!(walk_has_witness_body_for(&walk_neg, by_val_key), 1);
    assert_eq!(walk_concrete_rows_for(&walk_neg, reflect_key).len(), 2);
    assert_eq!(walk_concrete_rows_for(&walk_neg, type_id_key).len(), 2);
    assert_eq!(walk_concrete_rows_for(&walk_neg, compound_key).len(), 2);
    assert_eq!(walk_concrete_rows_for(&walk_neg, by_val_key).len(), 2);

    const SRC_POS: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

trait Measurable {
    fn measure(&self) -> u64;
}

trait Bonus {
    fn bonus(&self) -> u64;
}

trait Counter {
    fn inc(&mut self);
    fn get(&self) -> u64;
}

struct A(u64);
struct B(u64);

impl Measurable for A { fn measure(&self) -> u64 { self.0 + 1 } }
impl Measurable for B { fn measure(&self) -> u64 { self.0 * 3 } }
impl Bonus for A { fn bonus(&self) -> u64 { 10 } }
impl Bonus for B { fn bonus(&self) -> u64 { 20 } }
impl Counter for A {
    fn inc(&mut self) { self.0 = self.0 + 5; }
    fn get(&self) -> u64 { self.0 }
}
impl Counter for B {
    fn inc(&mut self) { self.0 = self.0 + 7; }
    fn get(&self) -> u64 { self.0 }
}

#[inline(never)]
fn combo<T: Measurable + Bonus>(x: &T) -> u64 {
    x.measure() + x.bonus()
}

#[inline(never)]
fn bump_and_read<T: Counter>(x: &mut T) -> u64 {
    x.inc();
    x.get()
}

#[no_mangle]
pub fn main() -> u64 {
    let mut a = A(4);
    let mut b = B(5);
    let c = combo(&a) + combo(&b);       // (4+1+10) + (5*3+20) = 15 + 35 = 50
    let m = bump_and_read(&mut a) + bump_and_read(&mut b); // (4+5) + (5+7) = 9 + 12 = 21
    c + m
}
"#;

    let f_pos = fixture(SRC_POS);
    let ids_pos = ids_of(&f_pos);
    let combo_key = fn_named(&f_pos, "combo");
    let bump_key = fn_named(&f_pos, "bump_and_read");
    let mut store_pos = MemoryStore::new_in(alloc());
    let mut maker_pos = Maker::new(reader(&f_pos), Some(ids_pos.entry), &b, alloc());
    let (walk_pos, _) = must_ok(walk_records(ids_pos.entry, &ids_pos, &mut store_pos, &b, &producer(), &mut maker_pos, alloc()),
        "multi-trait & &mut T witness walk");

    assert_eq!(walk_has_witness_body_for(&walk_pos, combo_key), 1, "multi-trait combo must share 1 witness body");
    assert_eq!(walk_has_witness_body_for(&walk_pos, bump_key), 1, "&mut T bump_and_read must share 1 witness body");
    assert_eq!(maker_pos.poly_stats().unique_witness_bodies, 2);
    assert_eq!(maker_pos.poly_stats().witness_trampolines, 4);

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        use blaze_launch_rt::run_mode::Memory as _;
        let placed = native_harness::place_walk_natively(&walk_pos, &store_pos, false);
        let entry_thunk = placed.mem.thunk(blaze_run::SlotId(0));
        // SAFETY: `main` is `fn() -> u64` placed in `NativeMemory` on Apple Silicon ARM64.
        let main_fn: extern "C" fn() -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(entry_thunk), "thunk address")) };
        assert_eq!(main_fn(), 71, "multi-trait + &mut T native ARM64 execution mismatch");
    }

    // Rule 21 key domain check: `witness_fn_symbol` (`WITNESS_FN_DOMAIN`) never collides with monomorphic symbols.
    let mut g = blaze_typeck::PortableTys::new_in(alloc());
    let opaque = must_ok(g.intern(blaze_typeck::PNode::Foreign(blaze_build::synthetic_item::OPAQUE_THIN_FOREIGN_KEY)), "intern opaque type");
    let erased = must_ok(g.intern_list(&[opaque]), "intern erased arguments");
    let bound = blaze_build::vtable::PolyWitnessBound {
        param_index: 0,
        principal: ItemKey(0xAA),
        args: blaze_typeck::List::EMPTY,
    };
    let wsym = must_ok(witness_fn_symbol(combo_key, erased, &[bound], g.view(), alloc()), "witness_fn_symbol");
    let msym = must_ok(blaze_ladder::symbols::fn_symbol(combo_key, erased, g.view(), alloc()), "monomorphic symbol");
    assert_ne!(wsym, msym, "WITNESS_FN_DOMAIN ({WITNESS_FN_DOMAIN}) must never collide with monomorphic FN_DOMAIN");

    // Rule 21 incremental cache hit & ReadKind::PolyBodyText invalidation:
    // Run 1: witness-generic `score` compiles 1× witness body + 2 trampolines into `inc_store`.
    // Run 2 (identical source): warm cache hits EVERY record (`made == 0`, zero recompiles).
    // Run 3 (edit `score` to add `const { type_name::<T>() }`): invalidates cached trampolines
    //        via `ReadKind::PolyBodyText` and compiles 2 concrete `score` instances (0 witness bodies).
    const INC_V1: &str = r#"#![feature(no_core, lang_items, intrinsics)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

#[rustc_intrinsic]
const fn type_name<T: ?Sized>() -> &'static str;

trait Measurable { fn measure(&self) -> u64; }
struct A(u64);
struct B(u64);
impl Measurable for A { fn measure(&self) -> u64 { self.0 + 1 } }
impl Measurable for B { fn measure(&self) -> u64 { self.0 + 2 } }

#[inline(never)]
fn score<T: Measurable>(x: &T) -> u64 {
    x.measure() + 10
}

#[no_mangle]
pub fn main() -> u64 {
    let a = A(1);
    let b = B(2);
    score(&a) + score(&b)
}
"#;
    const INC_V2: &str = r#"#![feature(no_core, lang_items, intrinsics)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

#[rustc_intrinsic]
const fn type_name<T: ?Sized>() -> &'static str;

trait Measurable { fn measure(&self) -> u64; }
struct A(u64);
struct B(u64);
impl Measurable for A { fn measure(&self) -> u64 { self.0 + 1 } }
impl Measurable for B { fn measure(&self) -> u64 { self.0 + 2 } }

#[inline(never)]
fn score<T: Measurable>(x: &T) -> u64 {
    let _ = const { type_name::<T>() };
    x.measure() + 10
}

#[no_mangle]
pub fn main() -> u64 {
    let a = A(1);
    let b = B(2);
    score(&a) + score(&b)
}
"#;

    let mut inc_store = MemoryStore::new_in(alloc());
    let f_v1 = fixture(INC_V1);
    let ids_v1 = ids_of(&f_v1);
    let score_v1 = fn_named(&f_v1, "score");
    let mut maker_v1 = Maker::new(reader(&f_v1), Some(ids_v1.entry), &b, alloc());
    let (walk_v1, counts_v1) = must_ok(walk_records(ids_v1.entry, &ids_v1, &mut inc_store, &b, &producer(), &mut maker_v1, alloc()),
        "INC_V1 witness walk");
    assert_eq!(maker_v1.poly_stats().unique_witness_bodies, 1);
    assert_eq!(walk_has_witness_body_for(&walk_v1, score_v1), 1);
    assert!(counts_v1.made > 0);

    // Warm run: identical fixture + same store -> 0 made, 0 checked!
    let mut maker_warm = Maker::new(reader(&f_v1), Some(ids_v1.entry), &b, alloc());
    let (walk_warm, counts_warm) = must_ok(walk_records(ids_v1.entry, &ids_v1, &mut inc_store, &b, &producer(), &mut maker_warm, alloc()),
        "INC_V1 warm cache hit");
    assert_eq!(counts_warm.made, 0, "warm cache run must make 0 records, got {counts_warm:?}");
    assert_eq!(walk_has_witness_body_for(&walk_warm, score_v1), 1);

    // Semantic edit adding `type_name::<T>()`: MUST invalidate and compile 2 concrete `score` bodies!
    let f_v2 = fixture(INC_V2);
    let ids_v2 = ids_of(&f_v2);
    let score_v2 = fn_named(&f_v2, "score");
    let mut maker_v2 = Maker::new(reader(&f_v2), Some(ids_v2.entry), &b, alloc());
    let (walk_v2, _counts_v2) = must_ok(walk_records(ids_v2.entry, &ids_v2, &mut inc_store, &b, &producer(), &mut maker_v2, alloc()),
        "INC_V2 post-edit walk");
    assert_eq!(
        walk_has_witness_body_for(&walk_v2, score_v2),
        0,
        "adding type_name::<T>() must invalidate cached witness trampolines via ReadKind::PolyBodyText"
    );
    assert_eq!(walk_concrete_rows_for(&walk_v2, score_v2).len(), 2);
}

/// Phase 3 Test 2 (Rule 23 Causal + Native ARM64 By-Value Witness Generics + Exact Drop Counts):
/// By-value generic `fn swap_and_score<T: Measurable>(mut a: T, mut b: T) -> u64` called cold with
/// **4 different-sized concrete types** (`ZST`, `u8`, `[u64; 3]`, `DropTracker` with custom `Drop`)
/// compiles **1×** witness body (`unique_witness_bodies == 1`, NOT 4!) + 4 cold trampolines,
/// executes natively on Apple Silicon ARM64 returning exact swapped scores AND exact Rust `Drop`
/// counts (`drops == 2`: zero double-drop on moved-out `tmp`, zero leaked drops, null `drop_in_place`
/// skipped for `!needs_drop` types, zero memcpy/alloca for ZST!).
#[test]
fn phase3_by_value_four_sizes_and_drop_share_one_witness_body_natively() {
    const SRC: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_in_place"]
pub unsafe fn drop_in_place<T: ?Sized>(_: *mut T) {}

trait Measurable {
    fn measure(&self) -> u64;
}

struct Zst;

impl Measurable for Zst {
    fn measure(&self) -> u64 { 7 }
}

impl Measurable for u8 {
    fn measure(&self) -> u64 { (*self as u64) + 1 }
}

impl Measurable for [u64; 3] {
    fn measure(&self) -> u64 {
        let [x, y, z] = *self;
        x + y * 2 + z * 3
    }
}

struct DropTracker {
    val: u64,
    drops: *mut u64,
}

impl Drop for DropTracker {
    fn drop(&mut self) {
        unsafe {
            *self.drops = *self.drops + 1;
        }
    }
}

impl Measurable for DropTracker {
    fn measure(&self) -> u64 { self.val + 100 }
}

#[inline(never)]
fn swap_and_score<T: Measurable>(mut a: T, mut b: T) -> u64 {
    let tmp = a;
    a = b;
    b = tmp;
    a.measure() + b.measure() * 10
}

#[no_mangle]
pub fn main() -> u64 {
    let mut drop_count: u64 = 0;
    // ZST: a'=Zst(7), b'=Zst(7) -> 7 + 70 = 77
    let s_zst = swap_and_score(Zst, Zst);
    // u8: a=3 -> b'=3 (measure=4), b=5 -> a'=5 (measure=6) -> 6 + 4*10 = 46
    let s_u8 = swap_and_score(3u8, 5u8);
    // [u64; 3]: a=[1,2,3] (measure=1+4+9=14) -> b', b=[4,5,6] (measure=4+10+18=32) -> a'
    // -> 32 + 14*10 = 172
    let s_arr = swap_and_score([1u64, 2, 3], [4u64, 5, 6]);
    // DropTracker: a=10 (measure=110) -> b', b=20 (measure=120) -> a'
    // -> 120 + 110*10 = 1220, AND drop_count MUST be exactly 2!
    let dp = &mut drop_count as *mut u64;
    let s_drop = swap_and_score(
        DropTracker { val: 10, drops: dp },
        DropTracker { val: 20, drops: dp },
    );
    // Encode `(s_zst + s_u8 + s_arr + s_drop) + drop_count * 1_000_000` so both exact score
    // and exact Drop count are verified atomically on hardware!
    (s_zst + s_u8 + s_arr + s_drop) + drop_count * 1_000_000
}
"#;

    let f = fixture(SRC);
    let ids = ids_of(&f);
    let swap_key = fn_named(&f, "swap_and_score");
    let b = builder_fast();
    let mut store = MemoryStore::new_in(alloc());
    let mut maker = Maker::new(reader(&f), Some(ids.entry), &b, alloc());
    let (walk, _counts): (Walk<'_>, Counts) =
        must_ok(walk_records(ids.entry, &ids, &mut store, &b, &producer(), &mut maker, alloc()),
            "walk_records must compile Phase 3 by-value witness generics");

    let stats = maker.poly_stats();
    assert_eq!(
        stats.unique_witness_bodies, 1,
        "4 different-sized by-value concrete types (Zst, u8, [u64; 3], DropTracker) MUST share exactly 1 compiled witness body, got {stats:?}"
    );
    assert_eq!(
        stats.witness_trampolines, 4,
        "4 cold by-value concrete callers MUST emit 4 cold witness trampolines, got {stats:?}"
    );
    assert_eq!(
        walk_has_witness_body_for(&walk, swap_key),
        1,
        "Walk must contain exactly 1 WITNESS_BODY_ITEM row for `swap_and_score`"
    );
    assert_eq!(
        walk_concrete_rows_for(&walk, swap_key).len(),
        4,
        "Walk must declare 4 concrete trampoline slots for `swap_and_score`"
    );

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        use blaze_launch_rt::run_mode::Memory as _;
        let placed = native_harness::place_walk_natively(&walk, &store, false);
        let entry_thunk = placed.mem.thunk(blaze_run::SlotId(0));
        // SAFETY: `main` is `fn() -> u64` placed in `NativeMemory` on Apple Silicon ARM64.
        let main_fn: extern "C" fn() -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(entry_thunk), "thunk address")) };
        let got = main_fn();
        let expected_score: u64 = 77 + 46 + 172 + 1220; // = 1515
        let expected_drops: u64 = 2;
        assert_eq!(
            got % 1_000_000,
            expected_score,
            "native ARM64 by-value witness swap_and_score score mismatch (raw={got})"
        );
        assert_eq!(
            got / 1_000_000,
            expected_drops,
            "native ARM64 DropTracker drop count mismatch: expected exactly 2 drops (no double-drop, no leak), got {}",
            got / 1_000_000
        );
    }
}

/// Phase 3 Test 3 (Rule 23 Causal + Native ARM64 Hot JIT Tier-Up + Proactive `BPG1` PGO for By-Value Generics):
/// Calls by-value `swap_and_score::<u8>` hot (`>= 64` times — 100 calls) natively through `RunMode`
/// + `ObserveKind::Count` + `NativeMemory`, while `swap_and_score::<[u64; 3]>` and
/// `swap_and_score::<DropTracker>` stay cold:
/// - Asserts `poll_hot_counters()` fires `TierUpUp::Request` for hot `swap_and_score::<u8>` only.
/// - Specializes `swap_and_score::<u8>` into true monomorphic `EmitProfile::Opt` LIR with ZERO
///   `WITNESS_BODY_ITEM`, ZERO `Op::CallIndirect`, ZERO `Op::DynAlloca`.
/// - Promotes via `RunMode::promote()`: asserts `promoted_count() >= 1`, `TierState::Opt` for hot
///   `u8`, `TierState::Cold` for cold types, and exact native execution results + Drop counts!
/// - Proves proactive `BPG1` PGO specialization on cold `swap_and_score::<DropTracker>` too.
#[test]
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
fn phase3_by_value_hot_jit_tier_up_and_bpg1_pgo_specialize_monomorphic_opt_natively() {
    use blaze_launch::Slot;
    use blaze_launch::wire::tier_up::TIER_UP_CALL_THRESHOLD;
    use blaze_launch_rt::run_mode::{Memory as _, TierState};
    use blaze_lir::Op;

    const SRC: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_in_place"]
pub unsafe fn drop_in_place<T: ?Sized>(_: *mut T) {}

trait Measurable {
    fn measure(&self) -> u64;
}

impl Measurable for u8 {
    fn measure(&self) -> u64 { (*self as u64) + 1 }
}

impl Measurable for [u64; 3] {
    fn measure(&self) -> u64 {
        let [x, y, z] = *self;
        x + y * 2 + z * 3
    }
}

#[repr(C)]
struct DropTracker {
    val: u64,
    drops: *mut u64,
}

impl Drop for DropTracker {
    fn drop(&mut self) {
        unsafe {
            *self.drops = *self.drops + 1;
        }
    }
}

impl Measurable for DropTracker {
    fn measure(&self) -> u64 { self.val + 100 }
}

#[inline(never)]
fn swap_and_score<T: Measurable>(mut a: T, mut b: T) -> u64 {
    let tmp = a;
    a = b;
    b = tmp;
    a.measure() + b.measure() * 10
}

#[no_mangle]
pub fn main() -> u64 {
    let mut drops: u64 = 0;
    let dp = &mut drops as *mut u64;
    swap_and_score(2u8, 4u8)
        + swap_and_score([1u64, 2, 3], [4u64, 5, 6])
        + swap_and_score(DropTracker { val: 7, drops: dp }, DropTracker { val: 9, drops: dp })
        + drops
}
"#;

    let f = fixture(SRC);
    let ids = ids_of(&f);
    let swap_key = fn_named(&f, "swap_and_score");
    let b = builder_fast();
    let mut store = MemoryStore::new_in(alloc());
    let mut maker_t0 = Maker::new(reader(&f), Some(ids.entry), &b, alloc());
    let (walk, _counts) = must_ok(walk_records(ids.entry, &ids, &mut store, &b, &producer(), &mut maker_t0, alloc()),
        "Phase 3 Tier-0 by-value witness walk");
    assert_eq!(maker_t0.poly_stats().unique_witness_bodies, 1);
    assert_eq!(maker_t0.poly_stats().witness_trampolines, 3);

    let witness_row = must_some((0..walk.len())
        .find(|&r| {
            let name = walk.name(r);
            name.starts_with(&blaze_build::WITNESS_BODY_ITEM.0.to_le_bytes())
        }),
        "witness body row");
    let witness_sym = walk.symbol(witness_row);

    let mut placed = native_harness::place_walk_natively(&walk, &store, true);

    // Identify concrete trampoline rows (`u8`, `[u64; 3]`, `DropTracker`) by inspecting each row's
    // encoded canonical name bytes (or via concrete type layout: u8 takes `(u8, u8)`, others take
    // `(ptr, ptr)`). Locate the `u8` row by checking `PNode::Uint(U8)` tag via a dedicated wrapper,
    // or simpler: identify by inspecting `walk.name(row)` against the entry's built LIR signature!
    let concrete_rows = walk_concrete_rows_for(&walk, swap_key);
    assert_eq!(concrete_rows.len(), 3);

    // Build concrete LIR signatures via `Maker::build_lir_with_reach_in` or inspect encoded `CodeRecord`
    // / trampoline signatures to distinguish `u8` (2 scalar args), `[u64; 3]` (2 ptr args), and `DropTracker`.
    #[repr(C)]
    struct HostDropTracker {
        val: u64,
        drops: *mut u64,
    }

    let shared_alloc = blaze_own::testing::heap().shared();
    let mut maker_t1: Maker<'_, FixtureGrant, _> = Maker::of_start(
        reader(&f),
        Some(ids.entry),
        MakerStart::ByRule,
        SecondCheck,
        &b,
        None,
        alloc(),
    );

    let mut row_u8 = None;
    let mut row_arr = None;
    let mut row_drop = None;
    for &row in &concrete_rows {
        let built = must_ok(maker_t1
            .build_lir_with_reach_in(&FixtureGrant, swap_key, walk.name(row), None, shared_alloc),
            "inspect concrete signature");
        let sig = built.func.view().sig(blaze_lir::func::SigId(built.func.view().head.sig));
        assert_eq!(sig.params.len(), 2);
        let param_ty = sig.params[0].ty;
        assert!(param_ty == sig.params[1].ty);
        assert_eq!(sig.rets.len(), 1);
        assert!(sig.rets[0].ty == blaze_lir::Ty::I64.0);
        if param_ty == blaze_lir::Ty::I8.0 {
            row_u8 = Some((row, built));
        } else {
            // Probe whether this `(ptr, ptr) -> u64` row is `DropTracker` (increments drop count)
            // or `[u64; 3]` (does not touch `drops` pointer).
            let slot = placed.sym_to_slot[&walk.symbol(row).0];
            let thunk = placed.mem.thunk(slot);
            let mut drops: u64 = 0;
            assert_eq!(param_ty, blaze_lir::Ty::PTR.0);
            #[repr(C)]
            struct ProbeBuf(HostDropTracker, u64);
            let counter = &mut drops as *mut u64;
            let mut pa = ProbeBuf(HostDropTracker { val: 10, drops: counter }, 3);
            let mut pb = ProbeBuf(HostDropTracker { val: 20, drops: counter }, 6);
            // SAFETY: the live thunk takes two pointers and returns u64. Each disjoint
            // buffer starts with a C-layout tracker and spans three initialized ARM64 words.
            // Both trackers use copies of one pointer to the live, serially updated counter.
            let f_ptr: extern "C" fn(*mut ProbeBuf, *mut ProbeBuf) -> u64 =
                unsafe { core::mem::transmute(must_ok(usize::try_from(thunk), "thunk address")) };
            let _ = f_ptr(&mut pa as *mut ProbeBuf, &mut pb as *mut ProbeBuf);
            if drops == 2 {
                row_drop = Some((row, built));
            } else {
                assert_eq!(drops, 0, "the array specialization cannot drop a tracker");
                row_arr = Some((row, built));
            }
        }
    }

    let (row_u8, built_u8) = must_some(row_u8, "row u8");
    let (row_arr, _built_arr) = must_some(row_arr, "row [u64; 3]");
    let (row_drop, built_drop) = must_some(row_drop, "row DropTracker");
    let slot_u8 = placed.sym_to_slot[&walk.symbol(row_u8).0];
    let slot_arr = placed.sym_to_slot[&walk.symbol(row_arr).0];
    let slot_drop = placed.sym_to_slot[&walk.symbol(row_drop).0];

    // SAFETY: the live scalar row has two I8 arguments and one I64 result.
    let fn_u8: extern "C" fn(u8, u8) -> u64 =
        unsafe { core::mem::transmute(must_ok(usize::try_from(placed.mem.thunk(slot_u8)), "thunk address")) };
    // SAFETY: the non-dropping pointer row takes two live three-word arrays.
    let fn_arr: extern "C" fn(*mut [u64; 3], *mut [u64; 3]) -> u64 =
        unsafe { core::mem::transmute(must_ok(usize::try_from(placed.mem.thunk(slot_arr)), "thunk address")) };
    // SAFETY: the dropping pointer row takes two C-layout trackers with a live counter.
    let fn_drop: extern "C" fn(*mut HostDropTracker, *mut HostDropTracker) -> u64 =
        unsafe { core::mem::transmute(must_ok(usize::try_from(placed.mem.thunk(slot_drop)), "thunk address")) };

    // Call `swap_and_score::<u8>` hot (>= 64 calls: 100 calls) on its cold trampoline!
    assert!(100 >= TIER_UP_CALL_THRESHOLD);
    for i in 0..100u8 {
        let a = i;
        let bv = i.wrapping_add(3);
        let want = (u64::from(bv) + 1) + (u64::from(a) + 1) * 10;
        assert_eq!(fn_u8(a, bv), want, "cold trampoline swap_and_score::<u8>({a}, {bv}) mismatch");
    }

    let queued = must_ok(placed.mode.poll_hot_counters(&mut placed.mem), "poll_hot_counters");
    assert!(queued >= 1, "hot swap_and_score::<u8> must cross TIER_UP_CALL_THRESHOLD");
    let reqs = native_harness::drain_tier_up_requests(&mut placed.mode);
    assert!(
        reqs.iter().any(|&(s, sym)| s == Slot(slot_u8.0) && sym == walk.symbol(row_u8).0),
        "TierUpUp::Request must fire for hot swap_and_score::<u8>, got {reqs:?}"
    );
    assert!(
        !reqs.iter().any(|&(s, _)| s == Slot(slot_arr.0)),
        "cold swap_and_score::<[u64; 3]> must NOT trigger TierUpUp::Request"
    );
    assert_eq!(placed.mode.tier_state(slot_u8), TierState::Queued);
    assert_eq!(placed.mode.tier_state(slot_arr), TierState::Cold);

    // Assert Tier-1 monomorphic LIR for `swap_and_score::<u8>` has ZERO witness body, ZERO
    // indirect calls, AND ZERO `Op::DynAlloca`!
    assert!(
        !built_u8.funcs.iter().any(|c| matches!(c, BuiltCallee::Symbol(s) if *s == witness_sym)),
        "Tier-1 specialized swap_and_score::<u8> MUST NOT call 1× witness body"
    );
    assert!(
        !built_u8
            .func
            .view()
            .ops
            .iter()
            .any(|&op| op == Op::CallIndirect.to_byte() || op == Op::DynAlloca.to_byte()),
        "Tier-1 specialized swap_and_score::<u8> MUST devirtualize indirect call and eliminate Op::DynAlloca"
    );

    let opt_bytes_u8 = native_harness::compile_specialized_opt_record(&built_u8);
    native_harness::promote_slot(&mut placed, Slot(slot_u8.0), walk.symbol(row_u8).0, opt_bytes_u8, 950);

    let promoted = placed.mode.promoted_count();
    assert!(promoted >= 1, "expected promoted_count() >= 1, got {promoted}");
    assert_eq!(placed.mode.tier_state(slot_u8), TierState::Opt, "hot u8 must be promoted to Opt");
    assert_eq!(placed.mode.tier_state(slot_arr), TierState::Cold, "cold [u64; 3] must stay on trampoline");

    // Verify promoted `swap_and_score::<u8>` and cold `swap_and_score::<[u64; 3]>` natively!
    assert_eq!(fn_u8(10, 25), (25 + 1) + (10 + 1) * 10);
    let mut arr_a = [1u64, 2, 3];
    let mut arr_b = [4u64, 5, 6];
    assert_eq!(fn_arr(&mut arr_a, &mut arr_b), 32 + 14 * 10);

    // Proactive `BPG1` PGO promotion directly on cold `swap_and_score::<DropTracker>`:
    assert_eq!(placed.mode.tier_state(slot_drop), TierState::Cold);
    let opt_bytes_drop = native_harness::compile_specialized_opt_record(&built_drop);
    native_harness::promote_slot(&mut placed, Slot(slot_drop.0), walk.symbol(row_drop).0, opt_bytes_drop, 951);
    assert_eq!(placed.mode.promoted_count(), promoted + 1);
    assert_eq!(placed.mode.tier_state(slot_drop), TierState::Opt);
    let mut drops_after: u64 = 0;
    let counter = &mut drops_after as *mut u64;
    let mut d1 = HostDropTracker { val: 30, drops: counter };
    let mut d2 = HostDropTracker { val: 40, drops: counter };
    assert_eq!(fn_drop(&mut d1, &mut d2), (40 + 100) + (30 + 100) * 10);
    assert_eq!(drops_after, 2, "promoted monomorphic DropTracker must invoke Drop exactly twice");
}

// Collection fixtures deliberately vary payload size and alignment, including two distinct
// destructors. Raw backing pointers let the Vec tests exercise erasure without an allocator.
const COLLECTION_WITNESS_HEAD: &str = r#"#![feature(no_core, lang_items, intrinsics)]
#![no_core]
#![no_main]

#[lang = "sized"]
trait Sized {}
#[lang = "copy"]
trait Copy {}
#[lang = "drop"]
trait Drop { fn drop(&mut self); }
#[lang = "drop_in_place"]
pub unsafe fn drop_in_place<T: ?Sized>(_: *mut T) {}

#[rustc_intrinsic]
#[rustc_nounwind]
pub const fn size_of<T>() -> usize;
#[rustc_intrinsic]
#[rustc_nounwind]
pub const fn align_of<T>() -> usize;

trait Measurable { fn measure(&self) -> u64; }
struct Zst;
impl Measurable for Zst {
    fn measure(&self) -> u64 { 7 }
}
impl Measurable for u8 {
    fn measure(&self) -> u64 { (*self as u64) + 1 }
}
impl Measurable for [u64; 3] {
    fn measure(&self) -> u64 {
        let [x, y, z] = *self;
        x + y * 2 + z * 3
    }
}
struct DropSmall { val: u64, drops: *mut u64 }
impl Drop for DropSmall {
    fn drop(&mut self) { unsafe { *self.drops = *self.drops + 1; } }
}
impl Measurable for DropSmall {
    fn measure(&self) -> u64 { self.val + 100 }
}
struct DropWide { val: [u64; 3], drops: *mut u64 }
impl Drop for DropWide {
    fn drop(&mut self) { unsafe { *self.drops = *self.drops + 1; } }
}
impl Measurable for DropWide {
    fn measure(&self) -> u64 {
        let [x, y, z] = self.val;
        x + y * 2 + z * 3 + 1000
    }
}
enum Option<T> { None, Some(T) }
enum Result<T, E> { Ok(T), Err(E) }
"#;

fn assert_collection_witness_program(
    body: &str,
    owners: &[(&str, usize, usize)],
    expected_score: u64,
    expected_drops: u64,
) {
    let src = format!("{COLLECTION_WITNESS_HEAD}\n{body}");
    let f = fixture(&src);
    let ids = ids_of(&f);
    let b = builder_fast();
    let mut store = MemoryStore::new_in(alloc());
    let mut maker = Maker::new(reader(&f), Some(ids.entry), &b, alloc());
    let (walk, _counts): (Walk<'_>, Counts) =
        must_ok(walk_records(ids.entry, &ids, &mut store, &b, &producer(), &mut maker, alloc()),
            "walk_records must compile collection witness regression");
    let stats = maker.poly_stats();
    let expected_bodies: usize = owners.iter().map(|(_, bodies, _)| *bodies).sum();
    let expected_trampolines: usize = owners
        .iter()
        .filter(|(_, bodies, _)| *bodies != 0)
        .map(|(_, _, rows)| *rows)
        .sum();
    assert_eq!(must_ok(usize::try_from(stats.unique_witness_bodies), "witness count"), expected_bodies, "collection witness bodies: {stats:?}");
    assert_eq!(must_ok(usize::try_from(stats.witness_trampolines), "witness count"), expected_trampolines, "collection witness trampolines: {stats:?}");
    for &(name, bodies, rows) in owners {
        let owner = fn_named(&f, name);
        assert_eq!(walk_has_witness_body_for(&walk, owner), bodies, "witness bodies for `{name}`");
        assert_eq!(walk_concrete_rows_for(&walk, owner).len(), rows, "concrete slots for `{name}`");
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        use blaze_launch_rt::run_mode::Memory as _;
        let placed = native_harness::place_walk_natively(&walk, &store, false);
        let thunk = placed.mem.thunk(blaze_run::SlotId(0));
        // SAFETY: this fixture's `main` is `fn() -> u64`, placed in native ARM64 memory.
        let main_fn: extern "C" fn() -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(thunk), "thunk address")) };
        let got = main_fn();
        assert_eq!(got % 1_000_000, expected_score, "native collection score/layout mismatch (raw={got})");
        assert_eq!(got / 1_000_000, expected_drops, "native collection drop count mismatch (raw={got})");
    }
    #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
    let _ = (expected_score, expected_drops);
}

/// Pointer-backed ADTs share by structure, including an arbitrarily named nested buffer.
/// Native field reads check their layout; borrowing must leave both backing destructors to main.
#[test]
fn pointer_backed_vec_and_myvec_share_witness_bodies_natively() {
    assert_collection_witness_program(
        r#"
#[repr(C)]
struct Vec<T> { ptr: *const T, len: u64, cap: u64 }
#[repr(C)]
struct RawBuf<T> { cap: u64, ptr: *const T }
#[repr(C)]
struct MyVec<T> { len: u64, buf: RawBuf<T> }

#[inline(never)]
fn score_vec<T: Measurable>(x: &Vec<T>) -> u64 {
    let score = unsafe { (&*x.ptr).measure() };
    score + x.len * 10 + x.cap * 100
}
#[inline(never)]
fn score_myvec<T: Measurable>(x: &MyVec<T>) -> u64 {
    let score = unsafe { (&*x.buf.ptr).measure() };
    score + x.len * 10 + x.buf.cap * 100
}

#[no_mangle]
pub fn main() -> u64 {
    if size_of::<Vec<u8>>() != 24 || size_of::<Vec<[u64; 3]>>() != 24
        || size_of::<MyVec<DropSmall>>() != 24 || size_of::<MyVec<DropWide>>() != 24
        || align_of::<Vec<u8>>() != 8 || align_of::<MyVec<DropWide>>() != 8 {
        return 900001;
    }
    let mut small_drops = 0u64;
    let mut wide_drops = 0u64;
    let score;
    {
        let bytes = [3u8, 8, 9];
        let wides = [[1u64, 2, 3], [4u64, 5, 6]];
        let byte_ptr = &bytes as *const [u8; 3] as *const u8;
        let wide_ptr = &wides as *const [[u64; 3]; 2] as *const [u64; 3];
        let small = DropSmall { val: 7, drops: &mut small_drops as *mut u64 };
        let big = DropWide { val: [4u64, 5, 6], drops: &mut wide_drops as *mut u64 };
        score = score_vec(&Vec { ptr: byte_ptr, len: 2, cap: 3 })
            + score_vec(&Vec { ptr: wide_ptr, len: 1, cap: 2 })
            + score_vec(&Vec { ptr: &small, len: 1, cap: 1 })
            + score_vec(&Vec { ptr: &big, len: 1, cap: 1 })
            + score_myvec(&MyVec { len: 1, buf: RawBuf { cap: 3, ptr: byte_ptr } })
            + score_myvec(&MyVec { len: 2, buf: RawBuf { cap: 2, ptr: wide_ptr } })
            + score_myvec(&MyVec { len: 1, buf: RawBuf { cap: 1, ptr: &small } })
            + score_myvec(&MyVec { len: 1, buf: RawBuf { cap: 1, ptr: &big } });
        if small_drops != 0 || wide_drops != 0 { return 900002; }
    }
    if small_drops != 1 || wide_drops != 1 { return 900003; }
    score + (small_drops + wide_drops) * 1_000_000
}
"#,
        &[("score_vec", 1, 4), ("score_myvec", 1, 4)],
        (324 + 224 + 217 + 1142) + (314 + 234 + 217 + 1142),
        2,
    );
}

/// Owned Option covers both tags at five payload layouts, including a ZST and custom drop glue.
#[test]
fn owned_option_five_layouts_and_drop_share_one_witness_body_natively() {
    assert_collection_witness_program(
        r#"
#[inline(never)]
fn score_option<T: Measurable>(x: Option<T>) -> u64 {
    match x { Option::Some(value) => value.measure() + 100, Option::None => 17 }
}

#[no_mangle]
pub fn main() -> u64 {
    if size_of::<Option<Zst>>() != 1 || size_of::<Option<u8>>() != 2
        || size_of::<Option<[u64; 3]>>() != 32 || size_of::<Option<DropSmall>>() != 24
        || size_of::<Option<DropWide>>() != 40 || align_of::<Option<u8>>() != 1
        || align_of::<Option<DropWide>>() != 8 { return 900011; }
    let mut small_drops = 0u64;
    let mut wide_drops = 0u64;
    let score = score_option(Option::Some(Zst))
        + score_option(Option::Some(3u8))
        + score_option(Option::Some([1u64, 2, 3]))
        + score_option(Option::Some(DropSmall { val: 7, drops: &mut small_drops as *mut u64 }))
        + score_option(Option::Some(DropWide { val: [4u64, 5, 6], drops: &mut wide_drops as *mut u64 }))
        + score_option::<Zst>(Option::None)
        + score_option::<u8>(Option::None)
        + score_option::<[u64; 3]>(Option::None)
        + score_option::<DropSmall>(Option::None)
        + score_option::<DropWide>(Option::None);
    if small_drops != 1 || wide_drops != 1 { return 900012; }
    score + (small_drops + wide_drops) * 1_000_000
}
"#,
        &[("score_option", 1, 5)],
        107 + 104 + 114 + 207 + 1132 + 5 * 17,
        2,
    );
}

/// Owned Result erases both payload parameters, preserving which arm owns each destructor.
#[test]
fn owned_result_both_variants_and_drop_share_one_witness_body_natively() {
    assert_collection_witness_program(
        r#"
#[inline(never)]
fn score_result<T: Measurable, E: Measurable>(x: Result<T, E>) -> u64 {
    match x { Result::Ok(value) => value.measure() + 100, Result::Err(error) => error.measure() + 200 }
}

#[no_mangle]
pub fn main() -> u64 {
    if size_of::<Result<u8, [u64; 3]>>() != 32 || size_of::<Result<[u64; 3], u8>>() != 32
        || size_of::<Result<DropSmall, DropWide>>() != 40
        || size_of::<Result<DropWide, DropSmall>>() != 40
        || align_of::<Result<u8, [u64; 3]>>() != 8
        || align_of::<Result<DropWide, DropSmall>>() != 8 { return 900021; }
    let mut small_drops = 0u64;
    let mut wide_drops = 0u64;
    let score = score_result::<u8, [u64; 3]>(Result::Ok(3u8))
        + score_result::<u8, [u64; 3]>(Result::Err([1u64, 2, 3]))
        + score_result::<[u64; 3], u8>(Result::Ok([1u64, 2, 3]))
        + score_result::<[u64; 3], u8>(Result::Err(3u8))
        + score_result::<DropSmall, DropWide>(Result::Ok(DropSmall { val: 7, drops: &mut small_drops as *mut u64 }))
        + score_result::<DropSmall, DropWide>(Result::Err(DropWide { val: [4u64, 5, 6], drops: &mut wide_drops as *mut u64 }))
        + score_result::<DropWide, DropSmall>(Result::Ok(DropWide { val: [4u64, 5, 6], drops: &mut wide_drops as *mut u64 }))
        + score_result::<DropWide, DropSmall>(Result::Err(DropSmall { val: 7, drops: &mut small_drops as *mut u64 }));
    if small_drops != 2 || wide_drops != 2 { return 900022; }
    score + (small_drops + wide_drops) * 1_000_000
}
"#,
        &[("score_result", 1, 4)],
        104 + 214 + 114 + 204 + 207 + 1232 + 1132 + 307,
        4,
    );
}

/// Negative control: borrowed Result payload offsets still require concrete bodies.
/// All payloads remain live after calls and drop only when the caller's scope ends.
#[test]
fn borrowed_result_keeps_concrete_bodies_and_caller_drops_natively() {
    assert_collection_witness_program(
        r#"
#[inline(never)]
fn score_borrowed_result<T: Measurable, E: Measurable>(x: &Result<T, E>) -> u64 {
    match x { Result::Ok(value) => value.measure() + 100, Result::Err(error) => error.measure() + 200 }
}

#[no_mangle]
pub fn main() -> u64 {
    if size_of::<Result<u8, [u64; 3]>>() != 32 || size_of::<Result<DropSmall, DropWide>>() != 40
        || align_of::<Result<u8, [u64; 3]>>() != 8
        || align_of::<Result<DropSmall, DropWide>>() != 8 { return 900031; }
    let mut small_drops = 0u64;
    let mut wide_drops = 0u64;
    let score;
    {
        let small_ptr = &mut small_drops as *mut u64;
        let wide_ptr = &mut wide_drops as *mut u64;
        let small_ok = Result::Ok(DropSmall { val: 7, drops: small_ptr });
        let wide_err = Result::Err(DropWide { val: [4u64, 5, 6], drops: wide_ptr });
        let wide_ok = Result::Ok(DropWide { val: [4u64, 5, 6], drops: wide_ptr });
        let small_err = Result::Err(DropSmall { val: 7, drops: small_ptr });
        score = score_borrowed_result::<u8, [u64; 3]>(&Result::Ok(3u8))
            + score_borrowed_result::<u8, [u64; 3]>(&Result::Err([1u64, 2, 3]))
            + score_borrowed_result::<[u64; 3], u8>(&Result::Ok([1u64, 2, 3]))
            + score_borrowed_result::<[u64; 3], u8>(&Result::Err(3u8))
            + score_borrowed_result::<DropSmall, DropWide>(&small_ok)
            + score_borrowed_result::<DropSmall, DropWide>(&wide_err)
            + score_borrowed_result::<DropWide, DropSmall>(&wide_ok)
            + score_borrowed_result::<DropWide, DropSmall>(&small_err);
        if small_drops != 0 || wide_drops != 0 { return 900032; }
    }
    if small_drops != 2 || wide_drops != 2 { return 900033; }
    score + (small_drops + wide_drops) * 1_000_000
}
"#,
        &[("score_borrowed_result", 0, 4)],
        104 + 214 + 114 + 204 + 207 + 1232 + 1132 + 307,
        4,
    );
}

/// Swift VWT extra-inhabitant ABI proof: niched `Option<&u64>` (8B null niche), `Option<bool>`
/// (1B tag=2 niche), `Option<u64>` (16B Pass::Words), `Option<Align16>` (32B align 16), and
/// `Option<DropSmall>` (24B + Drop) all share ONE witness body for borrowed `&Option<T>` (ZERO
/// marshaling!) AND ONE witness body for constructing/returning owned `Option<T> -> Option<T>`,
/// plus pointer-stride iteration over `Vec<T>` using runtime `witness.size` and mixed/returning
/// `Result<T, E>`!
#[test]
fn swift_vwt_niched_option_zero_marshaling_vec_stride_and_result_return_natively() {
    assert_collection_witness_program(
        r#"
#[rustc_intrinsic]
#[rustc_nounwind]
pub unsafe fn offset<Ptr, Delta>(dst: Ptr, offset: Delta) -> Ptr;

#[repr(align(16))]
struct Align16 { a: u64, b: u64 }
impl Measurable for Align16 {
    fn measure(&self) -> u64 { self.a + self.b * 2 }
}

impl Measurable for bool {
    fn measure(&self) -> u64 { if *self { 11 } else { 5 } }
}

impl Measurable for u64 {
    fn measure(&self) -> u64 { *self + 3 }
}

impl<'a> Measurable for &'a u64 {
    fn measure(&self) -> u64 { **self + 50 }
}

#[repr(C)]
struct Vec<T> { ptr: *const T, len: usize, cap: usize }

#[repr(C)]
struct TwoDrops(DropSmall, DropSmall);

#[inline(never)]
fn sum_vec_stride<T: Measurable>(v: &Vec<T>) -> u64 {
    let mut acc = 0u64;
    if v.len > 0 {
        acc = acc + unsafe { (&*offset(v.ptr, 0isize)).measure() };
    }
    if v.len > 1 {
        acc = acc + unsafe { (&*offset(v.ptr, 1isize)).measure() };
    }
    if v.len > 2 {
        acc = acc + unsafe { (&*offset(v.ptr, 2isize)).measure() };
    }
    acc + (size_of::<T>() as u64) * 1000
}

#[inline(never)]
fn peek_option<T: Measurable>(x: &Option<T>) -> u64 {
    match x {
        Option::Some(v) => v.measure() + 10,
        Option::None => 7,
    }
}

#[inline(never)]
fn roundtrip_option<T: Measurable>(keep: bool, x: Option<T>) -> Option<T> {
    if keep {
        match x {
            Option::Some(v) => {
                let _ = v.measure();
                Option::Some(v)
            }
            Option::None => Option::None,
        }
    } else {
        // Drops `x` inside the witness body without moving payload out!
        Option::None
    }
}

#[inline(never)]
fn flip_result<T: Measurable, E: Measurable>(r: Result<T, E>) -> Result<E, T> {
    match r {
        Result::Ok(v) => {
            let _ = v.measure();
            Result::Err(v)
        }
        Result::Err(e) => {
            let _ = e.measure();
            Result::Ok(e)
        }
    }
}

#[no_mangle]
pub fn main() -> u64 {
    // Verify canonical Rust niche & over-aligned concrete layouts on the caller side:
    if size_of::<Option<&u64>>() != 8
        || size_of::<Option<bool>>() != 1
        || size_of::<Option<u64>>() != 16
        || size_of::<Option<Align16>>() != 32
        || align_of::<Option<Align16>>() != 16
    {
        return 900101;
    }

    let mut drops = 0u64;
    let dp = &mut drops as *mut u64;

    // 1. Vec<T> runtime-stride iteration across Zst, u8, Align16, DropSmall:
    let zsts = [Zst, Zst, Zst];
    let bytes = [2u8, 4, 6];
    let aligned = [Align16 { a: 1, b: 2 }, Align16 { a: 3, b: 4 }];
    let mut vec_score = 0u64;
    {
        let drop_pair = TwoDrops(
            DropSmall { val: 5, drops: dp },
            DropSmall { val: 9, drops: dp },
        );
        vec_score = sum_vec_stride(&Vec { ptr: &zsts as *const [Zst; 3] as *const Zst, len: 3, cap: 3 })
            + sum_vec_stride(&Vec { ptr: &bytes as *const [u8; 3] as *const u8, len: 3, cap: 3 })
            + sum_vec_stride(&Vec { ptr: &aligned as *const [Align16; 2] as *const Align16, len: 2, cap: 2 })
            + sum_vec_stride(&Vec { ptr: &drop_pair as *const TwoDrops as *const DropSmall, len: 2, cap: 2 });
        if drops != 0 { return 900102; }
    }
    if drops != 2 { return 900103; }

    // 2. Borrowed &Option<T> (ZERO marshaling!) across niched &u64, bool, Pass::Words u64, Align16, DropSmall:
    let target: u64 = 42;
    let opt_ref_some: Option<&u64> = Option::Some(&target);
    let opt_ref_none: Option<&u64> = Option::None;
    let opt_bool_t: Option<bool> = Option::Some(true);
    let opt_bool_f: Option<bool> = Option::Some(false);
    let opt_bool_n: Option<bool> = Option::None;
    let opt_u64_s: Option<u64> = Option::Some(20);
    let opt_u64_n: Option<u64> = Option::None;
    let opt_a16_s: Option<Align16> = Option::Some(Align16 { a: 2, b: 5 });
    let opt_a16_n: Option<Align16> = Option::None;
    let opt_drop = Option::Some(DropSmall { val: 12, drops: dp });
    let peek_score = peek_option(&opt_ref_some)
        + peek_option(&opt_ref_none)
        + peek_option(&opt_bool_t)
        + peek_option(&opt_bool_f)
        + peek_option(&opt_bool_n)
        + peek_option(&opt_u64_s)
        + peek_option(&opt_u64_n)
        + peek_option(&opt_a16_s)
        + peek_option(&opt_a16_n)
        + peek_option(&opt_drop);
    // `opt_drop` is still live (borrowed only):
    if drops != 2 { return 900104; }

    // 3. Owned Option<T> -> Option<T> (construct + return niched/Words/Align16/Drop + witness-body drop!):
    let rt_ref = roundtrip_option(true, Option::Some(&target));
    let rt_ref_n = roundtrip_option(false, Option::Some(&target));
    let rt_bool = roundtrip_option(true, Option::Some(true));
    let rt_bool_n = roundtrip_option(false, Option::Some(false));
    let rt_u64 = roundtrip_option(true, Option::Some(30u64));
    let rt_a16 = roundtrip_option(true, Option::Some(Align16 { a: 4, b: 6 }));
    // `keep = false` MUST drop `DropSmall` inside the witness body (drops: 2 -> 3):
    let rt_drop_dropped = roundtrip_option(false, Option::Some(DropSmall { val: 1, drops: dp }));
    if drops != 3 { return 900105; }
    // `keep = true` MUST move `DropSmall` out and return it (drops stays 3 until scope ends!):
    let rt_drop_kept = roundtrip_option(true, Option::Some(DropSmall { val: 15, drops: dp }));
    if drops != 3 { return 900106; }

    let rt_score = match rt_ref { Option::Some(r) => *r, Option::None => 999 }
        + match rt_ref_n { Option::Some(_) => 999, Option::None => 1 }
        + match rt_bool { Option::Some(b) => if b { 2 } else { 999 }, Option::None => 999 }
        + match rt_bool_n { Option::Some(_) => 999, Option::None => 3 }
        + match rt_u64 { Option::Some(v) => v, Option::None => 999 }
        + match rt_a16 { Option::Some(a) => a.a + a.b, Option::None => 999 }
        + match rt_drop_dropped { Option::Some(_) => 999, Option::None => 4 }
        + match rt_drop_kept { Option::Some(d) => d.val, Option::None => 999 };
    // `rt_drop_kept` was moved into `d` and dropped at the end of the match arm (drops: 3 -> 4)!
    if drops != 4 { return 900107; }

    // 4. Owned Result<T, E> -> Result<E, T> return conversion across Align16 / bool / DropSmall:
    let flipped1 = flip_result::<Align16, bool>(Result::Ok(Align16 { a: 5, b: 7 }));
    let flipped2 = flip_result::<bool, DropSmall>(Result::Err(DropSmall { val: 21, drops: dp }));
    if drops != 4 { return 900108; }
    let res_score = match flipped1 { Result::Err(a) => a.a + a.b, Result::Ok(_) => 999 }
        + match flipped2 { Result::Ok(d) => d.val, Result::Err(_) => 999 };
    // `flipped2`'s `DropSmall` dropped after match arm (drops: 4 -> 5), `opt_drop` drops on return!
    if drops != 5 { return 900109; }

    let total = vec_score + peek_score + rt_score + res_score;
    total + drops * 1_000_000
}
"#,
        &[
            ("sum_vec_stride", 1, 4),
            ("peek_option", 1, 5),
            ("roundtrip_option", 1, 5),
            ("flip_result", 1, 2),
        ],
        // vec_score:
        //   Zst: 3*7 + 0*1000 = 21
        //   u8: (3+5+7) + 1*1000 = 1015
        //   Align16: (5+11) + 16*1000 = 16016
        //   DropSmall: (105+109) + 16*1000 = 16214
        //   sum = 33266
        // peek_score:
        //   &42: 92+10=102, None: 7, true: 11+10=21, false: 5+10=15, None: 7,
        //   20u64: 23+10=33, None: 7, Align16(2,5): 12+10=22, None: 7, DropSmall(12): 112+10=122
        //   sum = 343
        // rt_score: 42 + 1 + 2 + 3 + 30 + 10 + 4 + 15 = 107
        // res_score: 12 + 21 = 33
        // total = 33266 + 343 + 107 + 33 = 33749; drops at return expr = 5
        33749,
        5,
    );
}

/// Regression tests for the four P0 `poly::WitnessByVal` failure classes:
/// - `Option::map<U, F>`-shaped call returning an associated type `U` from a concrete callee
///   MUST NOT erase `U` to `WitnessByVal` (preventing register-shift `SIGBUS`/`SIGSEGV`).
/// - `ControlFlow<B, !>` / `ControlFlow<B, Infallible>` (`FromResidual`) and `Result<T, Infallible>`
///   with an uninhabited sibling variant MUST stay concrete (preventing `layout_witness_enum`
///   `Unsupported` refusals), while inhabited `Result<T, E>` continues sharing 1× witness body.
#[test]
fn witness_byval_option_map_from_residual_and_uninhabited_sibling_stay_sound_natively() {
    let body = r#"
enum Infallible {}
enum ControlFlow<B, C> { Continue(C), Break(B) }

trait Apply<T> {
    type Output;
    fn apply(self, x: T) -> Self::Output;
}

struct MakeWide(u64);
impl Apply<u64> for MakeWide {
    type Output = [u64; 3];
    fn apply(self, x: u64) -> [u64; 3] {
        [x + self.0, x + self.0 + 1, x + self.0 + 2]
    }
}

struct MakeByte(u8);
impl Apply<u64> for MakeByte {
    type Output = u8;
    fn apply(self, x: u64) -> u8 {
        (x as u8) + self.0
    }
}

struct MakeDrop { bias: u64, drops: *mut u64 }
impl Apply<u64> for MakeDrop {
    type Output = DropSmall;
    fn apply(self, x: u64) -> DropSmall {
        DropSmall { val: x + self.bias, drops: self.drops }
    }
}

#[inline(never)]
fn map_opt<T, U, F: Apply<T, Output = U>>(opt: Option<T>, f: F) -> Option<U> {
    match opt {
        Option::Some(x) => Option::Some(f.apply(x)),
        Option::None => Option::None,
    }
}

#[inline(never)]
fn from_residual_never<B, C>(residual: ControlFlow<B, !>) -> ControlFlow<B, C> {
    match residual {
        ControlFlow::Break(b) => ControlFlow::Break(b),
    }
}

#[inline(never)]
fn from_residual_infallible<B, C>(residual: ControlFlow<B, Infallible>) -> ControlFlow<B, C> {
    match residual {
        ControlFlow::Break(b) => ControlFlow::Break(b),
        ControlFlow::Continue(inf) => match inf {},
    }
}

#[inline(never)]
fn score_result_or_uninhabited<T: Measurable, E>(r: Result<T, E>) -> u64 {
    match r {
        Result::Ok(v) => v.measure() + 10,
        Result::Err(_) => 5,
    }
}

#[no_mangle]
pub fn main() -> u64 {
    let mut drops = 0u64;
    let dp = &mut drops as *mut u64;

    // 1. Option::map-shaped concrete call returning U (u8, [u64; 3], DropSmall):
    let m1 = map_opt(Option::Some(10u64), MakeByte(5));
    let m2 = map_opt(Option::Some(2u64), MakeWide(1));
    let m3 = map_opt(Option::Some(20u64), MakeDrop { bias: 7, drops: dp });
    let m4 = map_opt::<u64, DropSmall, MakeDrop>(Option::None, MakeDrop { bias: 9, drops: dp });
    let s_map = match m1 { Option::Some(b) => b as u64, Option::None => 999 }
        + match m2 { Option::Some([a, b, c]) => a + b + c, Option::None => 999 }
        + match m3 { Option::Some(d) => d.val, Option::None => 999 }
        + match m4 { Option::Some(_) => 999, Option::None => 1 };
    if drops != 1 { return 900201; }

    // 2. FromResidual on ControlFlow<B, !> and ControlFlow<B, Infallible>:
    let cf1: ControlFlow<u8, [u64; 3]> = from_residual_never(ControlFlow::Break(9u8));
    let cf2: ControlFlow<[u64; 3], u8> = from_residual_infallible(ControlFlow::Break([1u64, 2, 3]));
    let s_cf = match cf1 { ControlFlow::Break(b) => b as u64, ControlFlow::Continue(_) => 999 }
        + match cf2 { ControlFlow::Break([a, b, c]) => a + b + c, ControlFlow::Continue(_) => 999 };

    // 3. Result<T, Infallible> cleanly monomorphizes while Result<T, u8> shares its witness body:
    let r_inf = score_result_or_uninhabited::<u8, Infallible>(Result::Ok(4u8));
    let r_u8 = score_result_or_uninhabited::<DropSmall, u8>(Result::Ok(DropSmall { val: 6, drops: dp }));
    if drops != 2 { return 900202; }

    let total = s_map + s_cf + r_inf + r_u8;
    total + drops * 1_000_000
}
"#;
    let src = format!("{COLLECTION_WITNESS_HEAD}\n{body}");
    let f = fixture(&src);
    let ids = ids_of(&f);
    let b = builder_fast();
    let mut store = MemoryStore::new_in(alloc());
    let mut maker = Maker::new(reader(&f), Some(ids.entry), &b, alloc());
    let (walk, _counts): (Walk<'_>, Counts) =
        must_ok(walk_records(ids.entry, &ids, &mut store, &b, &producer(), &mut maker, alloc()),
            "walk_records must compile WitnessByVal regression fixture");
    let stats = maker.poly_stats();
    bstd::test::assert_eq!(walk_has_witness_body_for(&walk, fn_named(&f, "map_opt")), 0, "map_opt MUST stay concrete");
    bstd::test::assert_eq!(walk_has_witness_body_for(&walk, fn_named(&f, "from_residual_never")), 0, "from_residual_never MUST stay concrete");
    bstd::test::assert_eq!(walk_has_witness_body_for(&walk, fn_named(&f, "from_residual_infallible")), 0, "from_residual_infallible MUST stay concrete");
    bstd::test::assert_eq!(walk_has_witness_body_for(&walk, fn_named(&f, "score_result_or_uninhabited")), 1, "inhabited Result<DropSmall, u8> keeps its witness body");
    bstd::test::assert_eq!(walk_concrete_rows_for(&walk, fn_named(&f, "score_result_or_uninhabited")).len(), 2, "both Infallible and u8 rows present");
    bstd::test::assert_eq!(stats.unique_witness_bodies, 1, "only inhabited Result<DropSmall, u8> creates a witness body");
    bstd::test::assert_eq!(stats.witness_trampolines, 1, "Result<u8, Infallible> stays concrete while Result<DropSmall, u8> uses trampoline");

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        use blaze_launch_rt::run_mode::Memory as _;
        let placed = native_harness::place_walk_natively(&walk, &store, false);
        let thunk = placed.mem.thunk(blaze_run::SlotId(0));
        // SAFETY: this fixture's `main` is `fn() -> u64`, placed in native ARM64 memory.
        let main_fn: extern "C" fn() -> u64 = unsafe { core::mem::transmute(must_ok(usize::try_from(thunk), "thunk address")) };
        let got = main_fn();
        // s_map: 15 + 12 + 27 + 1 = 55; s_cf: 9 + 6 = 15; r_inf: 15; r_u8: 116 -> total 201, drops 2
        bstd::test::assert_eq!(got % 1_000_000, 201, "native score mismatch");
        bstd::test::assert_eq!(got / 1_000_000, 2, "native drop count mismatch");
    }
}

/// Real-`std` native-execution E2E test proving all four P0 `poly::WitnessByVal` regressions
/// compile and execute cleanly with 0 `NOT RUN`, 0 `SIGBUS`, and 0 `SIGSEGV`:
/// 1. `core::mem::size_of::<T>()` and `core::ptr::copy_nonoverlapping::<T>()` inside witness-polymorphic generics.
/// 2. `core::ops::ControlFlow` `?` (`FromResidual`), plus `Option` and `Result` `?`.
/// 3. `[T; N]::into_iter().map(...).collect()` (`PolymorphicIter::next` -> `Option::map`).
/// 4. `slice.chunks_exact(4).map(...).count()` (`ChunksExact::next` -> `Option::map`).
/// 5. `Option::map` with closures and structs across ZST, scalar, aggregate, and `Drop` types.
#[test]
fn real_std_witness_byval_iter_chunks_option_map_from_residual_and_builtins_run() {
    use blaze_ladder::crates::DirShelf;
    use blaze_ladder::refusal::SourceFile;
    use blaze_ladder::run::NewFront;

    let Ok(home) = std::env::var(blaze_paths::env_vars::HOME) else {
        return;
    };
    let shelf = format!("{home}/{}", blaze_paths::home::TOOLCHAIN);
    if Toolchain::open(&mut DirShelf::new(shelf.clone())).is_err() {
        return;
    }

    const SRC: &str = r#"
use core::ops::ControlFlow;
use core::mem::{align_of, size_of};
use core::ptr::{copy_nonoverlapping, read};

trait Tag {
    fn tag(&self) -> usize;
}

impl Tag for () {
    fn tag(&self) -> usize { 1 }
}
impl Tag for u8 {
    fn tag(&self) -> usize { (*self as usize) + 2 }
}
impl Tag for u32 {
    fn tag(&self) -> usize { (*self as usize) + 3 }
}
impl Tag for [u64; 3] {
    fn tag(&self) -> usize { (self[0] + self[1] + self[2]) as usize }
}

struct BigPair {
    a: u64,
    b: u64,
    c: u64,
}

#[inline(never)]
fn witness_size_and_copy<T: Tag>(src: *const T, dst: *mut T, x: &T) -> usize {
    unsafe {
        copy_nonoverlapping(src, dst, 1);
        let moved = read(dst);
        let t = moved.tag();
        core::mem::forget(moved);
        size_of::<T>() + align_of::<T>() + x.tag() + t
    }
}

fn check_opt(v: Option<u32>) -> Option<u32> {
    let x = v?;
    Some(x + 10)
}

fn check_res(v: Result<u32, u8>) -> Result<u32, u16> {
    let x = v?;
    Ok(x * 2)
}

fn check_cf(v: ControlFlow<u32, u32>) -> ControlFlow<u32, u32> {
    let x = v?;
    ControlFlow::Continue(x + 5)
}

fn main() {
    // 1. core::mem::size_of + core::ptr::copy_nonoverlapping + core::ptr::read in witness body:
    let mut u_dst = ();
    let s_zst = witness_size_and_copy(&(), &mut u_dst, &());
    assert_eq!(s_zst, 0 + 1 + 1 + 1);

    let b_src = 7u8;
    let mut b_dst = 0u8;
    let s_u8 = witness_size_and_copy(&b_src, &mut b_dst, &b_src);
    assert_eq!(b_dst, 7);
    assert_eq!(s_u8, 1 + 1 + 9 + 9);

    let a_src = [1u64, 2, 3];
    let mut a_dst = [0u64; 3];
    let s_arr = witness_size_and_copy(&a_src, &mut a_dst, &a_src);
    assert_eq!(a_dst, [1, 2, 3]);
    assert_eq!(s_arr, 24 + 8 + 6 + 6);

    // 2. [T; N]::into_iter().map(...).collect() (PolymorphicIter::next -> Option::map):
    let mapped: Vec<u32> = [10u32, 20, 30, 40].into_iter().map(|x| x + 1).collect();
    assert_eq!(mapped, vec![11, 21, 31, 41]);

    let pairs: Vec<BigPair> = [1u64, 2, 3]
        .into_iter()
        .map(|x| BigPair { a: x, b: x * 10, c: x * 100 })
        .collect();
    assert_eq!(pairs.len(), 3);
    assert_eq!(pairs[2].a + pairs[2].b + pairs[2].c, 333);

    // 3. slice.chunks_exact(4).map(...).count() & sums (ChunksExact::next -> Option::map):
    let data = [1u8, 2, 3, 4, 5, 6, 7, 8, 9, 10];
    let chunk_count = data.chunks_exact(4).map(|c| c[0] as u32 + c[3] as u32).count();
    assert_eq!(chunk_count, 2);
    let chunk_sum: u32 = data.chunks_exact(4).map(|c| c[0] as u32 + c[3] as u32).sum();
    assert_eq!(chunk_sum, (1 + 4) + (5 + 8));

    // 4. Option::map with closures and structs:
    let base = 5u64;
    let om = Some(3u64).map(|x| BigPair { a: x, b: x + base, c: x * base });
    let om = om.unwrap();
    assert_eq!(om.a + om.b + om.c, 3 + 8 + 15);
    assert!(None::<u64>.map(|x| BigPair { a: x, b: 0, c: 0 }).is_none());

    // 5. `?` (FromResidual) on Option, Result, and ControlFlow:
    assert_eq!(check_opt(Some(5)), Some(15));
    assert_eq!(check_opt(None), None);
    assert_eq!(check_res(Ok(6)), Ok(12));
    assert_eq!(check_res(Err(9u8)), Err(9u16));
    assert_eq!(check_cf(ControlFlow::Continue(7)), ControlFlow::Continue(12));
    assert_eq!(check_cf(ControlFlow::Break(42)), ControlFlow::Break(42));
}
"#;

    let files = [SourceFile { path: "src/main.rs", text: SRC }];
    let new = NewFront {
        package: "wtbv_e2e",
        edition: "2024",
        shelf: Some(&shelf),
        overflow: blaze_build::OverflowChecks::On,
    };
    let status = blaze_ladder::run::run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared())
        .unwrap_or_else(|e| panic!("real-std WitnessByVal E2E failed: {e}"));
    bstd::test::assert_eq!(status, 0, "real-std WitnessByVal E2E exited non-zero");
}
