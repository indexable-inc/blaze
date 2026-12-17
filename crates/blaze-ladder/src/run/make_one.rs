//! D106 piece X: ONE missing instance made, for the record walk ([`crate::body_ids::Walk`]).
//!
//! The walk finds every instance it can by a key made from text before any check; the maker
//! here is called only for an instance whose record is not found. It checks the bodies that one
//! instance needs (through the seam's [`FrontEnd::check_one`], never `check_all`), pulls the
//! constants it reads at its ground arguments, builds it (a plain body, a closure's `Fn*`
//! method, a fn shim, one of a coroutine's three functions, or `drop_in_place`'s glue), names
//! every reference by symbol, and appends its entry: the code, and the instances it declares
//! (code_records.rs `make_entry`).
//!
//! It is a child of `run` so it calls run.rs's own per-item functions and types
//! ([`FrontAdts`], [`Bodies`], [`ClosureTable`], [`BackLangs`], `callee_refusal`, `closure_owner`)
//! without copying them and without widening their visibility.
//!
//! WHAT `build_from` DOES FOR THE WHOLE PROGRAM, AND ITS ONE-INSTANCE FORM HERE:
//! - `check_all` (every body): [`MakerCore::ensure`], one `check_one` per fn key, asked once a
//!   run: the instance's tabled fn, and each owner its ground ARGUMENTS hold (`held_owners`: a
//!   closure's or coroutine's owner, whose facts the layouts read, and an opaque type's
//!   defining fn), and each async block's owner a coroutine demand names. A fn ITEM type in the
//!   arguments is not checked: this instance reads none of its body. Its row is made from its
//!   head ([`FrontEnd::head_row`]): the build reads its ABI and signature.
//! - `eval_consts` (every `const` and `static` of the program): not run. The record walk takes a
//!   front end that evaluates each constant at its arguments (`evaluates_at_args`): the per-item
//!   pull `const_at::needs_of` + `const_at::pull` for THIS instance. The old front is refused by
//!   name ([`RunError::OneBody`]).
//! - `static_image` (every static's bytes): not run. A record names a static, thread-local or
//!   vtable by symbol; each one's data is its own record (D106 item 6, bzcode03's kinds 1-3).
//! - `ClosureTable::of` (every checked body): each newly checked body adds its own closures'
//!   rows (`ClosureTable::add`, [`MakerCore::ensure`]); `CoroutineTable::of` likewise: each
//!   newly checked body with an async block adds its own blocks' rows (`CoroutineTable::add`).
//! - coroutine states: run/lay_states.rs `lay_and_build`, the one path (build_from's too): laid
//!   out from types before the instance is built, each coroutine then built into its state; an
//!   owner fn the lay needs that is not checked yet is checked ([`Phase1::Check`]) and the
//!   instance is made again (types only were read).
//! - the reference loop and the vtable loop inside build_from's step (slots, keys): [`name_ref`]
//!   and [`vtable_rows`], by instance NAME, no slot, no instance key (the walk tells rows apart by
//!   symbol).
//!
//! THE ONE GROUND TABLE lives across instances in [`MakerState`]: coroutine states, pulled
//! constants and the coroutine stash are keyed by interned types of it, as in build_from.
//!
//! Allocators: cross-instance tables (`MakerState`'s `checked`, `ground`, `layouts`, `query_cache`,
//! `answers`) use `Alloc<'static>` handed in by the caller. All per-function transient data
//! (`blaze-build`'s `Built<Alloc<'f>>`, LIR optimization/verification passes, `blaze-emit`'s opt
//! `MFunc`/`MRA`/`msched`/record passes, `Reach`, `ReadList`, `vtable_rows`, and `make_entry_with_vtables`)
//! allocates in the worker's L1 tile or, for standalone calls, `MakerState::fn_frame`.
//! Both reset after every function (copying only the final encoded entry bytes into the caller's
//! output buffer). `Global` remains only where cross-instance tables (`Bodies::const_at`,
//! `BuiltParts` coroutine stash, `Needs`) outlive a single function.

use super::{
    Adts, Alloc, At, BackLangs, Bodies, BuildError, BuiltParts, Checked, CheckedExecBody,
    ClosureTable, ContentId, FnKind, FnLang, Front2Refusal, FrontAdts, FrontEnd, Global,
    Instance, Isa, ItemKey, LangItem, LayoutCx, LayoutFacts, Layouts, List, MOST_HELD_COROUTINES,
    Named, OverflowChecks, PNode, PTy, PTys, PortableTys, ResolveError, RunError, Shape,
    StaticItem, Subst, Vtable, VtableFail, VtableRef, VtableTarget, asks_again,
    build_error_asks_again, callee_refusal, language_owner, missing_row, note_refusal,
    published_exec, resolve_refusal, with_name,
};
use blaze_build::compiled_world::FnEmitView;
use blaze_build::shape_mono::{QuotientKey, ShapeDeduper, TargetAbi};
use blaze_build::vtable::{MAX_WITNESS_BOUNDS, PolyWitnessBound};
use blaze_hash::cap::{Map as CapMap, Set as CapSet};
use blaze_own::cap::{CompactVec, String as CapString, Vec as CapVec};
use blaze_build::synthetic_item::{OPAQUE_THIN_FOREIGN_KEY, is_synthetic_item_key};
use crate::guarded::{Covariant, OwnedVec, SharedVec, dedup_sorted, format_into, guard};

#[cfg(any(test, feature = "testing"))]
use blaze_ids::producer::{CodeBuilder, ProducerId};

#[cfg(any(test, feature = "testing"))]
use crate::body_ids::{BodyIds, Counts, EntryForm, Fixture, Walk};
use crate::body_ids::{EntryBuffer, Grant, Make, WalkError};
use crate::code_records::reads::{self, Answers, ReadKind, ReadLog, ReadPlant, ReadsError, Recorded, Verdict};
#[cfg(any(test, feature = "testing"))]
use crate::code_records::CodeStore;
use crate::code_records::{CodeKey, PolyCanonicalArtifact, PolyKeyParts, poly_code_key};
use crate::code_records::{Builder, Callee, CodeBody, CodeRecordError, Declared, DirectIselCounters, EntryError, EntryView, InstanceNames, ReadRows, VtableDatum, make_body_entry_with_vtables, make_entry_with_vtables_tracked};
use crate::front2::const_at::{ConstNeed, ConstTable, Needs};
use crate::front2::coroutines::Coroutines;
use crate::front2::program::lazy::{IntoWorldBridge, LazyRefusal, StaticMade, WorldBridge};
use super::lay_states::{LaidOnly, Lay, forget_laid_in, lay_and_build_one, lay_only, roots_of_instance, unchecked_owner};
use crate::symbols::{append_witness_context, decode_instance, encode_instance_into, fn_symbol_of_name, vtable_symbol, witness_specialization_context};
pub use crate::symbols::CallContextKey;
use blaze_core::wait::Clock as _;
use crate::front2::poly_canon::{
    AdtDefInput, AdtParamUse, AnalysisFacts, ArgInfo, CanonLevel, FnAnalysis,
    OptTier, ParamKind, ParamUse, PolyDedupDecision, PolyShapeKey, WitnessFreePlan, analyze_adt_graph, analyze_checked_body, analyze_witness_plan,
    analyze_witness_free_plan, evaluate_poly_dedup, propagate_call_graph,
};
use crate::front2::program::lazy::shared::{SharedBytes, SharedKeyOrigin, SharedLazyFront, SharedPolyCodeEntry, SharedPolyCodeKey, SharedPolyItem};

/// The most closure owners one ensure follows (rule 18).
const MOST_OWNERS: usize = 4096;

/// Whole-program demand-driven cross-function LIR inlining and LTO for `blaze export`.
#[path = "export_lto.rs"]
pub mod export_lto;

pub(crate) mod session {
    use super::{
        Alloc, BuiltCallee, BuiltForeignStatic, BuiltLir, Callee, CapVec, CodeRecordError,
        Covariant, InstanceNames, Isa, ItemKey, List, Named, OwnedVec, PolyShapeKey,
        QuotientKey, RunError, TargetAbi, func_needs_soft_float, guard,
    };
    use crate::front2::builtins_shim::{Bound, BoundRef, Routines};

    /// Per-body compilation operations. Each call borrows only the tables it needs
    /// so the routine cache, source text and scratch frame can expire independently.
    pub(super) struct CompileSession;

    impl CompileSession {
        pub(super) fn target_abi(arch: blaze_tier::Arch, os: blaze_tier::Os) -> Option<TargetAbi> {
            use blaze_tier::{Arch, Os};
            match (arch, os) {
                (Arch::Arm64, Os::MacOs) => Some(TargetAbi::AppleArm64),
                (Arch::Arm64, Os::Linux) => Some(TargetAbi::Aapcs64),
                (Arch::Arm64, Os::Windows) => Some(TargetAbi::WindowsArm64),
                (Arch::X86_64, Os::Linux | Os::MacOs) => Some(TargetAbi::SysV64),
                (Arch::X86_64, Os::Windows) => None,
                (Arch::Nvptx64 | Arch::Amdgpu, _) | (_, Os::Device) => None,
            }
        }

        /// A worker's interned representative is exact within this ground table.
        /// Shared records use the structural forest and verified body reads.
        pub(super) fn quotient(
            owner: ItemKey, isa: Isa, args: List, forest: PolyShapeKey,
        ) -> Option<QuotientKey<'static>> {
            let machine = blaze_emit::opt::portable_machine(isa);
            let target = Self::target_abi(machine.arch, machine.os)?;
            QuotientKey::ground(owner, target, args, forest.0).ok()
        }

        /// Only the cell owns the result. The program and ground table may be
        /// borrowed for the duration of initialization alone.
        pub(super) fn routines<'d>(
            slot: &'d core::cell::OnceCell<Bound>,
            init: impl FnOnce() -> Result<Bound, crate::symbols::SymbolError>,
        ) -> Result<BoundRef<'d>, crate::symbols::SymbolError> {
            if let Some(bound) = slot.get() {
                return Ok(bound.as_ref());
            }
            slot.set(init()?).map_err(|_| crate::symbols::SymbolError::NotGround {
                what: "soft-float routines initialized recursively",
            })?;
            slot.get().map(Bound::as_ref).ok_or(crate::symbols::SymbolError::NotGround {
                what: "soft-float routines slot not initialized",
            })
        }

        pub(super) fn bind_finished<'d>(
            view: &blaze_lir::View<'_>,
            bound: Option<BoundRef<'d>>,
            funcs: &mut CapVec<Callee<'_>>,
        ) -> Result<Routines<'d>, CodeRecordError> using alloc: Alloc<'_> {
            if func_needs_soft_float(view) {
                if let Some(bound) = bound {
                    return bound.bind(funcs);
                }
            }
            Ok(Routines::NONE)
        }
    }

    pub(super) fn hash_machine(h: &mut blaze_ids::Hasher, machine: blaze_tier::Machine, mode: Option<u8>) {
        use blaze_tier::Arch;
        let arch = match machine.arch {
            Arch::Arm64 => 1,
            Arch::X86_64 => 2,
            Arch::Nvptx64 => 3,
            Arch::Amdgpu => 4,
        };
        let os = machine.os.key_byte();
        match mode {
            Some(tag) => h.update(&[arch, os, tag]),
            None => h.update(&[arch, os]),
        };
        h.update(&machine.features.to_le_bytes());
    }

    /// Direct Call, Invoke and TailCall store the function reference first in extra.
    pub(super) fn call_ref(view: &blaze_lir::View<'_>, at: usize) -> Option<blaze_lir::func::RefId> {
        let start = usize::try_from(*view.data.get(at)?).ok()?;
        Some(blaze_lir::func::RefId(*view.extra.get(start)?))
    }

    pub(super) fn func_place(view: &blaze_lir::View<'_>, id: blaze_lir::func::RefId) -> Option<usize> {
        use blaze_lir::func::RefKind;
        let rec = view.refs.get(id.index())?;
        if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
            return None;
        }
        usize::try_from(rec.place).ok()
    }

    pub(super) fn c_str(text: &[u8], start: u32, len: u32) -> Option<&str> {
        core::str::from_utf8(c_bytes(text, start, len)?).ok()
    }

    pub(super) fn c_bytes(text: &[u8], start: u32, len: u32) -> Option<&[u8]> {
        let start = usize::try_from(start).ok()?;
        let end = start.checked_add(usize::try_from(len).ok()?)?;
        text.get(start..end)
    }

    fn callee(text: &[u8], entry: BuiltCallee) -> Option<Callee<'_>> {
        match entry {
            BuiltCallee::Symbol(sym) => Some(Callee::Symbol(sym)),
            BuiltCallee::C { start, len } => c_str(text, start, len).map(Callee::C),
        }
    }

    pub(super) fn callee_at<'t>(text: &'t [u8], funcs: &[BuiltCallee], place: u32) -> Option<Callee<'t>> {
        callee(text, *funcs.get(usize::try_from(place).ok()?)?)
    }

    pub(super) fn foreign_static<'t>(
        text: &'t [u8], statics: &[BuiltForeignStatic], item: ItemKey,
    ) -> Option<(&'t str, bool)> {
        let cs = statics.iter().find(|cs| cs.item == item)?;
        Some((c_str(text, cs.start, cs.len)?, cs.weak))
    }

    /// Return the guard intact so the caller can release it before moving the text.
    pub(super) fn reconstruct<'a, 't>(
        text: &'t [u8],
        funcs: &[BuiltCallee],
        statics: &[BuiltForeignStatic],
        scratch: Alloc<'a>,
    ) -> Result<(
        Covariant<'a, CapVec<Callee<'t>>>,
        crate::guarded::Guarded<'a, CapVec<crate::code_records::ForeignStatic<'t>>>,
    ), &'static str> {
        let mut resolved = with alloc = scratch {
            Covariant::new(CapVec::with_capacity(funcs.len().saturating_add(8)), scratch)
        };
        for &entry in funcs {
            with alloc = scratch { resolved.push(callee(text, entry).ok_or("C callee text")?) };
        }
        let mut foreign = with alloc = scratch {
            guard(CapVec::with_capacity(statics.len()), alloc)
        };
        for cs in statics {
            let name = c_str(text, cs.start, cs.len).ok_or("foreign static text")?;
            with alloc = scratch {
                foreign.0.push(crate::code_records::ForeignStatic { item: cs.item, name, weak: cs.weak });
            }
        }
        Ok((resolved, foreign))
    }

    pub(super) fn leaf_in<A: core::alloc::Allocator + Copy>(
        func: blaze_lir::Verified<'_>,
        alloc: A,
    ) -> BuiltLir<A> {
        BuiltLir {
            func: func.view().to_func_in(alloc),
            funcs: blaze_own::Vec::new_in(alloc),
            statics: blaze_own::Vec::new_in(alloc),
            c_statics: blaze_own::Vec::new_in(alloc),
            vtables: blaze_own::Vec::new_in(alloc),
            vtable_data: blaze_own::Vec::new_in(alloc),
            tls: blaze_own::Vec::new_in(alloc),
            traps: blaze_own::Vec::new_in(alloc),
            c_text: blaze_own::Vec::new_in(alloc),
        }
    }

    /// Copy the resolved references before binding appends soft-float callees.
    pub(super) fn build_owned_lir_in<A: core::alloc::Allocator + Copy>(
        func: blaze_lir::Verified<'_>,
        names: &InstanceNames<'_>,
        vtable_data: &[(blaze_code::record::Symbol, OwnedVec<'_, u8>)],
        traps: &[blaze_code::record::TrapSource],
        name: impl Fn() -> Named,
        alloc: A,
    ) -> Result<BuiltLir<A>, RunError> {
        let mut c_text = blaze_own::Vec::new_in(alloc);
        let too_large = |what| RunError::CodeRecord {
            function: name(),
            error: CodeRecordError::Seal(blaze_tier::record::FormError::TooLarge { what }),
        };
        let mut push_c = |s: &str| -> Result<(u32, u32), RunError> {
            let start = u32::try_from(c_text.len()).map_err(|_| too_large("LTO C symbol table"))?;
            let len = u32::try_from(s.len()).map_err(|_| too_large("LTO C symbol name"))?;
            c_text.extend_from_slice(s.as_bytes());
            Ok((start, len))
        };
        let mut funcs = blaze_own::Vec::with_capacity_in(names.funcs.len(), alloc);
        for &callee in names.funcs {
            funcs.push(match callee {
                Callee::Symbol(s) => BuiltCallee::Symbol(s),
                Callee::C(cname) => {
                    let (start, len) = push_c(cname)?;
                    BuiltCallee::C { start, len }
                }
            });
        }
        let mut c_statics = blaze_own::Vec::with_capacity_in(names.c_statics.len(), alloc);
        for cs in names.c_statics {
            let (start, len) = push_c(cs.name)?;
            c_statics.push(BuiltForeignStatic { item: cs.item, start, len, weak: cs.weak });
        }
        let mut data = blaze_own::Vec::with_capacity_in(vtable_data.len(), alloc);
        for (symbol, bytes) in vtable_data {
            data.push((*symbol, blaze_own::Vec::from_slice_in(bytes.as_slice(), alloc)));
        }
        Ok(BuiltLir {
            func: func.view().to_func_in(alloc),
            funcs,
            statics: blaze_own::Vec::from_slice_in(names.statics, alloc),
            c_statics,
            vtables: blaze_own::Vec::from_slice_in(names.vtables, alloc),
            vtable_data: data,
            tls: blaze_own::Vec::from_slice_in(names.tls, alloc),
            traps: blaze_own::Vec::from_slice_in(traps, alloc),
            c_text,
        })
    }

    pub(super) use emission::MachineDeclarations;

    mod emission {
        use super::CompileSession;
        use blaze_code::record::{Space, Symbol, Target as CodeTarget, TrapSource};
        use blaze_emit::{CallMode, EmitProfile, OptRecordAbiOpts, Optimizer};
        use blaze_hash::cap::{Map as CapMap, Set as CapSet};
        use blaze_own::{Alloc, SharedAlloc, Vec};
        use crate::code_records::EncodedRecord;
        use blaze_tier::{Arch, CallClobbers, Tier as _};
        use blaze_tier::record::{
            Declare as TierDeclare, DeclaredKind as TierDeclaredKind, Declares as TierDeclares,
            declare, encode, seal_x86_64,
        };
        use blaze_typeck::ItemKey;
        use crate::code_records::{
            Callee, CodeRecordError, Declared, DirectIselAttempt, InstanceNames, Routed,
            emit_code_record_for_machine_with_profile_and_abi_tracked, tier_err_to_code_record,
        };
        use crate::front2::builtins_shim::Routines;
        use crate::guarded::{Covariant, Guarded, guard};
        use blaze_own::cap::Vec as CapVec;
        use crate::symbols::{fn_symbol_of_name, static_symbol, tls_symbol};

        type SharedRows = Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>;
        type Items<'a> = Guarded<'a, CapMap<Symbol, ItemKey>>;

        /// Target declarer for sealing native `bzcode10` records emitted by `Optimizer::for_export()`
        /// inside all-crate LTO (e.g. `Arch::X86_64` direct `Pc32` AOT export).
        pub(in crate::run::make_one) struct MachineDeclarations<'m, 'd> {
            pub(in crate::run::make_one) decl_map: &'m mut CapMap<Symbol, (ItemKey, &'d [u8])>,
            pub(in crate::run::make_one) static_by_sym: &'m CapMap<Symbol, ItemKey>,
            pub(in crate::run::make_one) tls_by_sym: &'m CapMap<Symbol, ItemKey>,
            pub(in crate::run::make_one) names: &'m InstanceNames<'m>,
            pub(in crate::run::make_one) tls_getter: Symbol,
            pub(in crate::run::make_one) tls_desc: Symbol,
        }

        impl TierDeclares for MachineDeclarations<'_, '_> {
            fn declared(&self, t: CodeTarget) -> Option<TierDeclare<'_>> {
                match t.space {
                    Space::Func => {
                        if t.symbol == self.tls_getter {
                            Some(TierDeclare { kind: TierDeclaredKind::TlsGetter, item: 0, name: &[] })
                        } else if let Some(&(item, name)) = self.decl_map.get(&t.symbol).filter(|(_, name)| !name.is_empty()) {
                            Some(TierDeclare { kind: TierDeclaredKind::Instance, item: item.0, name })
                        } else if self.names.funcs.iter().any(|c| matches!(*c, Callee::Symbol(s) if s == t.symbol)) {
                            Some(TierDeclare { kind: TierDeclaredKind::Instance, item: 0, name: b"fn" })
                        } else {
                            None
                        }
                    }
                    Space::Static => {
                        if t.symbol == self.tls_desc {
                            Some(TierDeclare { kind: TierDeclaredKind::TlsDescriptor, item: 0, name: &[] })
                        } else {
                            let item = self.static_by_sym.get(&t.symbol)?;
                            Some(TierDeclare { kind: TierDeclaredKind::Static, item: item.0, name: &[] })
                        }
                    }
                    Space::Vtable => self.names.vtables.contains(&t.symbol)
                        .then_some(TierDeclare { kind: TierDeclaredKind::Vtable, item: 0, name: b"vt" }),
                    Space::Tls => {
                        let item = self.tls_by_sym.get(&t.symbol)?;
                        Some(TierDeclare { kind: TierDeclaredKind::ThreadLocal, item: item.0, name: &[] })
                    }
                    Space::Outside | Space::WeakOutside => None,
                }
            }
        }

        impl CompileSession {
            pub(in crate::run::make_one) fn item_maps<'a>(
                names: &InstanceNames<'_>,
                scratch: Alloc<'a>,
            ) -> (Items<'a>, Items<'a>) {
                with alloc = scratch {
                    let own = crate::code_records::local_statics(names.statics, names.c_statics, scratch);
                    let mut statics = guard(CapMap::with_capacity(own.0.len()), alloc);
                    for &item in own.0.iter() {
                        statics.0.entry(static_symbol(item)).or_insert(item);
                    }
                    let mut tls = guard(CapMap::with_capacity(names.tls.len()), alloc);
                    for &item in names.tls {
                        tls.0.entry(tls_symbol(item)).or_insert(item);
                    }
                    (statics, tls)
                }
            }

            /// x64 legalization reports calls through its emitted function targets.
            fn x64_called<'a, 'd>(
                routines: Routines<'d>,
                targets: &[CodeTarget],
                declarations: &mut MachineDeclarations<'_, 'd>,
                scratch: Alloc<'a>,
            ) -> Result<Covariant<'a, CapVec<Declared<'d>>>, CodeRecordError> {
                let mut called = Covariant::new(CapVec::new(), scratch);
                for r in blaze_lir::legalize::SoftFloat::ALL {
                    if let Some(place) = routines.places().place(r) {
                        if let Ok(p) = usize::try_from(place) {
                            if let Some(&Callee::Symbol(symbol)) = declarations.names.funcs.get(p) {
                                if targets.iter().any(|t| t.space == Space::Func && t.symbol == symbol) {
                                    let d = routines.declared(r)?;
                                    with alloc = scratch {
                                        declarations.decl_map.entry(symbol).or_insert((d.tabled, d.name));
                                        called.push(d);
                                    }
                                }
                            }
                        }
                    }
                }
                Ok(called)
            }

            pub(in crate::run::make_one) fn emit<'a, 'd>(
                verified: blaze_lir::Verified<'_>,
                mut declarations: MachineDeclarations<'_, 'd>,
                routines: Routines<'d>,
                traps: &[TrapSource],
                profile: EmitProfile,
                abi: OptRecordAbiOpts<'_>,
                scratch: Alloc<'a>,
            ) -> Result<(EncodedRecord<'a>, Covariant<'a, CapVec<Declared<'d>>>, CallClobbers, Option<DirectIselAttempt>), CodeRecordError> {
                // AOT tracks actual DirectFastIselSink attempts. Its unsupported
                // path enters the Fast record emitter, which checks TPDE eligibility.
                if abi.machine.arch != Arch::X86_64 {
                    return emit_code_record_for_machine_with_profile_and_abi_tracked(
                        verified, declarations.names, routines, traps, profile, abi, scratch,
                    );
                }
                let tier = match profile {
                    EmitProfile::Opt => Optimizer::for_export(),
                    EmitProfile::MidOpt => Optimizer { call_mode: CallMode::DirectBl, ..Optimizer::mid_opt() },
                    EmitProfile::Fast => Optimizer { call_mode: CallMode::DirectBl, ..Optimizer::fast() },
                };
                let routed = Routed { names: declarations.names, routines: *routines.places() }
                    .indexed(scratch, crate::symbols::TlsAbi::for_machine(abi.machine));
                let mut emitted = tier.emit(verified, &routed, abi.machine, scratch)
                    .map_err(tier_err_to_code_record)?;
                let called = Self::x64_called(routines, emitted.targets.as_slice(), &mut declarations, scratch)?;
                declare(&mut emitted, &declarations).map_err(CodeRecordError::Seal)?;
                let sealed = seal_x86_64(emitted).map_err(CodeRecordError::Seal)?;
                let mut encoded = EncodedRecord::new_in(scratch);
                encode(&sealed, &mut encoded);
                Ok((encoded, called, CallClobbers::C_ABI_X64, None))
            }

            /// Deferred emission has already computed liveness. Immediate emission also
            /// records the called routines as edges in the live graph.
            pub(in crate::run::make_one) fn extra_declarations<'a>(
                called: &[Declared<'_>],
                shared: SharedAlloc<'static>,
                scratch: Alloc<'a>,
                mut record_live: Option<&mut dyn FnMut(Symbol)>,
            ) -> (SharedRows, Guarded<'a, CapSet<Symbol>>) {
                let mut rows = Vec::with_capacity_in(called.len(), shared);
                let mut symbols = with alloc = scratch { guard(CapSet::with_capacity(4), alloc) };
                for d in called {
                    let name = Vec::from_slice_in(d.name, shared);
                    let symbol = fn_symbol_of_name(d.name);
                    with alloc = scratch { symbols.0.insert(symbol) };
                    rows.push((d.tabled, name));
                    if let Some(record) = &mut record_live {
                        record(symbol);
                    }
                }
                (rows, symbols)
            }
        }
    }

    /// Common little-endian reference tables. BLZLIR03 frames each table separately,
    /// while BLZOLT01 packs them consecutively and omits traps.
    pub(super) mod codec {
        use core::alloc::Allocator;
        use blaze_code::record::Symbol;
        use blaze_own::Vec;
        use blaze_typeck::ItemKey;
        use super::{BuiltCallee, BuiltForeignStatic};
        use crate::guarded::{OwnedVec, SharedVec};

        /// BLZLIR03 writes to the CLI's buffer and to ladder-owned scratch buffers.
        pub trait ByteSink {
            fn push(&mut self, byte: u8);
            fn extend_from_slice(&mut self, bytes: &[u8]);
        }

        impl<A: Allocator> ByteSink for Vec<u8, A> {
            fn push(&mut self, byte: u8) { Vec::push(self, byte); }
            fn extend_from_slice(&mut self, bytes: &[u8]) { Vec::extend_from_slice(self, bytes); }
        }

        impl ByteSink for OwnedVec<'_, u8> {
            fn push(&mut self, byte: u8) { self.push_in(byte); }
            fn extend_from_slice(&mut self, bytes: &[u8]) { self.extend_from_slice_in(bytes); }
        }

        impl<A: Allocator + Copy> ByteSink for SharedVec<u8, A> {
            fn push(&mut self, byte: u8) { self.push_in(byte); }
            fn extend_from_slice(&mut self, bytes: &[u8]) { self.extend_from_slice_in(bytes); }
        }

        #[inline]
        pub fn put_u32(buf: &mut impl ByteSink, v: u32) {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        #[inline]
        pub fn put_u64(buf: &mut impl ByteSink, v: u64) {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        #[inline]
        pub fn put_u128(buf: &mut impl ByteSink, v: u128) {
            buf.extend_from_slice(&v.to_le_bytes());
        }
        #[inline]
        pub fn put_len(buf: &mut impl ByteSink, len: usize) -> Option<()> {
            put_u32(buf, u32::try_from(len).ok()?);
            Some(())
        }

        pub fn put_funcs(out: &mut impl ByteSink, funcs: &[BuiltCallee]) -> Option<()> {
            put_len(out, funcs.len())?;
            for &callee in funcs {
                match callee {
                    BuiltCallee::Symbol(sym) => {
                        out.push(0);
                        out.extend_from_slice(&sym.0);
                    }
                    BuiltCallee::C { start, len } => {
                        out.push(1);
                        put_u32(out, start);
                        put_u32(out, len);
                    }
                }
            }
            Some(())
        }

        pub fn put_items(out: &mut impl ByteSink, items: &[ItemKey]) -> Option<()> {
            put_len(out, items.len())?;
            for item in items {
                put_u128(out, item.0);
            }
            Some(())
        }

        pub fn put_c_statics(out: &mut impl ByteSink, rows: &[BuiltForeignStatic]) -> Option<()> {
            put_len(out, rows.len())?;
            for cs in rows {
                put_u128(out, cs.item.0);
                put_u32(out, cs.start);
                put_u32(out, cs.len);
                out.push(u8::from(cs.weak));
            }
            Some(())
        }

        pub fn put_symbols(out: &mut impl ByteSink, symbols: &[Symbol]) -> Option<()> {
            put_len(out, symbols.len())?;
            for sym in symbols {
                out.extend_from_slice(&sym.0);
            }
            Some(())
        }

        pub fn put_vtable_data<A: Allocator>(out: &mut impl ByteSink, rows: &[(Symbol, Vec<u8, A>)]) -> Option<()> {
            put_len(out, rows.len())?;
            for (sym, bytes) in rows {
                out.extend_from_slice(&sym.0);
                put_len(out, bytes.len())?;
                out.extend_from_slice(bytes.as_slice());
            }
            Some(())
        }

        pub fn put_declared<'d>(
            out: &mut impl ByteSink,
            len: usize,
            mut row: impl FnMut(usize) -> (ItemKey, &'d [u8]),
        ) -> Option<()> {
            put_declared_checked(out, len, |i| Some(row(i)))
        }

        pub(in crate::run::make_one) fn put_declared_checked<'d>(
            out: &mut impl ByteSink,
            len: usize,
            mut row: impl FnMut(usize) -> Option<(ItemKey, &'d [u8])>,
        ) -> Option<()> {
            put_len(out, len)?;
            for i in 0..len {
                let (item, name) = row(i)?;
                put_u128(out, item.0);
                put_len(out, name.len())?;
                out.extend_from_slice(name);
            }
            Some(())
        }

        pub fn put_declared_rows<B: AsRef<[u8]>>(out: &mut impl ByteSink, rows: &[(ItemKey, B)]) -> Option<()> {
            put_declared_checked(out, rows.len(), |i| {
                let (item, name) = rows.get(i)?;
                Some((*item, name.as_ref()))
            })
        }

        pub struct ByteReader<'a> {
            pub bytes: &'a [u8],
            pub at: usize,
        }

        impl<'a> ByteReader<'a> {
            pub fn new(bytes: &'a [u8]) -> Self {
                Self { bytes, at: 0 }
            }

            pub fn take(&mut self, n: usize) -> Option<&'a [u8]> {
                let end = self.at.checked_add(n)?;
                let slice = self.bytes.get(self.at..end)?;
                self.at = end;
                Some(slice)
            }

            pub fn u8(&mut self) -> Option<u8> {
                self.take(1)?.first().copied()
            }

            pub fn u32(&mut self) -> Option<u32> {
                let b: [u8; 4] = self.take(4)?.try_into().ok()?;
                Some(u32::from_le_bytes(b))
            }

            pub fn u64(&mut self) -> Option<u64> {
                let b: [u8; 8] = self.take(8)?.try_into().ok()?;
                Some(u64::from_le_bytes(b))
            }

            pub fn u128(&mut self) -> Option<u128> {
                let b: [u8; 16] = self.take(16)?.try_into().ok()?;
                Some(u128::from_le_bytes(b))
            }

            pub fn sym(&mut self) -> Option<Symbol> {
                let b: [u8; 32] = self.take(32)?.try_into().ok()?;
                Some(Symbol(b))
            }

            pub fn len(&mut self) -> Option<usize> {
                usize::try_from(self.u32()?).ok()
            }

            pub fn at_end(&self) -> bool {
                self.at == self.bytes.len()
            }

            pub fn section<T>(bytes: &'a [u8], read: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
                let mut r = Self::new(bytes);
                let value = read(&mut r)?;
                r.at_end().then_some(value)
            }

            pub fn callee(&mut self) -> Option<BuiltCallee> {
                match self.u8()? {
                    0 => Some(BuiltCallee::Symbol(self.sym()?)),
                    1 => Some(BuiltCallee::C { start: self.u32()?, len: self.u32()? }),
                    _ => None,
                }
            }

            pub fn read_table<T>(
                &mut self,
                mut row: impl FnMut(&mut Self) -> Option<T>,
                mut push: impl FnMut(T),
            ) -> Option<()> {
                // The wire count is untrusted. Grow only as rows decode.
                for _ in 0..self.len()? {
                    push(row(self)?);
                }
                Some(())
            }

            pub fn table<T, A: Allocator>(&mut self, alloc: A, row: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T, A>> {
                let mut rows = Vec::new_in(alloc);
                self.read_table(row, |value| rows.push(value))?;
                Some(rows)
            }

            pub fn items<A: Allocator>(&mut self, alloc: A) -> Option<Vec<ItemKey, A>> {
                self.table(alloc, |r| Some(ItemKey(r.u128()?)))
            }

            pub fn c_statics<A: Allocator>(&mut self, alloc: A) -> Option<Vec<BuiltForeignStatic, A>> {
                self.table(alloc, |r| {
                    let item = ItemKey(r.u128()?);
                    let start = r.u32()?;
                    let len = r.u32()?;
                    let weak = match r.u8()? {
                        0 => false,
                        1 => true,
                        _ => return None,
                    };
                    Some(BuiltForeignStatic { item, start, len, weak })
                })
            }

            pub fn vtable_data<A: Allocator + Copy>(&mut self, alloc: A) -> Option<Vec<(Symbol, Vec<u8, A>), A>> {
                self.table(alloc, |r| {
                    let sym = r.sym()?;
                    let len = r.len()?;
                    Some((sym, Vec::from_slice_in(r.take(len)?, alloc)))
                })
            }

            pub fn declared<A: Allocator + Copy>(&mut self, alloc: A, retain: bool) -> Option<Vec<(ItemKey, Vec<u8, A>), A>> {
                let len = self.len()?;
                let mut rows = Vec::with_capacity_in(if retain { len.min(256) } else { 0 }, alloc);
                for _ in 0..len {
                    let item = ItemKey(self.u128()?);
                    let name_len = self.len()?;
                    let name = self.take(name_len)?;
                    if retain {
                        rows.push((item, Vec::from_slice_in(name, alloc)));
                    }
                }
                Some(rows)
            }
        }
    }
}

/// One function reference in a [`BuiltLir`] body: either a Rust instance symbol or an offset span
/// into [`BuiltLir::c_text`] naming a C extern function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BuiltCallee {
    Symbol(blaze_code::record::Symbol),
    C { start: u32, len: u32 },
}

/// One foreign (`extern`) static in a [`BuiltLir`] body: its item key, offset span into
/// [`BuiltLir::c_text`], and whether it carries `#[linkage = "extern_weak"]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BuiltForeignStatic {
    pub item: ItemKey,
    pub start: u32,
    pub len: u32,
    pub weak: bool,
}

/// One instance lowered to verified LIR with all outside references resolved, before machine-code
/// emission (used by [`export_lto`] for whole-program cross-function inlining and LTO).
pub struct BuiltLir<A: core::alloc::Allocator> {
    pub func: blaze_lir::Func<A>,
    /// Direct function references in `func.refs` order (without soft-float routines appended yet).
    pub funcs: blaze_own::Vec<BuiltCallee, A>,
    /// Static items in `func.refs` order.
    pub statics: blaze_own::Vec<ItemKey, A>,
    /// Foreign (`extern`) statics among `statics`.
    pub c_statics: blaze_own::Vec<BuiltForeignStatic, A>,
    /// Vtable symbols in `func.refs` order.
    pub vtables: blaze_own::Vec<blaze_code::record::Symbol, A>,
    /// Encoded vtable datums needed by `vtables` (and their supertraits).
    pub vtable_data: blaze_own::Vec<(blaze_code::record::Symbol, blaze_own::Vec<u8, A>), A>,
    /// Thread-local items in `func.refs` order.
    pub tls: blaze_own::Vec<ItemKey, A>,
    /// Build-side trap sources for `Op::Unreachable` instructions.
    pub traps: blaze_own::Vec<blaze_code::record::TrapSource, A>,
    /// Concatenated UTF-8 bytes of all C function and C static names referenced by this body.
    pub c_text: blaze_own::Vec<u8, A>,
}

impl<A: core::alloc::Allocator> BuiltLir<A> {
    fn is_dependency_free(&self) -> bool {
        let v = self.func.view();
        self.funcs.is_empty() && self.statics.is_empty() && self.c_statics.is_empty()
            && self.vtables.is_empty() && self.vtable_data.is_empty() && self.tls.is_empty()
            && self.traps.is_empty() && self.c_text.is_empty() && v.refs.is_empty()
            && v.datas.is_empty() && v.data_bytes.is_empty() && v.data_relocs.is_empty()
            && v.data_positions.is_empty() && v.intrinsics.is_empty() && v.asms.is_empty()
            && v.asm_operands.is_empty() && v.asm_pieces.is_empty() && v.asm_text.is_empty()
    }

    /// Resolves `BuiltCallee` at `place` into a [`Callee`] borrowing from `self.c_text`.
    pub fn callee_at(&self, place: u32) -> Option<Callee<'_>> {
        session::callee_at(&self.c_text, &self.funcs, place)
    }

    /// Returns the C static symbol name for `item`, if it is a foreign static.
    pub fn foreign_static_name(&self, item: ItemKey) -> Option<&str> {
        self.foreign_static(item).map(|(name, _)| name)
    }

    /// Returns `(c_name, weak)` for `item`, if it is a foreign static.
    pub fn foreign_static(&self, item: ItemKey) -> Option<(&str, bool)> {
        session::foreign_static(&self.c_text, &self.c_statics, item)
    }

    /// Slices a UTF-8 C symbol name out of `self.c_text`.
    pub fn c_str(&self, start: u32, len: u32) -> Option<&str> {
        session::c_str(&self.c_text, start, len)
    }
}

/// Controls whether [`Maker`] emits full machine-code entries (`Full`) or skips `blaze-emit`
/// throwaway `TierName::Reference` machine-code emission and writes a lightweight `BLZLRS01` stub
/// alongside side-car `BLZLIR03` capture (`LirOnly`, used on cold `--release` AOT walks).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum EmitMode {
    #[default]
    Full,
    LirOnly,
}

/// Optional side-car `BLZLIR03` capture during `BuildSink::Entry` so cold `--release` walks
/// cache pre-LTO LIR across all parallel workers without lowering MIR -> LIR a second time.
struct EntryLirCapture<'e> {
    machine: blaze_tier::Machine,
    shared: blaze_own::SharedAlloc<'static>,
    mode: EmitMode,
    out: &'e mut Option<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>>,
}

impl EntryLirCapture<'_> {
    fn encode(
        &mut self,
        mut owned: BuiltLir<blaze_own::SharedAlloc<'static>>,
        declared: &[Declared<'_>],
        scratch: Alloc<'_>,
        name: impl Fn() -> Named,
    ) -> Result<(), RunError> {
        export_lto::prepare_built_lir_in_place(&mut owned, self.machine, scratch)
            .map_err(|error| RunError::Build { function: name(), error: BuildError::Verify(error), range: None })?;
        let mut bytes = blaze_own::Vec::new_in(self.shared);
        export_lto::encode_built_lir_checked_into(
            &owned, declared.len(), |i| declared.get(i).map(|row| (row.tabled, row.name)), scratch, &mut bytes,
        ).map_err(|error| RunError::CodeRecord {
            function: name(),
            error: CodeRecordError::LirWrite(error),
        })?;
        *self.out = Some(bytes);
        Ok(())
    }
}

/// Transient scheduling evidence. Never attached to a code record, an LTO
/// stub or a polymorphization cache entry.
struct WaveCapture {
    shared: blaze_own::SharedAlloc<'static>,
    calls: Option<blaze_own::Vec<[u8; 32], blaze_own::SharedAlloc<'static>>>,
}

/// Destination for one built instance inside [`run_instance_loop`]: either emit an encoded `CodeStore`
/// entry (optionally also capturing encoded `BLZLIR03` bytes for release LTO), or hand back the
/// verified LIR and resolved reference tables directly.
enum BuildSink<'e, 'a, A: core::alloc::Allocator = Alloc<'a>> {
    Entry {
        entry: &'e mut EntryBuffer<'a>,
        lir_capture: Option<EntryLirCapture<'e>>,
        wave: Option<&'e mut WaveCapture>,
    },
    Lir { alloc: A, out: &'e mut Option<BuiltLir<A>>, declared: Option<&'e mut crate::body_ids::DeclaredList<'a>> },
}

/// How many bodies were checked for a walk's makes: the claim "a run that finds every record
/// checks no body" is read here. A plain counter, owned by the maker and read by the test.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct CheckCount {
    /// `FrontEnd::check_one` calls that handed a body over.
    pub check_one: usize,
    /// Bodies the program held CHECKED when it was constructed (fns with a body, at
    /// construction): today's `Front2Program::new` checks its whole reach there; a lazy program
    /// holds none.
    pub by_construction: usize,
    /// Programs constructed: 0 in a run that found every record.
    pub constructed: usize,
    /// Checked bodies walked to table their async blocks ([`MakerCore::ensure`]): each body
    /// with a closure or an async block is walked once, when its check hands it over
    /// (`CoroutineTable::add`), so this is at most `check_one` (the d106_records test asserts it).
    pub coroutine_walks: usize,
}

/// Polymorphization layout-canonicalization counters for a [`Maker`] session.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct PolyCanonStats {
    /// Generic build requests, bodies built, and builds avoided by record or LIR reuse.
    pub nominal_instances: u64,
    pub canonical_shapes: u64,
    pub dedup_saved: u64,
    /// Generic requests partitioned by pre-lowering outcome, including LIR sinks.
    pub quotient_hits: u64,
    pub quotient_misses: u64,
    pub quotient_ineligible: u64,
    /// Total generic direct-call references inspected for polymorphization canonicalization.
    pub generic_calls: u64,
    /// Generic direct-call references rewritten to a strictly simpler canonical ground instance.
    pub canonicalized_calls: u64,
    /// Identical-layout generic instantiations served from the canonical layout-erased code
    /// record cache without re-lowering MIR -> LIR -> machine code.
    pub shared_hits: u64,
    /// Compiled-entry reuse across the worker cache, shared cache, and persistent backing.
    pub poly_dedup_hits: u64,
    /// Instance builds skipped by compiled-entry reuse.
    pub poly_dedup_saved_items: u64,
    /// Machine emissions avoided after lowering and resolving every relocation.
    /// Separate from pre-lowering hits, which also save the build.
    pub post_lir_hits: u64,
    /// Distinct canonical layout-erased generic instantiations compiled in this maker session.
    pub unique_instances: u64,
    /// Concrete generic instantiations lowered as 2-instruction cold witness trampolines
    /// (Phase 2 ref/Box witness-table generics).
    pub witness_trampolines: u64,
    /// Distinct 1× witness-parameterized generic bodies compiled in this maker session
    /// (`WITNESS_BODY_ITEM`).
    pub unique_witness_bodies: u64,
}

/// A made function at or past this many bytes of code or of estimated frame is reported
/// ([`MakeSizes`]; rule 16: a huge function is a P0 until its profile names it).
pub const MAKE_REPORT_BYTES: u64 = 1 << 20;
/// A make that took at least this long is reported ([`MakeSizes`]).
pub const MAKE_REPORT_TIME: core::time::Duration = core::time::Duration::from_secs(1);

/// What a maker reports its large or slow makes with: the clock the make's times are read on,
/// and where each [`MakeSizes`] goes (the parent prints it, one line to stderr). Handed in at
/// construction ([`Maker::of_roots`] / [`Maker::of_start`]; rule 75: no clock and no output of
/// its own); with `None`, no make is timed and none reported.
#[derive(Clone, Copy)]
pub struct MakeWatch<'n> {
    pub clock: blaze_core::wait::Monotonic,
    pub report: &'n (dyn Fn(&MakeSizes) + Sync),
}

fn noop_make_report(_sizes: &MakeSizes) {}

impl MakeWatch<'static> {
    /// Timed make watch whose report callback is a no-op so `Maker::take_last_make` collects
    /// exact per-function timings for `--stats` without writing raw lines to stderr over a live
    /// inline TUI.
    pub fn silent() -> MakeWatch<'static> {
        MakeWatch { clock: blaze_core::wait::Monotonic::new(), report: &noop_make_report }
    }
}

fn blaze_stats_env_enabled() -> bool {
    use core::sync::atomic::{AtomicU8, Ordering};
    // 0 = uninitialized, 1 = disabled, 2 = enabled.
    static ENABLED: AtomicU8 = AtomicU8::new(0);
    match ENABLED.load(Ordering::Relaxed) {
        1 => false,
        2 => true,
        _ => {
            let enabled = std::env::var_os(blaze_paths::env_vars::BLAZE_STATS)
                .is_some_and(|v| !v.is_empty() && v != "0");
            ENABLED.store(if enabled { 2 } else { 1 }, Ordering::Relaxed);
            enabled
        }
    }
}

/// The slots of a made function of one [`blaze_lir::func::SlotKind`]: how many, and their
/// bytes, as the build wrote them (before the Fast tier's simplify scalarizes any).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct SlotSum {
    pub count: u64,
    pub bytes: u64,
}

/// A make can require several owners. Retain the single slowest type phase.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TypeRecordPeak {
    pub owner: ItemKey,
    pub source: crate::seam::TypeRecordSource,
    pub ns: u64,
    pub rounds: u32,
    pub rounds_ns: u64,
}

/// Successful regular bodies in [`MakeSizes::build`]. Generated shims and
/// dispatch work outside `build_regular_air` contribute only to the total.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct RegularBuild {
    pub count: u64,
    pub checked_to_air: core::time::Duration,
    pub address_scan: core::time::Duration,
    pub stage_b: core::time::Duration,
}

/// Lowering and build sub-phases collected when a [`MakeWatch`] clock is attached.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct LowerBreakdown {
    pub open_names: core::time::Duration,
    pub lower_body: core::time::Duration,
    pub type_record: core::time::Duration,
    pub type_record_count: u64,
    pub type_record_peak: Option<TypeRecordPeak>,
    pub table_facts: core::time::Duration,
    pub fact_adts: core::time::Duration,
    pub fact_heads: core::time::Duration,
    /// Included in fact_heads.
    pub fact_opaque: core::time::Duration,
    pub fact_lang: core::time::Duration,
    pub fact_objects: core::time::Duration,
    pub fact_consts: core::time::Duration,
    pub fact_statics: core::time::Duration,
    pub consts: core::time::Duration,
    pub coro_lay: core::time::Duration,
    pub resolve_refs: core::time::Duration,
    /// Included in resolve_refs, across all attempts.
    pub vtables: core::time::Duration,
    pub seal_reads: core::time::Duration,
    /// Between resolution attempts. Includes checks triggered by missing owners.
    pub ref_fills: core::time::Duration,
    pub ref_retries: u64,
    pub regular: RegularBuild,
}

impl LowerBreakdown {
    fn add_check(&mut self, owner: ItemKey, t: crate::seam::CheckTimings) {
        self.open_names += core::time::Duration::from_nanos(t.open_names_ns);
        self.lower_body += core::time::Duration::from_nanos(t.lower_body_ns);
        self.type_record += core::time::Duration::from_nanos(t.type_record_ns);
        if let Some(source) = t.type_record_source {
            self.type_record_count += 1;
            if self.type_record_peak.map_or(true, |peak| t.type_record_ns > peak.ns) {
                self.type_record_peak = Some(TypeRecordPeak {
                    owner, source, ns: t.type_record_ns, rounds: t.rounds, rounds_ns: t.rounds_ns,
                });
            }
        }
        self.table_facts += core::time::Duration::from_nanos(t.table_facts_ns);
        self.fact_adts += core::time::Duration::from_nanos(t.fact_adts_ns);
        self.fact_heads += core::time::Duration::from_nanos(t.fact_heads_ns);
        self.fact_opaque += core::time::Duration::from_nanos(t.fact_opaque_ns);
        self.fact_lang += core::time::Duration::from_nanos(t.fact_lang_ns);
        self.fact_objects += core::time::Duration::from_nanos(t.fact_objects_ns);
        self.fact_consts += core::time::Duration::from_nanos(t.fact_consts_ns);
        self.fact_statics += core::time::Duration::from_nanos(t.fact_statics_ns);
    }
}

/// One made function's size and time, reported when it is large or slow: its code or its
/// estimated frame at least [`MAKE_REPORT_BYTES`], or its make at least [`MAKE_REPORT_TIME`].
/// Before (tempo t1935d, tempo-precompiles-macros, 3 tests): `syn::ty::parsing::ambig_ty` took
/// 48.9 s to make and its stack probe faulted 13.4 MB into its code (blaze-emit pass/probe.rs
/// places the probing tail after the last instruction), a frame past the 8 MiB main stack,
/// named by no line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MakeSizes {
    /// The fn, by path (its instance's arguments are not named).
    pub function: Named,
    /// LIR blocks.
    pub blocks: u64,
    /// LIR instructions; each numbers a value, so this is the values' count too (blaze-lir
    /// func.rs `View::len`).
    pub insts: u64,
    /// The instructions the build's aggregate copies wrote (blaze-build `Built::copy_insts`).
    pub copy_insts: u64,
    /// Slots by kind: `Temp`, `Named`, `ArgSpill` ([`blaze_lir::func::SlotKind::ALL`]'s order).
    pub slots: [SlotSum; 3],
    /// An ESTIMATE of the frame: the slots' bytes plus 8 per instruction (blaze-emit lib.rs:
    /// every value its own 8-byte cell, a pair's 16; an instruction with no result has none).
    /// blaze-emit does not expose its `frame_bytes`.
    pub frame_estimate: u64,
    /// The entry's bytes (its record, declarations and tables): the code is no longer.
    pub entry_bytes: u64,
    /// The record's code, read from the entry when it is at least [`MAKE_REPORT_BYTES`].
    pub code: CodeSize,
    /// The make's time: the checks and constant pulls before and between builds (`lower`), the
    /// builds (`build`, every try of the instance), the emits (`emit`).
    pub lower: core::time::Duration,
    pub lower_breakdown: LowerBreakdown,
    pub build: core::time::Duration,
    pub emit: core::time::Duration,
}

/// A made function's code, as [`MakeSizes`] reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CodeSize {
    /// The entry is shorter than [`MAKE_REPORT_BYTES`], so the code is too: not read.
    Small,
    /// The record's instruction bytes and its whole code (instructions and their data).
    Read { insts: u64, bytes: u64 },
    /// The entry just made did not read back (code_records.rs `EntryView::read`'s words).
    Unread(Box<str>),
}

impl core::fmt::Display for CodeSize {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            CodeSize::Small => f.write_str("under the entry's length"),
            CodeSize::Read { insts, bytes } => write!(f, "{bytes} B ({insts} B instructions)"),
            CodeSize::Unread(why) => write!(f, "not read: the entry did not read back: {why}"),
        }
    }
}

impl core::fmt::Display for MakeSizes {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let [t, n, a] = self.slots;
        write!(
            f,
            "blaze make: large or slow fn `{}`: lir blocks {}, insts {} (= values), copy insts {}; slots temp {} ({} B), named {} ({} B), arg-spill {} ({} B); frame estimate {} B (slots + 8 B per value; not blaze-emit's frame_bytes); entry {} B, code {}; make lower {:?}, build {:?}, emit {:?} (rule 16)",
            self.function, self.blocks, self.insts, self.copy_insts, t.count, t.bytes, n.count, n.bytes, a.count, a.bytes, self.frame_estimate, self.entry_bytes, self.code, self.lower, self.build, self.emit,
        )?;
        if self.lower > core::time::Duration::ZERO {
            let b = self.lower_breakdown;
            write!(
                f,
                " [lower: open_names {:?}, lower_body {:?}, type_record {:?}, table_facts {:?} (adts {:?}, heads {:?} including opaque {:?}, lang {:?}, objects {:?}, consts {:?}, statics {:?}), consts {:?}, coro_lay {:?}, resolve_refs {:?}]",
                b.open_names, b.lower_body, b.type_record, b.table_facts,
                b.fact_adts, b.fact_heads, b.fact_opaque, b.fact_lang, b.fact_objects, b.fact_consts, b.fact_statics,
                b.consts, b.coro_lay, b.resolve_refs,
            )?;
        }
        Ok(())
    }
}

/// The sizes of a made function, before its times: [`MakeSizes`] less `lower`, `build` and
/// `emit`, read from the built function and its entry.
#[derive(Clone, Debug)]
struct MadeSizes {
    function: Named,
    blocks: u64,
    insts: u64,
    copy_insts: u64,
    slots: [SlotSum; 3],
    frame_estimate: u64,
    entry_bytes: u64,
    code: CodeSize,
}

/// A borrowed function and reference directory for phase 2. A cold AIR plan, an owned
/// per-function LIR body, and a stashed coroutine body all resolve names through this view.
#[derive(Clone, Copy)]
struct BuiltRef<'b, 'f> {
    body: CodeBody<'b, 'f>,
    refs: &'b [Instance],
    statics: &'b [ItemKey],
    thread_locals: &'b [ItemKey],
    vtables: &'b [VtableRef],
    traps: &'b [blaze_code::record::TrapSource],
    copy_insts: u64,
}

impl<'b, 'f> BuiltRef<'b, 'f> {
    fn of<A: core::alloc::Allocator>(built: &'b blaze_build::Built<A>) -> Self {
        Self {
            body: CodeBody::Lir(built.func.verified()),
            refs: &built.refs,
            statics: &built.statics,
            thread_locals: &built.thread_locals,
            vtables: &built.vtables,
            traps: &built.traps,
            copy_insts: built.copy_insts,
        }
    }

    fn of_air(
        body: CodeBody<'b, 'f>,
        refs: &'b [Instance],
        statics: &'b [ItemKey],
        thread_locals: &'b [ItemKey],
        vtables: &'b [VtableRef],
    ) -> Self {
        Self {
            body,
            refs,
            statics,
            thread_locals,
            vtables,
            traps: &[],
            copy_insts: 0,
        }
    }
}

/// Warm per-worker bump-frame memory retained across `Frame::reset()` calls (4 MiB = 2 chunks).
/// Ordinary functions fit inside this with zero syscalls; mega-functions expand on demand up to
/// `blaze_mem::frame::FRAME_RESERVE` (4 GiB virtual reservation) and immediately return excess
/// chunks/spans to the OS when the function finishes.
const FN_FRAME_TRIM_KEEP: usize = 4 << 20;

/// RAII guard that resets a worker's per-function bump [`blaze_mem::Frame`] in O(1) on exit
/// (success, error, or unwind) and trims excess blocks after mega-functions.
struct ResetOnDrop<'f>(&'f mut blaze_mem::Frame);

impl Drop for ResetOnDrop<'_> {
    fn drop(&mut self) {
        self.0.reset();
        if self.0.committed() > FN_FRAME_TRIM_KEEP {
            self.0.trim(FN_FRAME_TRIM_KEEP);
        }
    }
}

impl MadeSizes {
    /// The sizes of `built` and its entry `made`. The entry is read (`EntryView::read`) only
    /// when it is at least [`MAKE_REPORT_BYTES`] long: its code is no longer than it.
    fn of(function: Named, built: BuiltRef<'_, '_>, made: &[u8]) -> MadeSizes {
        let (blocks, insts, slot_rows) = match built.body {
            CodeBody::PreparedAir(air) => {
                let plan = air.plan();
                (u64::from(plan.blocks()), u64::from(plan.insts()), plan.slots())
            }
            CodeBody::Lir(func) => {
                let view = func.view();
                (u64::try_from(view.blocks()).unwrap_or(u64::MAX), u64::try_from(view.len()).unwrap_or(u64::MAX), view.slots)
            }
        };
        let mut slots = [SlotSum::default(); 3];
        for s in slot_rows {
            use blaze_lir::func::SlotKind;
            if let Some(slot) = SlotKind::from_byte(s.kind)
                .and_then(|k| SlotKind::ALL.iter().position(|&x| x == k))
                .and_then(|at| slots.get_mut(at))
            {
                slot.count += 1;
                slot.bytes += u64::from(s.size);
            }
        }
        let frame_estimate = slots.iter().map(|s| s.bytes).sum::<u64>() + 8 * insts;
        let entry_bytes = u64::try_from(made.len()).unwrap_or(u64::MAX);
        let code = if entry_bytes < MAKE_REPORT_BYTES || made.starts_with(crate::body_ids::LIR_STUB_MAGIC) {
            CodeSize::Small
        } else {
            match crate::code_records::EntryView::read(made) {
                Ok(e) => CodeSize::Read { insts: u64::from(e.insts), bytes: u64::try_from(e.record.code().len()).unwrap_or(u64::MAX) },
                Err(why) => CodeSize::Unread(std::format!("{why}").into_boxed_str()),
            }
        };
        MadeSizes { function, blocks, insts, copy_insts: built.copy_insts, slots, frame_estimate, entry_bytes, code }
    }

    /// Whether a make of these sizes, `took` long, is reported.
    fn reported(&self, took: core::time::Duration) -> bool {
        let code = match self.code {
            CodeSize::Read { bytes, .. } => bytes,
            CodeSize::Small => 0,
            CodeSize::Unread(_) => self.entry_bytes,
        };
        code >= MAKE_REPORT_BYTES || self.frame_estimate >= MAKE_REPORT_BYTES || took >= MAKE_REPORT_TIME
    }
}

/// The current make's times and last sizes, kept by [`Work`] while one instance is made.
#[derive(Clone, Debug, Default)]
struct MakeTimes {
    build: core::time::Duration,
    emit: core::time::Duration,
    lower_breakdown: LowerBreakdown,
    last: Option<MadeSizes>,
}

/// Work at the lazy program's body boundary for this run. An initial lowering counts
/// when it produces a body. Declarations and requests for other instances of that body
/// add none. The other two counters count calls.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LoweringCounts {
    pub bodies_lowered: u64,
    pub lower_again: u64,
    pub forks: u64,
    /// Where the bodies' checked columns came from, by a typing that counts them ([`ByKind`]);
    /// `None` for one that does not ([`SecondCheck`], [`FromRecord`]) or before a make.
    pub typing: Option<TypingCounts>,
}

impl core::fmt::Display for LoweringCounts {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "bodies lowered {}, lower_again calls {}, forks {}", self.bodies_lowered, self.lower_again, self.forks)?;
        match self.typing {
            Some(typing) => write!(f, "; {typing}"),
            None => Ok(()),
        }
    }
}

/// The bodies a run handed over by where their checked columns came from ([`ByKind`]): read
/// from the record `check` kept, or checked by the run, by kind (lazy typed.rs `RunChecked`).
/// The run's closing line: "N bodies read from records, M checked by the run (kinds: …)".
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct TypingCounts {
    pub read: u64,
    /// By `RunChecked::index`.
    pub checked: [u64; crate::front2::program::lazy::typed::RunChecked::ALL.len()],
}

impl TypingCounts {
    /// Every body the run checked itself, of any kind.
    pub fn checked_by_run(&self) -> u64 {
        self.checked.iter().sum()
    }
}

impl core::fmt::Display for TypingCounts {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} bodies read from records, {} checked by the run (kinds:", self.read, self.checked_by_run())?;
        let mut none = true;
        for (kind, &n) in crate::front2::program::lazy::typed::RunChecked::ALL.iter().zip(&self.checked) {
            if n > 0 {
                write!(f, "{} {} {n}", if none { "" } else { "," }, kind.name())?;
                none = false;
            }
        }
        if none {
            write!(f, " none")?;
        }
        write!(f, ")")
    }
}

impl CheckCount {
    /// Every check the makes cost.
    pub fn all(&self) -> usize {
        self.check_one + self.by_construction
    }
}

/// THE TYPING SEAM (D163 part 2, rule 78): where the make takes a body's checked columns from.
/// [`SecondCheck`] checks the body here (today's production: the check `blaze check` made is
/// done a second time); [`FromRecord`] reads what the check kept and never checks (D159 "one
/// body record"; a gap is a typed refusal naming the body, never a second check). Both lower
/// the body here and table it the same way (lazy fill.rs `check_one_key_by`), so the oracle
/// ([`Twin`]) holds them to byte-equal entries.
///
/// THE FLIP: production's typing is the one line in blaze-cli run_parent.rs `maker` that hands
/// `SecondCheck` to `Maker::of_roots` (and the `Front::Maker` type naming it), which becomes
/// `FromRecord(<the check's typed records>)` once the check keeps them.
pub trait Typing<P: FrontEnd> {
    /// Fn `key`'s row and checked body, as the seam's [`FrontEnd::check_one`] answers.
    fn check_one(&mut self, program: &mut P, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError>;
    /// The bodies handed over by where their columns came from, for a typing that counts them
    /// ([`ByKind`]); `None` for one that does not.
    fn counts(&self) -> Option<TypingCounts>;
}

/// The body checked in the make, a second time (the seam's own `check_one`).
#[derive(Clone, Copy, Debug, Default)]
pub struct SecondCheck;

impl<P: FrontEnd> Typing<P> for SecondCheck {
    fn check_one(&mut self, program: &mut P, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError> {
        program.check_one(key)
    }

    fn counts(&self) -> Option<TypingCounts> {
        None
    }
}

/// The body's checked columns read from the check's record `R` (lazy typed.rs), never checked
/// in the make. Only the lazy program answers it: the one program the record walk makes.
pub struct FromRecord<R>(pub R);

impl<'n, S: crate::front2::program::lazy::PositionSource<'n>, R: crate::front2::program::lazy::typed::TypedRecords> Typing<crate::front2::program::lazy::LazyProgram<'n, S>> for FromRecord<R> {
    fn check_one(&mut self, program: &mut crate::front2::program::lazy::LazyProgram<'n, S>, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError> {
        program.check_one_typed(key, &mut self.0)
    }

    fn counts(&self) -> Option<TypingCounts> {
        None
    }
}

/// THE TYPING BY KIND (D163 part 2, D197 root 1): each body's checked columns from the record
/// `check` kept (lazy typed.rs `KeptBodies`), read with no checker round; a body of a kind
/// `check` keeps no record for yet (`RunChecked`) checked here, as the only check it gets,
/// counted by kind. A gap in a kind that has records is the program's typed refusal naming the
/// body (`LazyRefusal::Typed`), never a check in its place (rule 3).
pub struct ByKind<K> {
    pub kept: K,
    counts: TypingCounts,
}

impl<K> ByKind<K> {
    pub fn new(kept: K) -> ByKind<K> {
        ByKind { kept, counts: TypingCounts::default() }
    }

    /// The bodies handed over so far, by where their columns came from.
    pub fn counts(&self) -> TypingCounts {
        self.counts
    }
}

impl<'n, S: crate::front2::program::lazy::PositionSource<'n>, K: crate::front2::program::lazy::typed::KeptBodies> Typing<crate::front2::program::lazy::LazyProgram<'n, S>> for ByKind<K> {
    fn check_one(&mut self, program: &mut crate::front2::program::lazy::LazyProgram<'n, S>, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError> {
        use crate::front2::program::lazy::typed::{BodySource, Given};
        // A world record is already resident. Do not fetch or publish it again.
        let made = if program.world().and_then(|world| world.checked_row(key)).is_some_and(|row| row.body_len != 0) {
            program.check_one(key)?
        } else {
            match self.kept.source(key) {
                Ok(BodySource::Run(kind)) => {
                    let made = program.check_one(key)?;
                    if let Some((_, ref checked)) = made {
                        *self.counts.checked.get_mut(kind.index()).ok_or(RunError::OneBody {
                            key, why: "checked body kind outside the typing counters",
                        })? += 1;
                        self.kept.keep_checked(key, kind, checked);
                    }
                    return Ok(made);
                }
                Ok(BodySource::Read(checked)) => program.check_one_typed(key, &mut Given { key, got: Some(Ok(checked)) })?,
                Err(gap) => return program.check_one_typed(key, &mut Given { key, got: Some(Err(gap)) }),
            }
        };
        if made.is_some() {
            self.counts.read += 1;
        }
        Ok(made)
    }

    fn counts(&self) -> Option<TypingCounts> {
        Some(self.counts)
    }
}

/// The run's tables that [`Bodies`] owns, kept between instances.
struct Tables {
    closures: ClosureTable,
    coroutines: Coroutines,
    const_at: ConstTable<'static>,
}

impl Tables {
    /// Keep table ownership here across every retry, including a refusal from the operation.
    fn with_bodies<R>(
        slot: &mut Option<Self>,
        checked: &[Option<Checked<'static>>],
        work: &mut Work,
        alloc: Alloc<'_>,
        run: impl FnOnce(&Bodies<'_>, &mut Work) -> R,
    ) -> Option<R> {
        let Self { closures, coroutines, const_at } = slot.take()?;
        let bodies = Bodies {
            target: super::native_target(work.isa),
            checked, closures, coroutines, const_at, alloc,
            overflow: work.overflow, ub: work.ub, panic: work.panic,
        };
        let result = run(&bodies, work);
        *slot = Some(Self { closures: bodies.closures, coroutines: bodies.coroutines, const_at: bodies.const_at });
        Some(result)
    }
}

/// What lives across instances besides the checked bodies.
struct Work {
    alloc: Alloc<'static>,
    isa: Isa,
    overflow: OverflowChecks,
    /// What `ub_checks()` is: the records' key's debug assertions (`Maker::new`).
    ub: blaze_build::UbChecks,
    /// The program's panic strategy: the records' key's (`Maker::new`).
    panic: blaze_build::Panic,
    langs: BackLangs,
    ground: PortableTys<'static>,
    layouts: Layouts<Alloc<'static>>,
    /// Each coroutine instance built, its three functions waiting for their instances.
    stash: Vec<BuiltParts, Global>,
    needs: Needs<'static>,
    /// Whether a made instance touched a thread-local: the program then needs the getter's
    /// and ender's records (code_records.rs `RecordRun::getter`/`ender`).
    thread_locals: bool,
    /// The program's compiler_builtins soft-float routines as instances, found lazily on the
    /// first function whose LIR actually mentions an `f16`/`f128` value (or on explicit
    /// `Maker::bind_routines` for LTO export) so typical programs never open `compiler_builtins`
    /// or walk `names.linked(roots)` during [`MakerState::new`].
    routines: core::cell::OnceCell<crate::front2::builtins_shim::Bound>,
    /// The clock a make is timed on ([`MakeWatch::clock`]); `None`: no make is timed or
    /// reported.
    clock: Option<blaze_core::wait::Monotonic>,
    /// The instance being made: its builds' and emits' times, and its last build's sizes.
    times: MakeTimes,
    /// The last make's sizes and timing (populated whenever `clock` is `Some`), for profiling
    /// summaries (`Maker::take_last_make`) and large/slow threshold reporting
    /// ([`MakeWatch::report`]).
    last_make: Option<MakeSizes>,
    /// Whether `last_make` crossed the large/slow reporting threshold (`MAKE_REPORT_BYTES` or
    /// `MAKE_REPORT_TIME`) and has not yet been reported via [`MakerState::take_report`].
    last_make_reportable: bool,
    /// The questions the build being made asked ([`Asking`]): cleared as each build starts,
    /// so a build made again after a retry keeps only its own answers (a lazy front's default
    /// `repr` before a head was made is never kept), then sealed into the entry's read list
    /// (code_reads.rs).
    reads: ReadLog<'static>,
    /// Phase 2's reusable per-round read log (cleared each round without freeing capacity, then
    /// absorbed into `reads` once Phase 2 finishes with no gaps).
    ref_reads: ReadLog<'static>,
    /// The read-list answers found holding this run, by question ([`verify_instance`]): a
    /// question many found entries ask is asked of the front end once.
    answers: Answers<'static>,
    /// Per-`MakerState` memoization cache for pure ground-type queries (`normalize`,
    /// `adt_drop_impl`, `resolve`) keyed by interned IDs in `self.ground`. Sits below `Recorded` /
    /// `Asking` so every build's `ReadLog` is unchanged.
    query_cache: core::cell::RefCell<QueryCache>,
    /// Per-`MakerState` cache of propagated polymorphization [`ParamUse`] summaries per generic
    /// callee, backed by [`SharedLazyFront`] across parallel workers when available.
    poly_cache: Covariant<'static, CapMap<ItemKey, PolyCached>>,
    /// Canonical layout-erased code-entry cache keyed by sink, item, shape and tier so
    /// identical-layout generic instantiations skip MIR -> LIR lowering and emission.
    poly_entries: Covariant<'static, CapMap<PolyEntryKey, CachedPolyEntry>>,
    // One interner per sink. A shape shares compilation work, never a walk
    // row, symbol or JIT slot, even when a later caller takes its address.
    shapes: [ShapeDeduper<'static, Alloc<'static>>; 4],
    shape_lir: Covariant<'static, CapMap<(usize, OptTier, bool), blaze_lir::VerifiedFunc<Alloc<'static>>>>,
    /// Worker-local, fixed-ISA entries. Only the machine prefix survives the tile.
    post_lir: Covariant<'static, CapMap<usize, (ContentId, EntryBuffer<'static>)>>,
    builder_meta: Option<Builder>,
    checked_body_digest: Option<ContentId>,
    last_poly_artifact: Option<PolyCanonicalArtifact>,
    /// Active read-list plant (Rule 23 planted-bug tests); non-`None` bypasses `poly_entries`.
    read_plant: ReadPlant,
    /// Byte offset where the trailing read-list section began in the last emitted entry.
    last_entry_prefix_len: Option<usize>,
    /// Session-wide polymorphization canonicalization counters.
    poly_stats: PolyCanonStats,
    /// Session-wide live [`blaze_emit::opt::direct_isel::DirectFastIselSink`] cold AArch64 hit/unsupported counters.
    direct_isel_stats: DirectIselCounters,
    /// Whether full depth-4 BFS callee-side interprocedural polymorphization (`compute_poly_summary`
    /// with speculative `try_ensure`) is permitted when `interproc_poly_mode_for` also allows it.
    /// Disabled by default on production makers (`Maker::of_roots` / `Maker::of_start`), which run
    /// zero-`try_ensure` `InterprocPolyMode::WitnessFree` (`Unused`/`OpaquePtr`) + O(1)
    /// `drop_in_place` + depth-0 local summaries (`poly_entries`) by default.
    interproc_poly: bool,
}

/// Maximum canonical layout-erased entries retained per worker epoch in [`Work::poly_entries`]
/// (Rule 18: strictly bounded memory; hitting the cap still writes identical merged read trailers
/// so output remains 100% deterministic under Rule 25).
const MAX_POLY_ENTRIES: usize = 4096;

/// Cache key for [`Work::poly_entries`]: separates full machine-code entries (`0`),
/// full + LIR capture entries (`1`), and `LirOnly` stub + LIR entries (`2`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct PolyEntryKey {
    variant: u8,
    capture: Option<blaze_tier::Machine>,
    item: ItemKey,
    shape_key: PolyShapeKey,
    opt_tier: OptTier,
}

/// Cached canonical layout-erased code entry (split before its trailing read list) so
/// identical-layout generic instantiations reuse the exact compiled code while merging each
/// concrete instantiation's own read-list rows (Rules 4, 21, 25).
struct CachedPolyEntry {
    /// Session-only representative. Never persist a dense worker ID.
    shape: blaze_build::shape_mono::CanonicalShapeId,
    artifact: Option<PolyCanonicalArtifact>,
    prefix: Covariant<'static, CapVec<u8>>,
    reads: Covariant<'static, CapVec<ReadRow<'static>>>,
    lir: Option<OwnedVec<'static, u8>>,
}

/// Cached propagated polymorphization summary for one generic function item.
struct PolyCached {
    usage: Covariant<'static, CapVec<crate::front2::poly_canon::ParamUse>>,
    /// Sorted, deduped transitive analyzed callees (including self) whose body text + signature
    /// contributed to `usage`. Empty when `!can_canon` (no `PolyBodyText` read needed).
    deps: Covariant<'static, CapVec<ItemKey>>,
    /// Sorted, deduped ADTs whose definitions / drop impls contributed to `usage`. Empty when
    /// `!can_canon`.
    adt_deps: Covariant<'static, CapVec<ItemKey>>,
    /// `true` iff at least one parameter has `level() != CanonLevel::Concrete`.
    can_canon: bool,
    /// `true` iff this item's body was actually analyzed (not merely skipped during callee-side
    /// canonicalization on a `SharedLazyFront`).
    analyzed: bool,
}

/// Compact stack-inline argument list key for [`QueryCache::normalize`] (99%+ of projections have
/// <= 4 arguments, avoiding heap allocation on every lookup).
enum SmallArgs {
    Inline { len: u8, buf: [PTy; 4] },
    Heap(Covariant<'static, CompactVec<PTy>>),
}

impl SmallArgs {
    fn of(args: &[PTy], alloc: Alloc<'static>) -> Self {
        if let Ok(len @ 0..=4) = u8::try_from(args.len()) {
            let mut buf = [PTy(0); 4];
            if let Some(dst) = buf.get_mut(..args.len()) {
                dst.copy_from_slice(args);
            }
            SmallArgs::Inline { len, buf }
        } else {
            with alloc = alloc {
                SmallArgs::Heap(Covariant::new(CompactVec::from_slice(args), alloc))
            }
        }
    }

    fn as_slice(&self) -> &[PTy] {
        match self {
            SmallArgs::Inline { len, buf } => buf.split_at(usize::from(*len).min(buf.len())).0,
            SmallArgs::Heap(args) => args.as_slice(),
        }
    }
}

impl PartialEq for SmallArgs {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for SmallArgs {}

impl core::hash::Hash for SmallArgs {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        core::hash::Hash::hash(self.as_slice(), state);
    }
}

/// Worker-local cached per-ADT [`AdtParamUse`] summary mirrored from `SharedLazyFront::adt_param_use`.
struct CachedAdtParamUse {
    uses: Covariant<'static, CapVec<crate::front2::poly_canon::AdtParamUse>>,
    has_drop_impl: bool,
    adt_deps: Covariant<'static, CapVec<ItemKey>>,
}

/// Names belong to one maker's append-only ground table. The same callee can
/// be reached by several bodies and by every retry of one body. Only the
/// context-free encoding is invariant. Witness names also include the caller.
struct RefIndex {
    names: Covariant<'static, CapMap<(ItemKey, List), (blaze_code::record::Symbol, usize, usize)>>,
    bytes: Covariant<'static, CapVec<u8>>,
    vtables: Covariant<'static, CapMap<VtableRef, blaze_code::record::Symbol>>,
}

/// Memoization cache for pure ground-type front-end queries over `Work::ground`.
pub(super) struct QueryCache {
    alloc: Alloc<'static>,
    normalize: Covariant<'static, CapMap<(ItemKey, blaze_typeck::Name, SmallArgs), blaze_build::NormStep>>,
    opaque_hidden: Covariant<'static, CapMap<(ItemKey, SmallArgs), PTy>>,
    drop_impl: Covariant<'static, CapMap<ItemKey, Option<ItemKey>>>,
    resolve: Covariant<'static, CapMap<(ItemKey, List), ((ItemKey, List), Option<usize>)>>,
    resolve_reads: Covariant<'static, CapVec<ReadLog<'static>>>,
    refs: RefIndex,
    track_caller: Covariant<'static, CapMap<ItemKey, bool>>,
    poly_body_text: Covariant<'static, CapMap<ItemKey, Option<ContentId>>>,
    poly_walk_plan: Covariant<'static, CapMap<ItemKey, crate::front2::poly_canon::WitnessFreePlan<'static>>>,
    adt_param_use: Covariant<'static, CapMap<ItemKey, CachedAdtParamUse>>,
}

impl QueryCache {
    pub(super) fn new_in(alloc: Alloc<'static>) -> Self {
        Self {
            alloc,
            normalize: Covariant::new(CapMap::new(), alloc),
            opaque_hidden: Covariant::new(CapMap::new(), alloc),
            drop_impl: Covariant::new(CapMap::new(), alloc),
            resolve: Covariant::new(CapMap::new(), alloc),
            resolve_reads: Covariant::new(CapVec::new(), alloc),
            refs: RefIndex {
                names: Covariant::new(CapMap::new(), alloc),
                bytes: Covariant::new(CapVec::new(), alloc),
                vtables: Covariant::new(CapMap::new(), alloc),
            },
            track_caller: Covariant::new(CapMap::new(), alloc),
            poly_body_text: Covariant::new(CapMap::new(), alloc),
            poly_walk_plan: Covariant::new(CapMap::new(), alloc),
            adt_param_use: Covariant::new(CapMap::new(), alloc),
        }
    }

    /// A supertable relocation, its datum and the caller directory all name
    /// the same ground forest. Keep only the symbol across attempts. Layout,
    /// method selection and their reads still belong to the current attempt.
    fn table_symbol(
        &mut self, table: VtableRef, ground: PTys<'_>, scratch: Alloc<'_>,
    ) -> Result<blaze_code::record::Symbol, crate::symbols::SymbolError> {
        if let Some(&symbol) = self.refs.vtables.get().0.get(&table) {
            return Ok(symbol);
        }
        let symbol = vtable_symbol(table, ground, scratch)?;
        with alloc = self.alloc { let _prior = self.refs.vtables.insert(table, symbol); }
        Ok(symbol)
    }

    fn remember_drop_impl(&mut self, adt: ItemKey, found: Option<ItemKey>) {
        with alloc = self.alloc {
            self.drop_impl.insert(adt, found);
        }
    }

    /// Replay the exact read for a successful generic answer. Empty argument
    /// lists have no type forest to walk, so don't retain a log for them.
    fn remember_resolve(
        &mut self, called: Instance, found: (ItemKey, List), ground: PTys<'_>, scratch: Alloc<'_>, log: &ReadLog<'_>,
    ) {
        let read = if found.1 == List::EMPTY {
            log.ask_resolve(called, Ok(found), ground, scratch);
            None
        } else {
            let answer = ReadLog::new(ReadPlant::None, self.alloc);
            answer.ask_resolve(called, Ok(found), ground, scratch);
            log.absorb(&answer);
            // A malformed list may refer beyond today's ground table. The
            // current build must fail, but never memoize that failed read.
            if answer.is_empty() {
                return;
            }
            let index = self.resolve_reads.len();
            with alloc = self.alloc { self.resolve_reads.push(answer); }
            Some(index)
        };
        with alloc = self.alloc {
            self.resolve.insert((called.item, called.args), (found, read));
        }
    }
}

/// Recorded first refusal of `ensure_one` for a key so a speculative failure (`compute_poly_summary`,
/// `verify_instance`) or repeated demand never calls `check_one` a second time (AGENTS.md: no
/// retries; propagate the original refusal).
enum FailedEnsure {
    /// Original typed refusal captured from a speculative `try_ensure`, ready to be returned
    /// verbatim on the first non-speculative `ensure`.
    Pending(RunError),
    /// Original refusal already returned to a non-speculative caller; its rendered message and
    /// scope are retained so any further demand on a shared `MakerState` still reports the
    /// original failure without re-invoking `check_one`.
    Reported(Covariant<'static, CapString>, crate::scope::Scope),
}

/// Results that remain valid across instances of the same checked body.
#[derive(Clone, Copy, Default)]
struct BodyScans {
    /// Only complete, opaque-free walks with no external owners are stable.
    owners_complete: bool,
    /// Both the generic and plain constant scans succeeded with no sites.
    no_const_sites: bool,
}

/// Cross-instance state of a [`MakerState`], kept disjoint from [`MakerState::fn_frame`] so
/// per-function scratch borrowed from `fn_frame` never conflicts with `&mut MakerCore` methods
/// (`ensure`, `pull_constants`, etc.) while the borrow checker statically guarantees nothing
/// stored in `MakerCore` borrows from `fn_frame`.
struct MakerCore {
    /// Each fn key asked of `check_one`: the fn's index, `None` when it had no body.
    asked: Covariant<'static, CapMap<ItemKey, Option<usize>>>,
    /// First refusal of `ensure_one` per failing key, never retried.
    failed: Covariant<'static, CapMap<ItemKey, FailedEnsure>>,
    /// Fn `i`'s checked body, `None` until asked (or with none): what [`Bodies`] reads.
    checked: Covariant<'static, CapVec<Option<Checked<'static>>>>,
    body_scans: Covariant<'static, CapVec<BodyScans>>,
    tables: Option<Tables>,
    work: Work,
}

/// One maker's state over program `P` (made with the program, on the first miss).
pub struct MakerState {
    core: MakerCore,
    /// Dedicated per-worker resettable bump arena for one function's transient build, LIR,
    /// optimization, emission, and entry-sealing scratch, reset in O(1) after every function.
    fn_frame: blaze_mem::Frame,
}

/// Outcome of phase 1 before reference resolution and emission.
enum BuiltPhase<'f> {
    Coroutine { at: usize, part: usize },
    PreparedAir(blaze_build::PreparedAirStageB<'f>),
    Air(blaze_build::AirStageB<Alloc<'f>, blaze_build::sink_bridge::PlainLir<Alloc<'f>>>),
    Generated(blaze_build::Built<Alloc<'f>>),
}

/// Phase 1 step outcome.
enum Phase1<'f> {
    Built(BuiltPhase<'f>),
    /// The lay of a coroutine state met owner fn `.0` not checked yet (lay_states.rs
    /// `Lay::Unchecked`): check it, then build again.
    Check(ItemKey),
    /// One or more coroutines laid for this build need their owner's constants pulled
    /// (lay_states.rs `Lay::PullConstants`): pull them, then build again.
    PullConstants(Covariant<'f, CapVec<(ItemKey, List)>>),
}

/// Different kinds of gaps can name the same item. Deduplicate by kind
/// without scanning all earlier refusals for every new reference.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum RefGapKey {
    Object(ItemKey),
    Untabled(ItemKey),
    Owner(Option<ItemKey>, ItemKey),
    Poly(ItemKey),
}

/// The missing row can differ from the shim instance shown on failure. Keep
/// the first instance in the append-only ground table. Only an unrecoverable
/// gap needs to look up paths and print the caller and callee type trees.
struct MissingHead {
    key: ItemKey,
    callee: Instance,
    gap: crate::callee_shown::CalleeGap,
}

impl MissingHead {
    fn refusal<P: FrontEnd>(&self, program: &P, i: usize, at: List, ground: PTys<'_>) -> RunError {
        with_name(program, i, |function| callee_refusal(program, function, at, self.callee, self.gap, ground))
    }
}

/// Missing facts collected in a single Phase 2 sweep across all `built.refs` and `built.vtables`.
struct RefGaps<'f> {
    seen: Covariant<'f, CapSet<RefGapKey>>,
    first_ask: Option<RunError>,
    missing_objects: Covariant<'f, CapVec<(ItemKey, RunError)>>,
    untabled: Covariant<'f, CapVec<MissingHead>>,
    /// Unchecked opaque/closure/coroutine owners discovered while resolving Phase 2 refs/vtables.
    unchecked_owners: Covariant<'f, CapVec<(Option<ItemKey>, ItemKey, RunError)>>,
    /// Generic callees needing a propagated polymorphization summary (`compute_poly_summary`).
    need_poly: Covariant<'f, CapVec<ItemKey>>,
}

impl<'f> RefGaps<'f> {
    fn record_untabled(&mut self, key: ItemKey, callee: Instance, gap: crate::callee_shown::CalleeGap) {
        with alloc = self.untabled.get().1 {
            if self.seen.insert(RefGapKey::Untabled(key)) {
                self.untabled.push(MissingHead { key, callee, gap });
            }
        }
    }

    fn record(&mut self, error: RunError, scratch: Alloc<'f>) -> Result<(), RunError> {
        if asks_again(&error) {
            self.first_ask.get_or_insert(error);
        } else if let Some(t) = object_missing(&error) {
            with alloc = scratch {
                if self.seen.insert(RefGapKey::Object(t)) {
                    self.missing_objects.push((t, error));
                }
            }
        } else if let Some((opaque, owner)) = unchecked_owner_of(&error) {
            with alloc = scratch {
                if self.seen.insert(RefGapKey::Owner(opaque, owner)) {
                    self.unchecked_owners.push((opaque, owner, error));
                }
            }
        } else {
            return Err(error);
        }
        Ok(())
    }

    fn new_in(alloc: Alloc<'f>) -> Self {
        Self {
            seen: Covariant::new(CapSet::new(), alloc),
            first_ask: None,
            missing_objects: Covariant::new(CapVec::new(), alloc),
            untabled: Covariant::new(CapVec::new(), alloc),
            unchecked_owners: Covariant::new(CapVec::new(), alloc),
            need_poly: Covariant::new(CapVec::new(), alloc),
        }
    }

    fn is_empty(&self) -> bool {
        self.first_ask.is_none()
            && self.missing_objects.is_empty()
            && self.untabled.is_empty()
            && self.unchecked_owners.is_empty()
            && self.need_poly.is_empty()
    }
}

/// Phase 2 step outcome (reference resolution, vtable assembly, and emission).
enum Phase2<'f> {
    Done,
    Needs(RefGaps<'f>),
}

fn tables_gone(key: ItemKey) -> RunError {
    RunError::OneBody { key, why: "the maker's tables were left taken by an earlier failed step (make_one.rs `MakerState::tables`)" }
}

/// Whether `view` mentions any `f16` or `f128` scalar, vector, compound member, or signature
/// parameter whose legalization can call a `compiler_builtins` [`blaze_lir::legalize::SoftFloat`]
/// routine.
pub(crate) fn func_needs_soft_float(view: &blaze_lir::View<'_>) -> bool {
    use blaze_lir::ty::{Scalar, Ty};
    let is_soft = |bits: u16| matches!(Ty(bits).elem(), Scalar::F16 | Scalar::F128);
    view.tys.iter().any(|&bits| is_soft(bits))
        || view.compound_tys.iter().any(|&bits| is_soft(bits))
        || view.sig_params.iter().any(|p| is_soft(p.ty))
}

impl MakerState {
    /// Build a static datum or TLS template using the same ground names as code entries.
    pub fn static_entry<P: FrontEnd>(
        &mut self,
        program: &P,
        value: &crate::seam::SeamData,
        kind: StaticItem,
        template: bool,
    ) -> Result<EntryBuffer<'static>, crate::code_records::statics::StaticRecordError> {
        let alloc = self.core.work.alloc;
        self.core.static_entry_with_vtables(program, value, kind, template, &[], &[], &[], alloc)
    }

    /// The state for `program`, before its first instance. Refuses a front end that evaluates
    /// constants for the whole program only (`evaluates_at_args` false), naming `first`.
    pub fn new<P: FrontEnd>(program: &P, first: ItemKey, isa: Isa, overflow: OverflowChecks, ub: blaze_build::UbChecks, panic: blaze_build::Panic, alloc: Alloc<'static>) -> Result<MakerState, RunError> {
        if !program.evaluates_at_args() {
            return Err(RunError::OneBody {
                key: first,
                why: "this front end evaluates its constants for the whole program (run.rs `eval_consts`); the record walk takes one that evaluates each at its arguments (front2)",
            });
        }
        let fn_frame = blaze_mem::Frame::new(blaze_mem::Tag::Codegen).map_err(|_| RunError::OneBody {
            key: first,
            why: "could not create per-function bump frame (make_one.rs `MakerState::new`)",
        })?;
        let langs = BackLangs::of(program)?;
        let empty: &[Option<Checked<'static>>] = &[];
        let tables = Tables {
            closures: ClosureTable::new(alloc),
            coroutines: Coroutines::of(program, empty, alloc),
            const_at: ConstTable::new_in(Alloc::global()),
        };
        let ground = PortableTys::new_in(alloc);
        let work = Work {
            alloc,
            isa,
            overflow,
            ub,
            panic,
            langs,
            ground,
            layouts: super::native_layouts(isa, alloc),
            stash: Vec::new_in(Global),
            needs: Needs::new_in(Alloc::global()),
            thread_locals: false,
            routines: core::cell::OnceCell::new(),
            clock: None,
            times: MakeTimes::default(),
            last_make: None,
            last_make_reportable: false,
            reads: ReadLog::new(ReadPlant::None, alloc),
            ref_reads: ReadLog::new(ReadPlant::None, alloc),
            answers: Answers::new_in(alloc),
            query_cache: core::cell::RefCell::new(QueryCache::new_in(alloc)),
            poly_cache: Covariant::new(CapMap::new(), alloc),
            poly_entries: Covariant::new(CapMap::new(), alloc),
            shapes: core::array::from_fn(|_| ShapeDeduper::new_in(alloc)),
            shape_lir: Covariant::new(CapMap::new(), alloc),
            post_lir: Covariant::new(CapMap::new(), alloc),
            builder_meta: None,
            checked_body_digest: None,
            last_poly_artifact: None,
            read_plant: ReadPlant::None,
            last_entry_prefix_len: None,
            poly_stats: PolyCanonStats::default(),
            direct_isel_stats: DirectIselCounters::default(),
            interproc_poly: true,
        };
        let core = MakerCore {
            asked: Covariant::new(CapMap::new(), alloc),
            failed: Covariant::new(CapMap::new(), alloc),
            checked: Covariant::new(CapVec::new(), alloc),
            body_scans: Covariant::new(CapVec::new(), alloc),
            tables: Some(tables),
            work,
        };
        Ok(MakerState { core, fn_frame })
    }

    /// The read-list tests' planted bug (code_reads.rs `ReadPlant`, rule 23): every build after
    /// this records with `plant`.
    pub fn plant_reads(&mut self, plant: ReadPlant) {
        self.core.work.read_plant = plant;
        self.core.work.reads = ReadLog::new(plant, self.core.work.alloc);
        self.core.work.poly_entries.clear();
        self.core.work.shape_lir.clear();
        self.core.work.post_lir.clear();
        self.core.work.shapes = core::array::from_fn(|_| ShapeDeduper::new_in(self.core.work.alloc));
    }

    /// Times every later make on `clock`, and keeps a large or slow one's [`MakeSizes`] for
    /// [`MakerState::take_report`].
    pub fn time_on(&mut self, clock: blaze_core::wait::Monotonic) {
        self.core.work.clock = Some(clock);
    }

    /// Enables or disables Phase 2 callee-side interprocedural polymorphization (`compute_poly_summary`
    /// depth-4 BFS) for this maker state.
    pub fn set_interproc_poly(&mut self, enabled: bool) {
        self.core.work.interproc_poly = enabled;
    }

    /// The last make's report, when it was large or slow ([`MakeSizes`]); taken once.
    pub fn take_report(&mut self) -> Option<MakeSizes> {
        if self.core.work.last_make_reportable {
            self.core.work.last_make_reportable = false;
            self.core.work.last_make.take()
        } else {
            None
        }
    }

    /// Reports the last make's [`MakeSizes`] once if it crossed the large/slow threshold, leaving
    /// `last_make` intact for [`MakerState::take_last_make`].
    fn report_if_large_or_slow(&mut self, enabled: bool, watch: Option<MakeWatch<'_>>) {
        if (enabled || blaze_stats_env_enabled()) && self.core.work.last_make_reportable {
            self.core.work.last_make_reportable = false;
            if let (Some(watch), Some(sizes)) = (watch, self.core.work.last_make.as_ref()) {
                (watch.report)(sizes);
            }
        }
    }

    /// Takes the last compiled function's [`MakeSizes`] (populated whenever `clock` is set),
    /// regardless of whether it crossed the large/slow reporting threshold.
    pub fn take_last_make(&mut self) -> Option<MakeSizes> {
        self.core.work.last_make_reportable = false;
        self.core.work.last_make.take()
    }

    /// Polymorphization canonicalization counters recorded by this worker state.
    pub fn poly_stats(&self) -> PolyCanonStats {
        self.core.work.poly_stats
    }

    fn set_builder_meta(&mut self, builder: Builder) {
        self.core.work.builder_meta = Some(builder);
    }

    /// Cold AArch64 [`blaze_emit::opt::direct_isel::DirectFastIselSink`] hit/unsupported counters.
    pub fn direct_isel_stats(&self) -> DirectIselCounters {
        self.core.work.direct_isel_stats
    }

    #[cfg(test)]
    fn ensure<P: FrontEnd, T: Typing<P>>(&mut self, program: &mut P, typing: &mut T, key: ItemKey, checks: &mut CheckCount) -> Result<Option<usize>, RunError> {
        let MakerState { core, fn_frame } = self;
        let fn_guard = ResetOnDrop(fn_frame);
        let fn_erased = blaze_own::Erased::new(&*fn_guard.0);
        core.ensure(program, typing, key, checks, fn_erased.handle())
    }
}

impl MakerCore {
    fn with_bodies<R>(
        &mut self,
        key: ItemKey,
        alloc: Alloc<'_>,
        run: impl FnOnce(&Bodies<'_>, &mut Work) -> R,
    ) -> Result<R, RunError> {
        Tables::with_bodies(&mut self.tables, self.checked.as_slice(), &mut self.work, alloc, run)
            .ok_or_else(|| tables_gone(key))
    }

    /// [`MakerState::static_entry`] carrying the resolved vtable symbols, declared instances and
    /// datums built for any `DataTarget::Vtable` words in `value`, allocating output and scratch
    /// in `out_alloc`.
    fn static_entry_with_vtables<'a, P: FrontEnd>(
        &mut self,
        program: &P,
        value: &crate::seam::SeamData,
        kind: StaticItem,
        template: bool,
        vtable_syms: &[(blaze_build::vtable::VtableKey, blaze_code::record::Symbol)],
        extra_declared: &[Declared<'_>],
        carried_vtables: &[VtableDatum<'_>],
        out_alloc: Alloc<'a>,
    ) -> Result<EntryBuffer<'a>, crate::code_records::statics::StaticRecordError> {
        use crate::code_records::statics::{StaticFnTarget, make_static_entry_with_targets, make_template_entry_with_targets};

        let ground = &mut self.work.ground;
        let fn_target = |key| {
            let Some(mut instance) = program.const_fn_instance(key, ground, out_alloc) else {
                return Ok(None);
            };
            if let Some(fi) = program.fn_index(instance.item) {
                let f = program.function(fi).ok_or(crate::symbols::SymbolError::NotGround { what: "missing static function row" })?;
                if f.kind == FnKind::Foreign {
                    return Ok(Some(StaticFnTarget::Foreign { symbol: f.symbol, weak: false }));
                }
            }
            if program.track_caller(instance.item) == Some(true) {
                instance = blaze_build::reify_shim_instance(instance, ground).map_err(|_| crate::symbols::SymbolError::TableFull)?;
            }
            let view = ground.view();
            let tabled = static_fn_tabled(program, instance, view);
            let mut name = Covariant::new(CapVec::new(), out_alloc);
            with alloc = out_alloc { encode_instance_into(instance.item, instance.args, view, &mut name) }?;
            Ok(Some(StaticFnTarget::Instance { tabled, name }))
        };
        let vtable_target = |key| Ok(vtable_syms.iter().find(|&&(k, _)| k == key).map(|&(_, sym)| sym));
        let foreign_static = |k| {
            program.foreign_static(k).map(|cname| {
                let weak = program.static_item(k).is_some_and(|st| st.extern_weak);
                (cname, weak)
            })
        };
        if template {
            make_template_entry_with_targets(value, kind, fn_target, vtable_target, foreign_static, extra_declared, carried_vtables, out_alloc)
        } else {
            make_static_entry_with_targets(value, kind, fn_target, vtable_target, foreign_static, extra_declared, carried_vtables, out_alloc)
        }
    }

    /// Fn `key` checked, once a run: its index, `None` when the front end has no body for it.
    /// A newly checked body with a closure or an async block re-makes the closure and coroutine
    /// tables over the bodies checked so far. Every OTHER fn whose closure a checked body's
    /// types hold is checked too, before this returns (its closure's facts are in its body):
    /// by a work list, each owner once.
    fn ensure<P: FrontEnd, T: Typing<P>>(&mut self, program: &mut P, typing: &mut T, key: ItemKey, checks: &mut CheckCount, scratch: Alloc<'_>) -> Result<Option<usize>, RunError> {
        let first = self.ensure_one(program, typing, key, checks)?;
        self.ensure_owners(program, typing, key, checks, scratch)?;
        Ok(first)
    }

    fn ensure_owners<P: FrontEnd, T: Typing<P>>(&mut self, program: &mut P, typing: &mut T, key: ItemKey, checks: &mut CheckCount, scratch: Alloc<'_>) -> Result<(), RunError> {
        self.follow_owners(
            program, key, scratch,
            |core, program, owner| core.ensure_one(program, typing, owner, checks),
            |_, _, err| err,
        )
    }

    /// Both modes visit the same owners in the same order. Only the speculative walk
    /// must save a limit refusal under the owner it could not check.
    fn follow_owners<P: FrontEnd, E>(
        &mut self,
        program: &mut P,
        key: ItemKey,
        scratch: Alloc<'_>,
        mut check: impl FnMut(&mut Self, &mut P, ItemKey) -> Result<Option<usize>, E>,
        on_limit: impl FnOnce(&mut Self, ItemKey, RunError) -> E,
    ) -> Result<(), E> {
        let Some(&Some(i)) = self.asked.get().0.get(&key) else { return Ok(()) };
        if self.body_scans.as_slice().get(i).is_some_and(|scan| scan.owners_complete) {
            return Ok(());
        }
        let mut todo = guard(CapVec::new(), scratch);
        let scanned = with alloc = scratch {
            self.owners_named(&*program, key, i, &mut todo.0)
        };
        let complete = match scanned {
            Ok(value) => value,
            Err(error) => return Err(on_limit(self, key, error)),
        };
        if todo.0.is_empty() {
            if complete {
                let Some(scan) = self.body_scans.as_mut_slice().get_mut(i) else {
                    return Err(on_limit(self, key, RunError::OneBody { key, why: "missing owner scan row" }));
                };
                scan.owners_complete = true;
            }
            return Ok(());
        }
        // A speculative walk A -> B -> C can leave B checked when C refuses.
        // Break cycles locally. A checked row need not have a complete walk,
        // and replacing B must not leave a cached transitive answer on A.
        let mut seen = guard(CapSet::new(), scratch);
        let mut steps = 0;
        while let Some(owner) = todo.0.pop() {
            if owner == key || !(with alloc = scratch { seen.0.insert(owner) }) {
                continue;
            }
            let row = match self.asked.get().0.get(&owner).copied() {
                Some(row) => row,
                None => {
                    steps += 1;
                    if steps > MOST_OWNERS {
                        let err = RunError::OneBody { key, why: "more closure owners named than the most one ensure follows" };
                        return Err(on_limit(self, owner, err));
                    }
                    check(self, program, owner)?
                }
            };
            if let Some(row) = row {
                if !self.body_scans.as_slice().get(row).is_some_and(|scan| scan.owners_complete) {
                    let scanned = with alloc = scratch {
                        self.owners_named(&*program, owner, row, &mut todo.0)
                    };
                    if let Err(error) = scanned {
                        return Err(on_limit(self, owner, error));
                    }
                }
            }
        }
        Ok(())
    }

    /// Each fn other than `key` whose check `key`'s checked body's rooted types read, pushed on
    /// `todo` (in deterministic rooted walk order): a closure's owner (its facts are in its
    /// body), and an `impl Trait` type's defining fn (the seam's `opaque_of`: its hidden type is
    /// in that fn's check, front2/coroutines.rs `opaque_hidden`), an `async fn`'s future among
    /// them. A lazy front may acquire an opaque definer later, so only a complete
    /// walk without opaque nodes is stable across instances.
    fn owners_named<P: FrontEnd>(&self, program: &P, key: ItemKey, i: usize, todo: &mut CapVec<ItemKey>) -> Result<bool, RunError> using alloc: Alloc<'_> {
        let Some(Some(done)) = self.checked.as_slice().get(i) else { return Ok(false) };
        let exec = published_exec(program, i, done)?;
        let mut roots = guard(CapVec::new(), alloc);
        let mut lists = guard(CapVec::new(), alloc);
        collect_checked_ty_roots(&exec, &mut roots.0, &mut lists.0);
        let mut has_opaque = false;
        let complete = walk_ty_roots(done.types.view(), roots.0.as_slice(), lists.0.as_slice(), alloc, |n| {
            let owner = match n {
                PNode::Closure { owner, .. } | PNode::Coroutine { owner, .. } => owner,
                // The fn that defines it (an alias's is its `#[define_opaque]` fn); an alias
                // whose definer is not found is left to the build, which refuses it by name
                // (front2/coroutines.rs `opaque_hidden`).
                PNode::Opaque(opaque, _) => {
                    has_opaque = true;
                    let Some(Ok(owner)) = program.opaque_definer(opaque) else { return };
                    owner
                }
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_)
                | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Future(..)
                | PNode::Param(_) | PNode::Alias { .. } | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. }
                | PNode::ExAuto(_) | PNode::Foreign(_) => return,
            };
            if owner != key {
                with alloc = alloc { todo.push(owner); }
            }
        });
        Ok(complete && !has_opaque)
    }

    /// Speculative [`Self::ensure`] used where a refusal must not immediately fail the root
    /// caller (`compute_poly_summary`). Records the first refusal under the
    /// failing key so any subsequent non-speculative [`Self::ensure`] replays that exact refusal
    /// without calling `check_one` a second time.
    fn try_ensure<P: FrontEnd, T: Typing<P>>(&mut self, program: &mut P, typing: &mut T, key: ItemKey, checks: &mut CheckCount, scratch: Alloc<'_>) -> Result<Option<usize>, ()> {
        let first = self.try_ensure_one(program, typing, key, checks)?;
        self.follow_owners(
            program, key, scratch,
            |core, program, owner| core.try_ensure_one(program, typing, owner, checks),
            |core, owner, err| {
                with alloc = core.work.alloc {
                    core.failed.insert(owner, FailedEnsure::Pending(err));
                }
            },
        )?;
        Ok(first)
    }

    fn record_reported_failure(&mut self, key: ItemKey, err: &RunError) {
        let mut msg = Covariant::new(CapString::new(), self.work.alloc);
        with alloc = self.work.alloc {
            format_into(&mut msg, format_args!("{err}"));
            self.failed.insert(key, FailedEnsure::Reported(msg, err.scope()));
        }
    }

    fn take_prior_failure(&mut self, key: ItemKey) -> Option<RunError> {
        let entry = (&mut *self.failed).get_mut(&key)?;
        match entry {
            FailedEnsure::Pending(_) => {
                let mut msg = Covariant::new(CapString::new(), self.work.alloc);
                let mut scope = crate::scope::Scope::One;
                if let FailedEnsure::Pending(err) = entry {
                    with alloc = self.work.alloc {
                        format_into(&mut msg, format_args!("{err}"));
                    }
                    scope = err.scope();
                }
                match core::mem::replace(entry, FailedEnsure::Reported(msg, scope)) {
                    FailedEnsure::Pending(err) => Some(err),
                    FailedEnsure::Reported(..) => None,
                }
            }
            FailedEnsure::Reported(msg, scope) => Some(RunError::PriorEnsureFailure {
                key,
                first: msg.as_str().into(),
                scope: *scope,
            }),
        }
    }

    /// Runs the one-shot `ensure_one` body for `key`, assuming `key` is neither in `self.asked`
    /// nor in `self.failed`.
    fn ensure_one_fresh<P: FrontEnd, T: Typing<P>>(&mut self, program: &mut P, typing: &mut T, key: ItemKey, checks: &mut CheckCount) -> Result<Option<usize>, RunError> {
        // A ctor has no body to check: its row is made, and its instance built as a fn
        // ([`build_lir_phase`]'s ctor arm).
        // The trait's `Clone::clone`, `From::from`, `FnPtr::*`, and `Fn*::call*` have no body
        // either: their language-given shims table canonically at the trait method's own head row
        // ([`build_lir_phase`]; clone_shim.rs `language_clone` / `language_fn_ptr`, fn_shim.rs).
        if program.ctor_of(key).is_some()
            || program.lang_trait_fn(LangItem::Clone, "clone") == Some(key)
            || program.lang_trait_fn(LangItem::From, "from") == Some(key)
            || crate::clone_shim::is_language_fn_ptr_item(program, key)
            || crate::fn_shim::is_fn_trait_method(program, key)
        {
            let at = program.head_row(key)?;
            with alloc = self.work.alloc { self.asked.insert(key, at); }
            return Ok(at);
        }
        // Populate head facts first so a tuple/unit struct ctor whose ADT has not yet been
        // visited (e.g. when callers came from the verified code cache) is registered in
        // `ctor_of` instead of being sent to `check_one` as a body-bearing fn.
        let head_at = program.head_row(key)?;
        if program.ctor_of(key).is_some() {
            with alloc = self.work.alloc { self.asked.insert(key, head_at); }
            return Ok(head_at);
        }
        // The body's checked columns by the typing seam: checked again, or read (`Typing`).
        let got = typing.check_one(program, key);
        if self.work.clock.is_some() {
            self.work.times.lower_breakdown.add_check(key, program.take_check_timings());
        }
        let got = got?;
        let at = match got {
            None => None,
            Some((i, done)) => {
                self.register_checked_row(&*program, key, i, done, checks)?;
                Some(i)
            }
        };
        with alloc = self.work.alloc { self.asked.insert(key, at); }
        Ok(at)
    }

    /// [`MakerCore::ensure`] of one key, owners not followed.
    ///
    /// Never calls `check_one` twice for the same key: if an earlier speculative `try_ensure`
    /// refused `key`, replays that original refusal directly instead of retrying.
    fn ensure_one<P: FrontEnd, T: Typing<P>>(&mut self, program: &mut P, typing: &mut T, key: ItemKey, checks: &mut CheckCount) -> Result<Option<usize>, RunError> {
        if let Some(&at) = self.asked.get().0.get(&key) {
            return Ok(at);
        }
        if let Some(err) = self.take_prior_failure(key) {
            return Err(err);
        }
        match self.ensure_one_fresh(program, typing, key, checks) {
            Ok(at) => Ok(at),
            Err(err) => {
                self.record_reported_failure(key, &err);
                Err(err)
            }
        }
    }

    /// Speculative [`Self::ensure_one`]: records the first refusal in `self.failed` and returns
    /// `Err(())` without propagating it immediately or retrying on subsequent calls.
    fn try_ensure_one<P: FrontEnd, T: Typing<P>>(&mut self, program: &mut P, typing: &mut T, key: ItemKey, checks: &mut CheckCount) -> Result<Option<usize>, ()> {
        if let Some(&at) = self.asked.get().0.get(&key) {
            return Ok(at);
        }
        if self.failed.contains_key(&key) {
            return Err(());
        }
        match self.ensure_one_fresh(program, typing, key, checks) {
            Ok(at) => Ok(at),
            Err(err) => {
                with alloc = self.work.alloc { self.failed.insert(key, FailedEnsure::Pending(err)); }
                Err(())
            }
        }
    }

    /// Stores `done` at row `i` and refreshes the closure and coroutine tables if the body
    /// declares any closures or async blocks. Shared by `ensure_one` and on-demand generic
    /// `inline for` specialization (`register_specialized`).
    fn register_checked_row<P: FrontEnd>(&mut self, program: &P, key: ItemKey, i: usize, done: Checked<'static>, checks: &mut CheckCount) -> Result<(), RunError> {
        checks.check_one += 1;
        let end = i.checked_add(1).ok_or(RunError::OneBody { key, why: "checked body row overflow" })?;
        with alloc = self.work.alloc {
            while self.checked.len() < program.fn_count().max(end) {
                self.checked.push(None);
            }
            self.body_scans.resize(self.checked.len(), BodyScans::default());
        }
        // A newly registered body, including an inline-for specialization, starts unscanned.
        *self.body_scans.as_mut_slice().get_mut(i)
            .ok_or(RunError::OneBody { key, why: "missing body scan row" })? = BodyScans::default();
        {
            let exec = published_exec(program, i, &done)?;
            if !exec.checked().closures.is_empty() || blaze_build::coroutines_in(&exec).next().is_some() {
                let tables = self.tables.as_mut().ok_or_else(|| tables_gone(key))?;
                // This body's closures, one row each ([`ClosureTable::add`]): the table is
                // never re-made over the bodies checked before.
                let sig = program.sig(i).ok_or_else(|| missing_row(i))?;
                tables.closures.add(&exec, sig.parent_count + sig.own_count, self.work.alloc);
                // This body's async blocks, one row each (front2/coroutines.rs
                // `CoroutineTable::add`): the table is never re-made over the bodies checked
                // before, so each checked body is walked once (counted).
                checks.coroutine_walks += 1;
                tables.coroutines.table.add(program, i, &done, self.work.alloc);
                // The library's async items, read again with the rows made so far: before the
                // first check a lazy front end has no `Poll` row yet, so `MakerState::new`'s
                // reading is `None` (front2/coroutines.rs `async_items`).
                tables.coroutines.items = crate::front2::coroutines::async_items(program);
                tables.coroutines.poll = crate::front2::coroutines::future_poll(program);
            }
        }
        *self.checked.as_mut_slice().get_mut(i)
            .ok_or(RunError::OneBody { key, why: "missing checked body row" })? = Some(done);
        Ok(())
    }

    /// Registers a newly created generic `inline for` specialization row `spec_i` (synthetic
    /// key `spec_key`) and ensures any external closure or opaque owners its checked types name.
    fn register_specialized<P: FrontEnd, T: Typing<P>>(
        &mut self,
        program: &mut P,
        typing: &mut T,
        spec_key: ItemKey,
        spec_i: usize,
        done: Checked<'static>,
        checks: &mut CheckCount,
        scratch: Alloc<'_>,
    ) -> Result<(), RunError> {
        with alloc = self.work.alloc { let _prior = self.asked.insert(spec_key, Some(spec_i)); }
        self.register_checked_row(&*program, spec_key, spec_i, done, checks)?;
        self.ensure_owners(program, typing, spec_key, checks, scratch)
    }
}

/// Reification records a selected fn item. Closure coercion records `call_once` at the
/// closure type, whose body belongs to the item that contains the closure expression.
pub(super) fn static_fn_tabled<P: FrontEnd>(program: &P, mut instance: Instance, ground: blaze_typeck::PTys<'_>) -> ItemKey {
    for _ in 0..8 {
        let Some(target) = blaze_build::vtable_shim_of(instance, ground) else {
            break;
        };
        instance = target;
    }
    if let Some(target) = blaze_build::reify_shim_of(instance, ground) {
        return target.item;
    }
    if let Some(target) = blaze_build::mono_outline_of(instance, ground) {
        return target.owner;
    }
    if let Some(target) = blaze_build::witness_body_of(instance, ground) {
        return target.owner;
    }
    if let Ok([first, _]) = ground.list(instance.args) {
        if let Some(closure) = blaze_build::closure_of(ground, *first) {
            let (lang, name) = crate::front2::langs::fn_trait_method(blaze_build::FnTrait::FnOnce);
            if program.lang_trait_fn(lang, name) == Some(instance.item) {
                return closure.owner;
            }
        }
    }
    instance.item
}

/// Makes ONE instance: `name` (symbols.rs `encode_instance_into` bytes), tabled as fn `tabled`;
/// appends its entry (code_records.rs `make_entry`) to `entry`. The one generic step of D106:
/// every front end behind the seam is made through it (rule 78). `typing`: where each body's
/// checked columns come from ([`Typing`]).
pub fn make_instance<P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    state: &mut MakerState,
    checks: &mut CheckCount,
    tabled: ItemKey,
    name: &[u8],
    entry: &mut EntryBuffer<'_>,
) -> Result<(), RunError> {
    let sink = BuildSink::<Alloc<'_>>::Entry { entry, lir_capture: None, wave: None };
    make_instance_timed(program, typing, state, checks, tabled, name, sink, None)
}

/// Time either sink through the same lowering loop. A supplied tile is reset by
/// the worker after the call, outside the maker's borrow.
fn make_instance_timed<P: FrontEnd, T: Typing<P>, A: core::alloc::Allocator + Copy>(
    program: &mut P,
    typing: &mut T,
    state: &mut MakerState,
    checks: &mut CheckCount,
    tabled: ItemKey,
    name: &[u8],
    mut sink: BuildSink<'_, '_, A>,
    tile: Option<Alloc<'_>>,
) -> Result<(), RunError> {
    let made_from = state.core.work.clock.map(|c| {
        program.set_clock(c);
        let _ = program.take_check_timings();
        c.now()
    });
    state.core.work.times = MakeTimes::default();
    state.core.work.last_make = None;
    state.core.work.last_make_reportable = false;
    if let Some(scratch) = tile {
        run_instance_loop(program, typing, &mut state.core, scratch, checks, tabled, name, &mut sink)?;
    } else {
        let MakerState { core, fn_frame } = state;
        let fn_guard = ResetOnDrop(fn_frame);
        let fn_erased = blaze_own::Erased::new(&*fn_guard.0);
        run_instance_loop(program, typing, core, fn_erased.handle(), checks, tabled, name, &mut sink)?;
    }
    finish_make_timing(&mut state.core, made_from);
    Ok(())
}

/// Records the make's [`MakeSizes`] (rule 16): its times split, with checks and constant pulls
/// (`lower`) being what builds and emits leave of the whole, and marks whether it crossed the
/// large/slow threshold.
fn finish_make_timing(core: &mut MakerCore, made_from: Option<core::time::Duration>) {
    if let (Some(c), Some(from)) = (core.work.clock, made_from) {
        let took = c.now().saturating_sub(from);
        let times = core::mem::take(&mut core.work.times);
        if let Some(last) = times.last {
            let reportable = last.reported(took);
            let MadeSizes { function, blocks, insts, copy_insts, slots, frame_estimate, entry_bytes, code } = last;
            let lower = took.saturating_sub(times.build).saturating_sub(times.emit);
            core.work.last_make = Some(MakeSizes {
                function,
                blocks,
                insts,
                copy_insts,
                slots,
                frame_estimate,
                entry_bytes,
                code,
                lower,
                lower_breakdown: times.lower_breakdown,
                build: times.build,
                emit: times.emit,
            });
            core.work.last_make_reportable = reportable;
        }
    }
}

/// Shared instance-lowering loop for both [`make_instance`] (entry emission) and
/// [`Maker::build_lir`] (LIR extraction for export LTO). All per-function transient data
/// allocates in `fn_alloc` (the worker tile or [`MakerState::fn_frame`]).
#[expect(clippy::too_many_arguments, reason = "The shared lowering loop takes its explicit worker state and output sink")]
fn run_instance_loop<'a, 'f, P: FrontEnd, T: Typing<P>, A: core::alloc::Allocator + Copy>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    fn_alloc: Alloc<'f>,
    checks: &mut CheckCount,
    tabled: ItemKey,
    name: &[u8],
    sink: &mut BuildSink<'_, 'a, A>,
) -> Result<(), RunError> {
    core.work.last_poly_artifact = None;
    if tabled == blaze_build::vtable::VWT_ENUM_TAG_ITEM {
        let synthetic = || Named { path: Box::from("vwt_enum_tag"), at: At { file: 0, place: 0 } };
        let (item, args) = decode_instance(name, &mut core.work.ground, fn_alloc)
            .map_err(|e| RunError::CodeRecord { function: synthetic(), error: CodeRecordError::Symbol(e) })?;
        let tag = blaze_build::vtable::VwtEnumTag::of(Instance { item, args }, core.work.ground.view())
            .ok_or_else(|| RunError::Build {
                function: synthetic(),
                error: BuildError::Malformed { what: "invalid value witness enum tag instance" },
                range: None,
            })?;
        match sink {
            BuildSink::Lir { out, alloc, .. } => {
                let out_alloc = *alloc;
                let built = tag.build(out_alloc)
                    .map_err(|error| RunError::Build { function: synthetic(), error, range: None })?;
                **out = Some(session::leaf_in(built.func.verified(), out_alloc));
            }
            BuildSink::Entry { entry, lir_capture, .. } => {
                let built = tag.build(fn_alloc)
                    .map_err(|error| RunError::Build { function: synthetic(), error, range: None })?;
                if let Some(cap) = lir_capture.as_mut() {
                    let owned = session::leaf_in(built.func.verified(), cap.shared);
                    cap.encode(owned, &[], fn_alloc, &synthetic)?;
                }
                let names = InstanceNames {
                    funcs: &[],
                    statics: &[],
                    c_statics: &[],
                    vtables: &[],
                    tls: &[],
                };
                let mut declared = Covariant::new(CapVec::new(), fn_alloc);
                core.work.reads.clear();
                let read_list = core.work.reads.seal(&mut core.work.ground, fn_alloc)
                    .map_err(|error| RunError::CodeRecord { function: synthetic(), error: CodeRecordError::Reads(error) })?;
                let (made, _) = make_entry_with_vtables_tracked(
                    built.func.verified(),
                    &names,
                    &mut [],
                    crate::front2::builtins_shim::Routines::NONE,
                    &mut declared,
                    &read_list,
                    &[],
                    core.work.isa,
                    fn_alloc,
                )
                .map_err(|error| RunError::CodeRecord { function: synthetic(), error })?;
                with alloc = entry.get().1 { entry.extend_from_slice(&made) };
            }
        }
        return Ok(());
    }
    // The bodies this ONE instance reads: its fn's, and each owner its name holds.
    let Some(i) = core.ensure(program, typing, tabled, checks, fn_alloc)? else {
        return Err(RunError::OneBody { key: tabled, why: "the record walk reached an instance of a fn the front end holds no checked body for" });
    };
    let (item, args) = decode_instance(name, &mut core.work.ground, fn_alloc).map_err(|e| with_name(program, i, |function| RunError::CodeRecord { function, error: CodeRecordError::Symbol(e) }))?;
    let instance = Instance { item, args };
    // Ensure closure/coroutine owners, opaque definers, `dyn` object tables, fn-item heads, and
    // enclosing `#[track_caller]` site heads BEFORE `prepare_poly_instance_reuse`: layout-erasure
    // in `poly_arg_info` queries `world.closure` / `layout_of` on `instance.args`, which requires
    // every closure/opaque owner in `instance.args` to be filed in `store.closures` / `store.hidden`
    // first (prevents `Gap::ForeignClosure` on pass-through generics like `IntoIterator::into_iter`).
    ensure_instance_held_args(program, typing, core, fn_alloc, checks, tabled, instance)?;
    // Check canonical layout-erased code record cache BEFORE lowering/building/emitting an
    // identical-layout generic instantiation (e.g. `f<*const u8>` vs `f<*const u64>`, `Option<&A>`
    // vs `Option<&B>`). `BuildSink::Lir` applies the exact same LIR-signature-invariant
    // `rep_instance` canonicalization as `BuildSink::Entry` so Tier-1 opt `LowerAndOptimize`
    // emits the identical `Outside::Func` callee set declared by Tier-0 `-O0` (preventing
    // undeclared `G<T>` symbols / `Failure::Unresolved`).
    let poly_sink = match &*sink {
        BuildSink::Lir { .. } => PolySink::Lir,
        BuildSink::Entry { lir_capture: None, .. } => PolySink::Entry(0, None),
        BuildSink::Entry { lir_capture: Some(cap), .. } => {
            let variant = match cap.mode {
                EmitMode::Full => 1,
                EmitMode::LirOnly => 2,
            };
            PolySink::Entry(variant, Some(cap.machine))
        }
    };
    let concrete = witness_specialization_context(name).is_some();
    let tier = core.work.builder_meta.map_or(crate::code_records::EMITTING, |builder| builder.tier);
    let opt_tier = OptTier::for_build(tier, concrete);
    let poly_plan = prepare_poly_instance_reuse(
        program, typing, core, checks, i, tabled, instance, (poly_sink, opt_tier), fn_alloc,
    )?;
    let generic = instance.item == tabled && instance.args != List::EMPTY;
    let mut save_leaf = None;
    if let PolyReusePlan::CanonicalLir { shape, .. } = &poly_plan {
        let key = (*shape, opt_tier, matches!(sink, BuildSink::Lir { declared: Some(_), .. }));
        if let Some(func) = core.work.shape_lir.get().0.get(&key) {
            let BuildSink::Lir { out, alloc, .. } = sink else {
                return Err(RunError::OneBody { key: tabled, why: "shape LIR reuse requires a LIR sink" });
            };
            **out = Some(session::leaf_in(func.verified(), *alloc));
            core.work.poly_stats.nominal_instances += 1;
            core.work.poly_stats.dedup_saved += 1;
            core.work.poly_stats.quotient_hits += 1;
            return Ok(());
        }
        save_leaf = Some(key);
    }
    let witness_trampoline = if !concrete && matches!(poly_sink, PolySink::Entry(0 | 1, _))
        && matches!(poly_plan, PolyReusePlan::Direct { .. })
    {
        prepare_witness_trampoline_plan(program, core, i, tabled, instance, fn_alloc)?
    } else {
        None
    };
    let (instance, pending_poly_cache, count_unique_after) = match poly_plan {
        PolyReusePlan::Hit { entry: hit, extra_reads } => {
            let BuildSink::Entry { entry, lir_capture, .. } = sink else {
                return Err(RunError::OneBody { key: tabled, why: "canonical entry reuse requires an entry sink" });
            };
            let start = entry.len();
            let from_shared = matches!(&hit, PolyCodeHit::Shared(_));
            let (result, artifact) = match hit {
                PolyCodeHit::Local(key) => {
                    let cached = core.work.poly_entries.get().0.get(&key).ok_or(RunError::OneBody {
                        key: tabled,
                        why: "the selected canonical entry is missing from the worker cache",
                    })?;
                    with alloc = entry.get().1 { entry.extend_from_slice(cached.prefix.as_slice()) };
                    copy_poly_lir(lir_capture.as_mut(), cached.lir.as_ref().map(|bytes| bytes.as_slice()));
                    let result = with alloc = fn_alloc {
                        write_merged_read_trailer(poly_read_rows(cached.reads.as_slice()), &extra_reads, entry)
                    };
                    (result, cached.artifact.clone())
                }
                PolyCodeHit::Shared(cached) => {
                    with alloc = entry.get().1 { entry.extend_from_slice(cached.prefix.as_slice()) };
                    copy_poly_lir(lir_capture.as_mut(), cached.lir.as_ref().map(|bytes| bytes.as_slice()));
                    let result = with alloc = fn_alloc {
                        write_merged_read_trailer(cached.reads.iter().map(|(q, a)| (q.as_slice(), *a)), &extra_reads, entry)
                    };
                    (result, cached.artifact.clone())
                }
            };
            result.map_err(|error| with_name(program, i, |function| RunError::CodeRecord { function, error }))?;
            if lir_capture.as_ref().is_some_and(|cap| cap.out.is_none()) {
                return Err(RunError::OneBody { key: tabled, why: "canonical entry lacks the requested LIR sidecar" });
            }
            // Only a shared hit can introduce TLS this worker has never seen.
            if from_shared && !core.work.thread_locals {
                let bytes = entry.as_slice().get(start..).ok_or(RunError::OneBody {
                    key: tabled, why: "shared entry starts past the emitted buffer",
                })?;
                let invalid = |error| with_name(program, i, |function| RunError::CodeRecord {
                    function, error: CodeRecordError::Entry(error),
                });
                let mark = |_| core.work.thread_locals = true;
                if bytes.starts_with(crate::body_ids::LIR_STUB_MAGIC) {
                    crate::body_ids::LirStubView::read(bytes).map_err(invalid)?.each_thread_local(mark);
                } else {
                    EntryView::read(bytes).map_err(invalid)?.each_thread_local(mark);
                }
            }
            core.work.last_poly_artifact = artifact;
            core.work.poly_stats.nominal_instances += 1;
            core.work.poly_stats.dedup_saved += 1;
            core.work.poly_stats.quotient_hits += 1;
            core.work.poly_stats.shared_hits += 1;
            core.work.poly_stats.poly_dedup_hits += 1;
            core.work.poly_stats.poly_dedup_saved_items += 1;
            if let Some(shared) = program.shared_front() {
                shared.record_poly_dedup_hit(true);
            }
            return Ok(());
        }
        PolyReusePlan::MissAndCache { cache_key, shape, shared_keys, rep_instance, extra_reads } => {
            (rep_instance, Some((cache_key, shape, shared_keys, extra_reads)), true)
        }
        PolyReusePlan::CanonicalLir { rep_instance, .. } => (rep_instance, None, true),
        PolyReusePlan::Direct { count_unique } => (instance, None, count_unique),
    };
    let eligible = pending_poly_cache.is_some() || save_leaf.is_some();
    let trampoline = if let Some(plan) = witness_trampoline.as_ref() {
        build_eligible_witness_trampoline(program, typing, core, fn_alloc, checks, tabled, i, instance, plan)?
    } else {
        None
    };
    let uses_witness = trampoline.is_some();
    let mut owners = 0usize;
    let (build_i, build_instance, built_phase) = if let Some(built) = trampoline {
        (i, instance, built)
    } else {
        let mut pull_owners = 0usize;
        let (build_i, build_instance) = prepare_instance_build(
            program,
            typing,
            core,
            fn_alloc,
            checks,
            i,
            tabled,
            instance,
            &mut pull_owners,
        )?;
        let stream_cold_air = core.work.isa.arch == blaze_emit::Arch::Arm64
            && matches!(sink, BuildSink::Entry { lir_capture: None, .. });
        let built = run_build_phase1(
            program, typing, core, fn_alloc, checks, tabled, build_i, build_instance, None,
            stream_cold_air, &mut owners, &mut pull_owners,
        )?;
        (build_i, build_instance, built)
    };
    let entry_start = match &*sink {
        BuildSink::Entry { entry, .. } => entry.len(),
        BuildSink::Lir { .. } => 0,
    };
    // Direct AIR has already selected instructions and owns no LIR. Keep that
    // route streaming. Only a materialized, unprofiled machine entry can hit.
    let post_abi = if !uses_witness && opt_tier.allows_layout_dedup()
        && core.work.read_plant == ReadPlant::None
        && matches!(poly_sink, PolySink::Entry(0 | 1, _))
        && matches!(&built_phase, BuiltPhase::Air(_) | BuiltPhase::Generated(_))
        && build_i == i && build_instance.item == tabled
    {
        post_lir_abi(program, i, name, generic, &core.work, fn_alloc)?.map(|abi| {
            let mut key = blaze_ids::Hasher::new("blaze-ladder JIT emission context 1");
            key.id(&abi).update(&[opt_tier.wire_byte()]);
            if let PolySink::Entry(variant, capture) = poly_sink {
                key.update(&[variant]);
                if let Some(machine) = capture {
                    session::hash_machine(&mut key, machine, None);
                }
            }
            key.finish()
        })
    } else {
        None
    };
    run_resolve_and_emit_phase2(
        program,
        typing,
        core,
        fn_alloc,
        checks,
        tabled,
        build_i,
        build_instance,
        built_phase,
        uses_witness,
        post_abi,
        &mut owners,
        sink,
    )?;
    if let Some((cache_key, shape, shared_keys, extra_reads)) = pending_poly_cache {
        let BuildSink::Entry { entry, lir_capture, .. } = &mut *sink else {
            return Err(RunError::OneBody { key: tabled, why: "canonical cache miss requires an entry sink" });
        };
        let prefix_len = core.work.last_entry_prefix_len.ok_or(RunError::OneBody {
            key: tabled, why: "canonical entry lacks a valid read trailer",
        })?;
        let truncate_at = entry_start.checked_add(prefix_len).filter(|&end| end <= entry.len())
            .ok_or(RunError::OneBody { key: tabled, why: "canonical prefix exceeds the emitted entry" })?;
        let canonical = entry.as_slice().get(entry_start..).ok_or(RunError::OneBody {
            key: tabled, why: "canonical entry starts past the emitted buffer",
        })?;
        let (prefix, tail) = canonical.split_at(prefix_len);
        let canon_reads = decode_read_rows_in(tail, fn_alloc).ok_or_else(|| with_name(program, i, |function| RunError::CodeRecord {
            function,
            error: CodeRecordError::Reads(ReadsError::Question),
        }))?;
        // Validate the union before making this result visible to another worker.
        let mut trailer = EntryBuffer::new(CapVec::new(), fn_alloc);
        with alloc = fn_alloc {
            write_merged_read_trailer(poly_read_rows(canon_reads.as_slice()), &extra_reads, &mut trailer)
        }.map_err(|error| with_name(program, i, |function| RunError::CodeRecord { function, error }))?;
        let lir = lir_capture.as_ref().and_then(|cap| cap.out.as_ref());
        if lir_capture.is_some() && lir.is_none() {
            return Err(RunError::OneBody { key: tabled, why: "canonical build omitted the requested LIR sidecar" });
        }
        {
            let mut artifact = None;
            if let Some((shared_key, code_key)) = shared_keys {
                if let Some(shared) = program.shared_front() {
                    let alloc = shared.alloc();
                    if cache_key.variant == 0 {
                        artifact = Some(PolyCanonicalArtifact::Publish {
                            key: code_key,
                            bytes: crate::front2::program::lazy::shared::shared_bytes(canonical, alloc),
                        });
                    }
                    let shared_entry = build_shared_poly_entry(
                        prefix, poly_read_rows(canon_reads.as_slice()).map(Ok),
                        lir.map(|bytes| bytes.as_slice()), artifact.clone(), alloc,
                    ).map_err(|error| with_name(program, i, |function| RunError::CodeRecord {
                        function, error: CodeRecordError::Entry(error),
                    }))?;
                    shared.put_poly_code_entry(shared_key, shared_entry);
                }
            }
            if core.work.poly_entries.len() < MAX_POLY_ENTRIES {
                let alloc = core.work.alloc;
                let reads = decode_read_rows_in(tail, alloc).ok_or_else(|| with_name(program, i, |function| RunError::CodeRecord {
                    function,
                    error: CodeRecordError::Reads(ReadsError::Question),
                }))?;
                let prefix = with alloc = alloc { Covariant::new(CapVec::from_slice(prefix), alloc) };
                let lir = lir.map(|bytes| OwnedVec::from_slice_in(bytes.as_slice(), alloc));
                with alloc = alloc {
                    core.work.poly_entries.insert(cache_key, CachedPolyEntry {
                        shape, prefix, reads, lir, artifact: artifact.clone(),
                    });
                }
            }
            core.work.last_poly_artifact = artifact;
        }
        entry.truncate(truncate_at);
        with alloc = entry.get().1 { entry.extend_from_slice(trailer.as_slice()) };
    }
    if let Some(key) = save_leaf.filter(|_| core.work.shape_lir.len() < MAX_POLY_ENTRIES) {
        if let BuildSink::Lir { out, declared, .. } = sink {
            let leaf = out.as_ref().filter(|leaf| {
                declared.as_ref().map_or(true, |rows| rows.is_empty()) && leaf.is_dependency_free()
            });
            if let Some(leaf) = leaf {
                let alloc = core.work.alloc;
                let func = blaze_lir::VerifiedFunc::new(leaf.func.view().to_func_in(alloc))
                    .map_err(|_| RunError::OneBody { key: tabled, why: "invalid dependency-free LIR in quotient cache" })?;
                with alloc = alloc { core.work.shape_lir.insert(key, func); }
            }
        }
    }
    if generic {
        core.work.poly_stats.nominal_instances += 1;
        core.work.poly_stats.canonical_shapes += 1;
        if eligible {
            core.work.poly_stats.quotient_misses += 1;
        } else {
            core.work.poly_stats.quotient_ineligible += 1;
        }
    }
    if uses_witness {
        core.work.poly_stats.witness_trampolines += 1;
    } else if build_instance.item == blaze_build::WITNESS_BODY_ITEM {
        core.work.poly_stats.unique_witness_bodies += 1;
    }
    if count_unique_after {
        core.work.poly_stats.unique_instances += 1;
    }
    // No `done` here: the walk may reach another instance of this fn at other arguments (a
    // generic fn, `pick` at `i32` then at `u8`), whose make reads the same lowered body, and a
    // body is checked once a run (the lazy program refuses a second `check_one`). The body is
    // held for the run beside its checked result (`MakerState::checked`, held for the run too).
    Ok(())
}

/// A checked witness plan is a candidate until AIR can lower its erased target. Probe before
/// emitting the trampoline, while the exact instance is still available for code generation.
#[expect(clippy::too_many_arguments, reason = "Witness eligibility runs the ordinary instance build with the erased target and exact instance")]
fn build_eligible_witness_trampoline<'f, P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    fn_alloc: Alloc<'f>,
    checks: &mut CheckCount,
    tabled: ItemKey,
    i: usize,
    instance: Instance,
    plan: &WitnessTrampolinePlan,
) -> Result<Option<BuiltPhase<'f>>, RunError> {
    let mut owners = 0;
    let mut pull_owners = 0;
    let attempt = (|| {
        let (target_i, target) = prepare_instance_build(
            program, typing, core, fn_alloc, checks, i, tabled, plan.witness_target, &mut pull_owners,
        )?;
        let target_body = run_build_phase1(
            program, typing, core, fn_alloc, checks, tabled, target_i, target, None, false,
            &mut owners, &mut pull_owners,
        )?;
        let BuiltPhase::Generated(target_body) = target_body else {
            return Err(RunError::OneBody { key: tabled, why: "a witness target did not produce its own LIR" });
        };
        // Direct calls and new vtables resolve through the ordinary Rust impl solver in phase 2.
        // Every use of an erased type at those boundaries must go through a witness parameter.
        let mut roots = Covariant::new(CapVec::new(), fn_alloc);
        let mut lists = Covariant::new(CapVec::new(), fn_alloc);
        with alloc = fn_alloc {
            lists.extend_from_iter(target_body.refs.iter().map(|callee| callee.args));
            for table in &target_body.vtables {
                roots.push(table.concrete);
                lists.push(table.args);
            }
        }
        let mut escapes = false;
        let complete = walk_ty_roots(core.work.ground.view(), &roots, &lists, fn_alloc, |node| {
            escapes |= matches!(node, PNode::Foreign(key) if is_erased_witness_type(key));
        });
        if !complete || escapes {
            return Ok(None);
        }

        // Keep the facts that made the target eligible so a cached trampoline is rechecked
        // when those facts change. Phase 1 starts a fresh read log for the trampoline itself.
        let target_reads = ReadLog::new(ReadPlant::None, fn_alloc);
        target_reads.absorb(&core.work.reads);
        let built = run_build_phase1(
            program, typing, core, fn_alloc, checks, tabled, i, instance, Some(plan), false,
            &mut owners, &mut pull_owners,
        )?;
        core.work.reads.absorb(&target_reads);
        Ok(Some(built))
    })();
    match attempt {
        Err(RunError::Build {
            error: BuildError::UnsupportedSig { .. }
                | BuildError::AirStageB(blaze_build::lower_lir::StageBError::Witness { .. }),
            ..
        }) => Ok(None),
        Err(RunError::Front2(Front2Refusal::Asked {
            error: crate::front2::check::CheckFail::ImplQuestion {
                error: crate::front2::buckets::ImplQuestionError::NoLibraryKey { key, .. },
                ..
            },
            ..
        })) if is_erased_witness_type(key) => Ok(None),
        result => result,
    }
}

fn is_erased_witness_type(key: ItemKey) -> bool {
    key == OPAQUE_THIN_FOREIGN_KEY || blaze_build::vtable::witness_byval_param_index(key).is_some()
}

/// Pulls every constant needed by `(target_i, target_instance)`, retrying on unchecked coroutine /
/// opaque owners and lazy front-end `make_asked` fills (bounded by `MOST_HELD_COROUTINES` and
/// [`AskProgress`], rule 18).
#[inline(never)]
fn pull_constants_until_done<P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    checks: &mut CheckCount,
    error_fn_i: usize,
    target_i: usize,
    target_instance: Instance,
    pull_owners: &mut usize,
    fn_alloc: Alloc<'_>,
) -> Result<(), RunError> {
    let mut pulled = AskProgress::new_in(fn_alloc);
    loop {
        let const_from = core.work.clock.map(|c| c.now());
        let step = pull_constants(program, core, target_i, target_instance, fn_alloc);
        if let (Some(c), Some(from)) = (core.work.clock, const_from) {
            core.work.times.lower_breakdown.consts += c.now().saturating_sub(from);
        }
        match step {
            Ok(PullStep::Done) => return Ok(()),
            Ok(PullStep::Check(owner)) => {
                *pull_owners += 1;
                if *pull_owners > MOST_HELD_COROUTINES {
                    let error = BuildError::UnsupportedSig { what: "an instance whose constant evaluation needed more than 4096 coroutine owner fns checked" };
                    return Err(with_name(program, error_fn_i, |function| RunError::Build { function, error, range: None }));
                }
                if core.ensure(program, typing, owner, checks, fn_alloc)?.is_none() {
                    return Err(unchecked_owner(&*program, error_fn_i, owner));
                }
            }
            Err(e) => {
                if *pull_owners < MOST_HELD_COROUTINES {
                    if let Some((opaque, owner)) = unchecked_owner_of(&e)
                        .filter(|&(opaque, owner)| owner_needs_check(&*program, core, opaque, owner))
                    {
                        *pull_owners += 1;
                        ensure_unchecked_owner(program, typing, core, checks, error_fn_i, opaque, owner, fn_alloc)?;
                        continue;
                    }
                }
                if !asks_again(&e) || !pulled.allow(&e) || !program.make_asked(target_i)? {
                    return Err(e);
                }
            }
        }
    }
}

/// Ensures held owners, object tables, site heads, fn item heads, optional generic `inline for`
/// specialization, and constant needs for `instance` before Phase 1 LIR construction.
#[inline(never)]
fn ensure_instance_held_args<P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    fn_alloc: Alloc<'_>,
    checks: &mut CheckCount,
    tabled: ItemKey,
    instance: Instance,
) -> Result<(), RunError> {
    // Each fn whose check another fact of this instance's ARGUMENTS is in: a closure's or an
    // async block's owner (its capture facts are in its body: `LayoutFacts::closure`, which
    // lay_states.rs `roots_of_instance` and `poly_arg_info` read before the build), and an
    // `impl Trait`'s defining fn (its hidden type), as [`MakerState::owners_named`] follows them
    // for a checked body's types. Read from the ground tree, not by the program's rows: a lazy
    // front end has no row for an owner until it is checked (front2/program/lazy `fn_index`), so
    // a filter by row skipped `rand::rngs::thread::rng` for `LocalKey::try_with` at its closure.
    let Held { owners, items, objects, missing_opaques } = held_owners(&*program, core.work.ground.view(), instance.args, tabled, fn_alloc)?;
    for &opaque in missing_opaques.iter() {
        if program.opaque_head(opaque)? {
            if let Some(Ok(owner)) = program.opaque_definer(opaque) {
                if owner != tabled {
                    core.ensure(program, typing, owner, checks, fn_alloc)?;
                }
            }
        }
    }
    // Each `dyn` principal the arguments hold: its object table asked by name BEFORE the build
    // (D194, D197): core's `<&mut F as FnMut>::call_mut` at `F = dyn FnMut(..)` reads the table
    // of a trait no body of this instance names, which before came only from the check of the
    // caller that coerced to the object (on another worker, or found in the store). `false` is
    // a front end that makes none here: the build's `NoTrait` then names it.
    for &principal in objects.iter() {
        program.object_table(principal)?;
    }
    // The heads the body's `#[track_caller]` sites count from, asked BEFORE the build (D194):
    // for a body-local fn, each enclosing item's (seam_rules.rs `body_anchor`), which before
    // came only from a check of the enclosing body this maker happened to make. One the ask
    // could not serve stays the build's typed `SiteGap::NoEnclosingRow`.
    program.site_heads(tabled)?;
    for &owner in owners.iter() {
        core.ensure(program, typing, owner, checks, fn_alloc)?;
    }
    // Each fn item whose TYPE the arguments hold: its row from its head, its body not checked
    // (this instance reads none of it; its own instance is the walk's, found or made). The
    // Reference, "Function item types": "When referred to, a function item, or the
    // constructor of a tuple-like struct or enum variant, yields a zero-sized value of its
    // function item type. That type explicitly identifies the function", so calling the value
    // calls that fn with its own ABI and signature, which the build asks (`Adts::abi`) as it
    // builds the call `f(x)` at `F` = the item's type, before any reference is named. The body
    // that named the item as a value may have been found by its record and not checked in
    // this run, so no check made that head (t1530, 36 tests: "the build's `Adts` gave no ABI
    // for it" at `Result::map` with `NonZero::<u64>::new`, `Option::map` with `Into::into`,
    // fastrand's `try_with_rng(Rng::fork)`, a fn handed to `OnceLock::get_or_init`).
    for &item in items.iter() {
        program.head_row(item)?;
    }
    Ok(())
}

/// Ensures every front-end fact, generic `inline for` specialization, and ground constant needed
/// by `instance` is materialized before the build loop runs.
fn prepare_instance_build<P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    fn_alloc: Alloc<'_>,
    checks: &mut CheckCount,
    i: usize,
    tabled: ItemKey,
    instance: Instance,
    pull_owners: &mut usize,
) -> Result<(usize, Instance), RunError> {
    if instance.item == blaze_build::vtable::VWT_ENUM_TAG_ITEM {
        return Ok((i, instance));
    }
    // A test report shim calls `Termination::report` (the trait method, which `name_ref` then
    // resolves to the selected impl): ensure its trait head and row exist before the build asks
    // for its signature and ABI.
    if blaze_build::test_report_shim_of(instance, core.work.ground.view()).is_some() {
        if let Some(report_fn) = program.termination_report() {
            program.head_row(report_fn)?;
        }
    }
    // Generic `inline for` functions specialize on demand at concrete ground arguments into a
    // monomorphic unrolled row with 0 generic args of its own (matching `run.rs:2321-2327`).
    let (build_i, build_instance) = if instance.args.len > 0 && instance.item == tabled {
        let list = core.work.ground.view().list(instance.args).map_err(|_| RunError::OneBody { key: tabled, why: "an instance's ground arguments refer past their table (make_one.rs `run_instance_loop`)" })?;
        let ground_args = with alloc = fn_alloc { guard(CapVec::from_slice(list), fn_alloc) };
        match program.specialize_inline_for(i, ground_args.0.as_slice(), core.work.ground.view())? {
            Some((spec_i, spec_checked)) => {
                let spec_key = program.function(spec_i).ok_or_else(|| missing_row(spec_i))?.key;
                if let Some(done) = spec_checked {
                    core.register_specialized(program, typing, spec_key, spec_i, done, checks, fn_alloc)?;
                }
                (spec_i, Instance { item: spec_key, args: List::EMPTY })
            }
            None => (i, instance),
        }
    } else {
        (i, instance)
    };
    // The constants this instance reads at its ground arguments, pulled before the build
    // (front2/const_at.rs): a plain instance's own body only, as in build_from. Grounding a
    // constant path's arguments normalizes them, and that asks the world as the build does:
    // arbitrary 1.4.2's `T::Unsigned::ZERO` (`<<T as Int>::Unsigned as Int>::ZERO`) at `T =
    // usize` asks `ImplsOf(Int, usize)` for `<usize as Int>::Unsigned` HERE, before the build's
    // loop below, so an unmade answer (`Missing`) ended the instance with the fills its world
    // noted never made (tempo t1855d, 15 tests; d106_callables.rs rows 4-11: only the cut of the
    // projection paths passed). The same ask-again as the build's: the program makes what the
    // worlds asked (`FrontEnd::make_asked`) and the constants are pulled again; bounded by the
    // same count (rule 18), and nothing made is the `Missing` itself.
    pull_constants_until_done(program, typing, core, checks, build_i, build_i, build_instance, pull_owners, fn_alloc)?;
    Ok((build_i, build_instance))
}

/// Phase 1 loop: lays out coroutine states and prepares cold AIR or builds LIR into an owned
/// [`BuiltPhase`] inside `fn_alloc`. Any missing fact (`Missing` /
/// `OpaqueOwnerUnchecked` / `NoTrait` / `Check` / `PullConstants`) retries only Phase 1.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "Phase 1 build loop threads front end, core state, witness trampoline plan, and retry counters")]
fn run_build_phase1<'f, P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    fn_alloc: Alloc<'f>,
    checks: &mut CheckCount,
    tabled: ItemKey,
    build_i: usize,
    build_instance: Instance,
    witness_trampoline: Option<&WitnessTrampolinePlan>,
    stream_cold_air: bool,
    owners: &mut usize,
    pull_owners: &mut usize,
) -> Result<BuiltPhase<'f>, RunError> {
    let mut asked = AskProgress::new_in(fn_alloc);
    loop {
        let step = core.with_bodies(tabled, fn_alloc, |bodies, work| {
            build_lir_phase(&*program, bodies, work, build_i, build_instance, witness_trampoline, stream_cold_air, fn_alloc)
        })?;
        match step {
            Ok(Phase1::Built(built)) => {
                if let BuiltPhase::Air(air) = &built {
                    let stats = air.lir.stats();
                    let counters = &mut core.work.direct_isel_stats;
                    counters.verified_func_materializations = counters.verified_func_materializations
                        .saturating_add(u64::from(stats.verified_func_materializations));
                    counters.func_sink_op_block_allocs = counters.func_sink_op_block_allocs
                        .saturating_add(u64::from(stats.func_sink_op_block_allocs));
                }
                return Ok(built);
            }
            Ok(Phase1::Check(owner)) => {
                *owners += 1;
                if *owners > MOST_HELD_COROUTINES {
                    let error = BuildError::UnsupportedSig { what: "an instance whose coroutine states needed more than 4096 owner fns checked" };
                    return Err(with_name(program, build_i, |function| RunError::Build { function, error, range: None }));
                }
                if core.ensure(program, typing, owner, checks, fn_alloc)?.is_none() {
                    return Err(unchecked_owner(&*program, build_i, owner));
                }
            }
            Ok(Phase1::PullConstants(missing)) => {
                *owners += 1;
                if *owners > MOST_HELD_COROUTINES {
                    let error = BuildError::UnsupportedSig { what: "an instance whose coroutine states needed more than 4096 constant pull rounds" };
                    return Err(with_name(program, build_i, |function| RunError::Build { function, error, range: None }));
                }
                for &(owner, owner_args) in missing.iter() {
                    let Some(owner_i) = core.ensure(program, typing, owner, checks, fn_alloc)? else {
                        return Err(unchecked_owner(&*program, build_i, owner));
                    };
                    let owner_inst = Instance { item: owner, args: owner_args };
                    pull_constants_until_done(program, typing, core, checks, build_i, owner_i, owner_inst, pull_owners, fn_alloc)?;
                }
            }
            Err(e) if asks_again(&e) && asked.allow(&e) => {
                if program.make_asked(build_i)? {
                    continue;
                }
                return Err(e);
            }
            Err(e) => {
                if *owners < MOST_HELD_COROUTINES {
                    if let Some((opaque, owner)) = unchecked_owner_of(&e)
                        .filter(|&(opaque, owner)| owner_needs_check(&*program, core, opaque, owner))
                    {
                        *owners += 1;
                        ensure_unchecked_owner(program, typing, core, checks, build_i, opaque, owner, fn_alloc)?;
                        continue;
                    }
                }
                if let Some(t) = object_missing(&e).filter(|_| asked.allow(&e)) {
                    if program.object_table(t)? {
                        continue;
                    }
                }
                return Err(e);
            }
        }
    }
}

/// Phase 2 loop: resolves all call refs and vtables from phase 1, batch-collecting
/// all missing impls/ADTs/object tables/head rows in one sweep per round without ever re-running
/// `blaze_build::build`, and using `program.head_row` (not `core.ensure`) for untabled callees.
#[inline(never)]
fn run_resolve_and_emit_phase2<'a, 'f, P: FrontEnd, T: Typing<P>, A: core::alloc::Allocator + Copy>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    fn_alloc: Alloc<'f>,
    checks: &mut CheckCount,
    tabled: ItemKey,
    build_i: usize,
    build_instance: Instance,
    built_phase: BuiltPhase<'f>,
    skip_lir_capture: bool,
    post_abi: Option<ContentId>,
    owners: &mut usize,
    sink: &mut BuildSink<'_, 'a, A>,
) -> Result<(), RunError> {
    let mut ref_asked = AskProgress::new_in(fn_alloc);
    let mut tried_table = guard(CapSet::new(), fn_alloc);
    let mut tried_poly = guard(CapSet::new(), fn_alloc);
    let mut built_phase = Some(built_phase);
    // A missing fact changes the answers, never the already verified LIR.
    let mut address_taken = None;
    core.work.last_entry_prefix_len = None;
    loop {
        core.work.ref_reads.clear();
        let phase_step = core.with_bodies(tabled, fn_alloc, |bodies, work| {
            resolve_and_emit_phase(
                &*program, bodies, work, build_i, build_instance, &mut built_phase, &mut address_taken,
                skip_lir_capture, post_abi, fn_alloc, sink,
            )
        })?;
        match phase_step? {
            Phase2::Done => return Ok(()),
            Phase2::Needs(mut gaps) => {
                let fill_from = core.work.clock.map(|c| c.now());
                let mut made_any = false;
                let mut unrecovered: Option<RunError> = None;
                if let Some(e) = gaps.first_ask {
                    if ref_asked.allow(&e) {
                        if program.make_asked(build_i)? {
                            made_any = true;
                        } else {
                            unrecovered.get_or_insert(e);
                        }
                    } else {
                        unrecovered.get_or_insert(e);
                    }
                }
                gaps.missing_objects.reverse();
                while let Some((t, e)) = gaps.missing_objects.pop() {
                    if ref_asked.allow(&e) && program.object_table(t)? {
                        made_any = true;
                    } else {
                        unrecovered.get_or_insert(e);
                    }
                }
                gaps.untabled.reverse();
                while let Some(missing) = gaps.untabled.pop() {
                    let key = missing.key;
                    *owners += 1;
                    if *owners > MOST_HELD_COROUTINES || !(with alloc = fn_alloc { tried_table.0.insert(key) }) {
                        return Err(missing.refusal(program, build_i, build_instance.args, core.work.ground.view()));
                    }
                    if program.head_row(key)?.is_some() {
                        made_any = true;
                    } else if core.asked.contains_key(&key) {
                        return Err(missing.refusal(program, build_i, build_instance.args, core.work.ground.view()));
                    } else {
                        core.ensure(program, typing, key, checks, fn_alloc)?;
                        made_any = true;
                    }
                }
                gaps.unchecked_owners.reverse();
                while let Some((opaque, owner, refusal)) = gaps.unchecked_owners.pop() {
                    if *owners >= MOST_HELD_COROUTINES || !owner_needs_check(&*program, core, opaque, owner) {
                        return Err(refusal);
                    }
                    *owners += 1;
                    ensure_unchecked_owner(program, typing, core, checks, build_i, opaque, owner, fn_alloc)?;
                    made_any = true;
                }
                for &key in gaps.need_poly.iter() {
                    let first_attempt = with alloc = fn_alloc { tried_poly.0.insert(key) };
                    if first_attempt {
                        compute_poly_summary(program, typing, core, checks, key, fn_alloc)?;
                        made_any = true;
                    }
                }
                if !made_any {
                    if let Some(e) = unrecovered {
                        return Err(e);
                    }
                    return Err(RunError::OneBody { key: tabled, why: "phase 2 reported missing facts without making progress" });
                }
                if let (Some(c), Some(from)) = (core.work.clock, fill_from) {
                    let times = &mut core.work.times.lower_breakdown;
                    times.ref_fills += c.now().saturating_sub(from);
                    times.ref_retries += 1;
                }
            }
        }
    }
}

/// What an `asks_again` / `object_missing` retry round stopped on, for [`AskProgress`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum AskKey {
    Question(blaze_typeck::Question),
    Adt(ItemKey),
    Object(ItemKey),
    Row(ReadKind, ItemKey),
    ConstNeed(crate::front2::const_at::ConstNeed),
}

fn const_at_ask_key(refusal: &crate::front2::const_at::ConstAtRefusal) -> Option<AskKey> {
    if let crate::front2::const_at::ConstAtWhy::Eval(crate::front2::consts::ConstFail::AdtRow { adt, .. }) = &refusal.why {
        return Some(AskKey::Adt(*adt));
    }
    Some(AskKey::ConstNeed(refusal.need))
}

fn build_error_ask_key(error: &BuildError) -> Option<AskKey> {
    match error {
        BuildError::Select(blaze_typeck::ResolveError::Missing(q)) => Some(AskKey::Question(*q)),
        BuildError::NoAdt { adt } | BuildError::MissingRecord { item: adt } => Some(AskKey::Adt(*adt)),
        BuildError::Erasure(..) | BuildError::AirBody(..) | BuildError::AirDrop { .. } | BuildError::AirStageB(..)
        | BuildError::AirSink(..) | BuildError::NoCleanup { .. } | BuildError::Unsupported { .. }
        | BuildError::Operator { .. } | BuildError::UnsupportedPat { .. } | BuildError::UnsupportedType { .. }
        | BuildError::UnsupportedSig { .. } | BuildError::Malformed { .. } | BuildError::MalformedField { .. }
        | BuildError::Diagnostics { .. } | BuildError::NoLiteralValue { .. } | BuildError::NoPatValue { .. }
        | BuildError::NoLangFn { .. } | BuildError::Select(..) | BuildError::NoAbi { .. }
        | BuildError::NoStatic { .. } | BuildError::NoConstValue { .. } | BuildError::NoConstBlockValue { .. }
        | BuildError::NoPromotedValue { .. } | BuildError::NoConstFnInstance { .. }
        | BuildError::NoConstVtable { .. } | BuildError::NoPatConstValue { .. }
        | BuildError::OpaqueOwnerUnchecked { .. } | BuildError::ClosureOwnerUnchecked { .. }
        | BuildError::CoroutineOwnerUnchecked { .. } | BuildError::Projection { .. } | BuildError::Intrinsic { .. }
        | BuildError::Target { .. } | BuildError::CAbi { .. } | BuildError::Vtable { .. } | BuildError::Lir(..)
        | BuildError::Verify(..) | BuildError::Coroutine(..) | BuildError::CoroutineRecipe { .. }
        | BuildError::Unsize { .. } | BuildError::TrackCaller { .. } | BuildError::FieldOrder { .. }
        | BuildError::Become { .. } | BuildError::UnsizeTailsPast { .. } => None,
    }
}

fn layout_refusal_ask_key(why: &blaze_build::layout::Refusal) -> Option<AskKey> {
    use blaze_build::layout::{Missing, Refusal};
    match why {
        Refusal::NoAdt(adt) | Refusal::Missing(Missing { item: adt }) => Some(AskKey::Adt(*adt)),
        Refusal::Ground(error) | Refusal::FieldGround { error, .. } => build_error_ask_key(error),
        Refusal::Unsupported(..) | Refusal::Malformed(..) | Refusal::Recursive | Refusal::TooLarge
        | Refusal::UnsizeTailsPast { .. } | Refusal::NoClosure { .. } | Refusal::NoCoroutine { .. }
        | Refusal::NoSize(..) => None,
    }
}

fn ask_key(e: &RunError) -> Option<AskKey> {
    match e {
        RunError::Build { error, .. } => build_error_ask_key(error).or_else(|| object_missing(e).map(AskKey::Object)),
        RunError::ItemRefused { error, .. } => build_error_ask_key(error),
        RunError::Resolve { error: blaze_typeck::ResolveError::Missing(q), .. } => Some(AskKey::Question(*q)),
        RunError::NoAdt { adt, .. } => Some(AskKey::Adt(*adt)),
        RunError::Vtable { why: VtableFail::Layout(error), .. } => layout_refusal_ask_key(&error.why),
        RunError::Vtable { why: VtableFail::Build(error), .. } => build_error_ask_key(error),
        RunError::Lower { .. } | RunError::TooManyInstances | RunError::OverflowDisagrees { .. }
        | RunError::Check { .. } | RunError::Need { .. } | RunError::Types { .. } | RunError::Emit { .. }
        | RunError::CodeRecord { .. } | RunError::Callee { .. } | RunError::LeftOut { .. }
        | RunError::ConstAt { .. } | RunError::Projection { .. } | RunError::Resolve { .. }
        | RunError::NoBuiltinCall { .. } | RunError::Vtable { .. } | RunError::Poly { .. } | RunError::Place(..)
        | RunError::NoMain | RunError::OneBody { .. } | RunError::PriorEnsureFailure { .. }
        | RunError::StaticRecord { .. } | RunError::Lang(..) | RunError::MainShape { .. } | RunError::NoHost { .. }
        | RunError::NoArgs { .. } | RunError::Args(..) | RunError::OwnProcess { .. } | RunError::Const { .. }
        | RunError::Statics { .. } | RunError::Tls { .. } | RunError::TlsCap { .. } | RunError::Front2(..)
        | RunError::Crates(..) | RunError::Edition { .. } | RunError::Names { .. } | RunError::Manifest { .. }
        | RunError::NotBuilt { .. } | RunError::UnwindRaised { .. } | RunError::StaticFn { .. }
        | RunError::Trapped { .. } | RunError::Roots(..) => object_missing(e).map(AskKey::Object),
    }
}

/// Consecutive rounds without a new distinct missing fact before stopping once past `MOST_ROUNDS`.
const MOST_ASK_STALLED: u32 = 64;

/// Progress-gated round bound for instance-level `make_asked` / `object_table` retry loops
/// (rule 18, matching `front2/check.rs`'s `MOST_PROGRESS_ROUNDS`): cold lazy builds of large
/// bodies read from typed records can legitimately fill >`MOST_ROUNDS` distinct `ImplsOf` /
/// `Adt` / `ObjectTrait` records across retries, while a stuck loop repeating the same missing
/// fact still stops at `MOST_ROUNDS`.
struct AskProgress<'a> {
    rounds: u32,
    stalled: u32,
    seen: Covariant<'a, CapSet<AskKey>>,
}

impl<'a> AskProgress<'a> {
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self { rounds: 0, stalled: 0, seen: Covariant::new(CapSet::new(), alloc) }
    }

    fn allow(&mut self, e: &RunError) -> bool {
        self.allow_key(ask_key(e))
    }

    fn allow_key(&mut self, key: Option<AskKey>) -> bool {
        if self.rounds >= crate::front2::check::MOST_PROGRESS_ROUNDS {
            return false;
        }
        let fresh = if let Some(key) = key {
            let alloc = self.seen.get().1;
            with alloc = alloc { self.seen.insert(key) }
        } else {
            false
        };
        if fresh {
            self.stalled = 0;
        } else {
            self.stalled += 1;
        }
        if self.rounds >= crate::front2::check::MOST_ROUNDS && self.stalled >= MOST_ASK_STALLED {
            return false;
        }
        self.rounds += 1;
        true
    }
}

/// The trait a refused build found no object table for: the walk's own (blaze-build
/// `BuildError::Vtable`, a dynamic call or an upcast) or a vtable record's words
/// ([`vtable_rows`]' shape). `None` for every other refusal.
fn object_missing(e: &RunError) -> Option<ItemKey> {
    use blaze_build::vtable::VtableError;
    match e {
        RunError::Build { error: BuildError::Vtable { error: VtableError::NoTrait(t), .. }, .. } => Some(*t),
        RunError::Vtable { why: VtableFail::Shape(VtableError::NoTrait(t)), .. } => Some(*t),
        RunError::Lower { .. } | RunError::TooManyInstances | RunError::OverflowDisagrees { .. }
        | RunError::Check { .. } | RunError::Need { .. } | RunError::Types { .. } | RunError::Build { .. }
        | RunError::ItemRefused { .. } | RunError::NoAdt { .. } | RunError::Emit { .. }
        | RunError::CodeRecord { .. } | RunError::Callee { .. } | RunError::LeftOut { .. }
        | RunError::ConstAt { .. } | RunError::Projection { .. } | RunError::Resolve { .. }
        | RunError::NoBuiltinCall { .. } | RunError::Vtable { .. } | RunError::Poly { .. } | RunError::Place(..)
        | RunError::NoMain | RunError::OneBody { .. } | RunError::PriorEnsureFailure { .. }
        | RunError::StaticRecord { .. } | RunError::Lang(..) | RunError::MainShape { .. } | RunError::NoHost { .. }
        | RunError::NoArgs { .. } | RunError::Args(..) | RunError::OwnProcess { .. } | RunError::Const { .. }
        | RunError::Statics { .. } | RunError::Tls { .. } | RunError::TlsCap { .. } | RunError::Front2(..)
        | RunError::Crates(..) | RunError::Edition { .. } | RunError::Names { .. } | RunError::Manifest { .. }
        | RunError::NotBuilt { .. } | RunError::UnwindRaised { .. } | RunError::StaticFn { .. }
        | RunError::Trapped { .. } | RunError::Roots(..) => None,
    }
}

/// The owners the ground arguments `args` of an instance of `tabled` hold, each once, in the
/// order first met: a closure's or a coroutine's owner, and an opaque type's defining fn; never
/// `tabled` itself (checked first); and `.1`, each fn item whose type they hold (`PNode::FnDef`,
/// a closure's parent arguments included), each once, whose row the make takes from its head.
/// Each distinct node is visited once (ground types are interned: one id per type), so the
/// walk is linear in the arguments' distinct nodes; bounded (rule 18).
fn held_owners<'a, P: FrontEnd>(program: &P, ground: blaze_typeck::PTys<'_>, args: blaze_typeck::List, tabled: ItemKey, alloc: Alloc<'a>) -> Result<Held<'a>, RunError> {
    let malformed = |_| RunError::OneBody { key: tabled, why: "an instance's ground arguments refer past their table (make_one.rs `held_owners`)" };
    let slice = ground.list(args).map_err(malformed)?;
    held_owners_slice(program, ground, slice, Some(tabled), tabled, alloc)
}

const MOST_NODES: usize = 1 << 20;

fn held_owners_slice<'a, P: FrontEnd>(
    program: &P,
    ground: blaze_typeck::PTys<'_>,
    roots: &[blaze_typeck::PTy],
    skip: Option<ItemKey>,
    tabled: ItemKey,
    alloc: Alloc<'a>,
) -> Result<Held<'a>, RunError> {
    /// The most distinct type nodes one instance's arguments are walked through (rule 18).
    let malformed = |_| RunError::OneBody { key: tabled, why: "an instance's ground arguments refer past their table (make_one.rs `held_owners`)" };
    let mut owners = Covariant::new(CapVec::new(), alloc);
    let mut items = Covariant::new(CapVec::new(), alloc);
    let mut objects = Covariant::new(CapVec::new(), alloc);
    let mut missing_opaques = Covariant::new(CapVec::new(), alloc);
    let mut seen = Covariant::new(CapSet::new(), alloc);
    let mut seen_owners = Covariant::new(CapSet::new(), alloc);
    let mut seen_items = Covariant::new(CapSet::new(), alloc);
    let mut seen_objects = Covariant::new(CapSet::new(), alloc);
    let mut seen_missing_opaques = Covariant::new(CapSet::new(), alloc);
    let mut todo = with alloc = alloc { Covariant::new(CapVec::from_slice(roots), alloc) };
    while let Some(t) = todo.pop() {
        let fresh = with alloc = alloc { seen.insert(t) };
        if !fresh {
            continue;
        }
        if seen.len() > MOST_NODES {
            return Err(RunError::OneBody { key: tabled, why: "an instance whose ground arguments hold more distinct types than the most one make walks (2^20)" });
        }
        let node = ground.node(t).map_err(malformed)?;
        if let blaze_typeck::PNode::FnDef(item, _) = node {
            if !is_synthetic_item_key(item) && (with alloc = alloc { seen_items.insert(item) }) {
                with alloc = alloc { items.push(item); }
            }
        }
        if let blaze_typeck::PNode::Dynamic(bounds) = node {
            if let Some(principal) = blaze_typeck::object_principal(ground, bounds) {
                if !is_synthetic_item_key(principal) && (with alloc = alloc { seen_objects.insert(principal) }) {
                    with alloc = alloc { objects.push(principal); }
                }
            }
        }
        let owner = match node {
            blaze_typeck::PNode::Closure { owner, .. } | blaze_typeck::PNode::Coroutine { owner, .. } => Some(owner),
            // Its defining fn (`FrontEnd::opaque_definer`); if its head is not loaded yet, note
            // it for `program.opaque_head` before the build.
            blaze_typeck::PNode::Opaque(opaque, _) => match program.opaque_definer(opaque) {
                Some(Ok(owner)) => Some(owner),
                Some(Err(_)) => None,
                None => {
                    with alloc = alloc {
                        if seen_missing_opaques.insert(opaque) {
                            missing_opaques.push(opaque);
                        }
                    }
                    None
                }
            },
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
            | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Future(..) | PNode::Param(..)
            | PNode::Alias { .. } | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
            | PNode::Foreign(..) => None,
        };
        if let Some(owner) = owner {
            if skip != Some(owner) && (with alloc = alloc { seen_owners.insert(owner) }) {
                with alloc = alloc { owners.push(owner); }
            }
        }
        ground.children_of(node, &mut crate::guarded::ExtendScratch(&mut todo, alloc)).map_err(malformed)?;
    }
    Ok(Held { owners, items, objects, missing_opaques })
}

/// What an instance's ground arguments hold that its make must have before its build
/// ([`held_owners`]): each asked by name, never left to another body's check.
struct Held<'a> {
    /// A closure's or a coroutine's owner, an opaque type's defining fn: checked.
    owners: Covariant<'a, CapVec<ItemKey>>,
    /// Each fn item whose type they hold: its row from its head.
    items: Covariant<'a, CapVec<ItemKey>>,
    /// Each `dyn` principal: its object table (`FrontEnd::object_table`), so the build's
    /// vtables and dynamic calls at these arguments find it (D194).
    objects: Covariant<'a, CapVec<ItemKey>>,
    /// Each `Opaque` whose head has not been loaded into the front end yet.
    missing_opaques: Covariant<'a, CapVec<ItemKey>>,
}

/// Unchecked defining/owning fn reported by a [`BuildError`] (opaque type, closure, or coroutine).
/// Returns `(Some(opaque), owner)` for `OpaqueOwnerUnchecked` and `(None, owner)` for closures/coroutines.
fn build_error_unchecked_owner(error: &BuildError) -> Option<(Option<ItemKey>, ItemKey)> {
    match *error {
        BuildError::OpaqueOwnerUnchecked { opaque, owner } => Some((Some(opaque), owner)),
        BuildError::ClosureOwnerUnchecked { owner, .. } | BuildError::CoroutineOwnerUnchecked { owner, .. } => Some((None, owner)),
        BuildError::Erasure(..) | BuildError::AirBody(..) | BuildError::AirDrop { .. } | BuildError::AirStageB(..)
        | BuildError::AirSink(..) | BuildError::NoCleanup { .. } | BuildError::Unsupported { .. }
        | BuildError::Operator { .. } | BuildError::UnsupportedPat { .. } | BuildError::UnsupportedType { .. }
        | BuildError::UnsupportedSig { .. } | BuildError::Malformed { .. } | BuildError::MalformedField { .. }
        | BuildError::Diagnostics { .. } | BuildError::NoLiteralValue { .. } | BuildError::NoPatValue { .. }
        | BuildError::NoLangFn { .. } | BuildError::Select(..) | BuildError::NoAbi { .. }
        | BuildError::NoStatic { .. } | BuildError::NoConstValue { .. } | BuildError::NoConstBlockValue { .. }
        | BuildError::NoPromotedValue { .. } | BuildError::NoConstFnInstance { .. }
        | BuildError::NoConstVtable { .. } | BuildError::NoPatConstValue { .. } | BuildError::MissingRecord { .. }
        | BuildError::NoAdt { .. } | BuildError::Projection { .. } | BuildError::Intrinsic { .. }
        | BuildError::Target { .. } | BuildError::CAbi { .. } | BuildError::Vtable { .. } | BuildError::Lir(..)
        | BuildError::Verify(..) | BuildError::Coroutine(..) | BuildError::CoroutineRecipe { .. }
        | BuildError::Unsize { .. } | BuildError::TrackCaller { .. } | BuildError::FieldOrder { .. }
        | BuildError::Become { .. } | BuildError::UnsizeTailsPast { .. } => None,
    }
}

/// Unchecked defining/owning fn reported by a layout [`blaze_build::layout::Refusal`].
fn layout_refusal_unchecked_owner(why: &blaze_build::layout::Refusal) -> Option<(Option<ItemKey>, ItemKey)> {
    use blaze_build::layout::Refusal;
    match why {
        Refusal::NoClosure { owner, .. } | Refusal::NoCoroutine { owner, .. } => Some((None, *owner)),
        Refusal::Ground(error) | Refusal::FieldGround { error, .. } => build_error_unchecked_owner(error),
        Refusal::Unsupported(..) | Refusal::Malformed(..) | Refusal::Recursive | Refusal::TooLarge
        | Refusal::UnsizeTailsPast { .. } | Refusal::NoAdt(..) | Refusal::Missing(..) | Refusal::NoSize(..) => None,
    }
}

/// Unchecked defining/owning fn carried by a [`RunError`] (build, vtable layout, or vtable build).
fn unchecked_owner_of(e: &RunError) -> Option<(Option<ItemKey>, ItemKey)> {
    match e {
        RunError::Build { error, .. } => build_error_unchecked_owner(error),
        RunError::Vtable { why: VtableFail::Build(error), .. } => build_error_unchecked_owner(error),
        RunError::Vtable { why: VtableFail::Layout(error), .. } => layout_refusal_unchecked_owner(&error.why),
        RunError::Lower { .. } | RunError::TooManyInstances | RunError::OverflowDisagrees { .. }
        | RunError::Check { .. } | RunError::Need { .. } | RunError::Types { .. } | RunError::ItemRefused { .. }
        | RunError::NoAdt { .. } | RunError::Emit { .. } | RunError::CodeRecord { .. } | RunError::Callee { .. }
        | RunError::LeftOut { .. } | RunError::ConstAt { .. } | RunError::Projection { .. }
        | RunError::Resolve { .. } | RunError::NoBuiltinCall { .. } | RunError::Vtable { .. }
        | RunError::Poly { .. } | RunError::Place(..) | RunError::NoMain | RunError::OneBody { .. }
        | RunError::PriorEnsureFailure { .. } | RunError::StaticRecord { .. } | RunError::Lang(..)
        | RunError::MainShape { .. } | RunError::NoHost { .. } | RunError::NoArgs { .. } | RunError::Args(..)
        | RunError::OwnProcess { .. } | RunError::Const { .. } | RunError::Statics { .. } | RunError::Tls { .. }
        | RunError::TlsCap { .. } | RunError::Front2(..) | RunError::Crates(..) | RunError::Edition { .. }
        | RunError::Names { .. } | RunError::Manifest { .. } | RunError::NotBuilt { .. }
        | RunError::UnwindRaised { .. } | RunError::StaticFn { .. } | RunError::Trapped { .. }
        | RunError::Roots(..) => None,
    }
}

/// Whether checking `owner` (or loading `opaque`'s head when `opaque == Some(owner)`) can make progress.
fn owner_needs_check<P: FrontEnd>(program: &P, core: &MakerCore, opaque: Option<ItemKey>, owner: ItemKey) -> bool {
    opaque == Some(owner)
        || match core.asked.get().0.get(&owner) {
            None => true,
            Some(entry) => entry.is_none() && program.fn_index(owner).is_none(),
        }
}

/// Handles `OpaqueOwnerUnchecked`, `ClosureOwnerUnchecked`, and `CoroutineOwnerUnchecked`: when
/// `opaque == Some(owner)` and `program.opaque_of(owner)` is still `None`, loads the opaque's
/// defining head (and RPITIT default twin row if applicable) via `FrontEnd::opaque_head`;
/// otherwise ensures `owner`'s checked body (or head-only row for trait methods without a body).
fn ensure_unchecked_owner<P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    checks: &mut CheckCount,
    build_i: usize,
    opaque: Option<ItemKey>,
    owner: ItemKey,
    scratch: Alloc<'_>,
) -> Result<(), RunError> {
    if opaque == Some(owner) && program.opaque_of(owner).is_none() {
        if !program.opaque_head(owner)? {
            let error = BuildError::UnsupportedSig { what: "an `impl Trait` type no fn head of the program made (the seam's `opaque_of`)" };
            return Err(with_name(program, build_i, |function| RunError::Build { function, error, range: None }));
        }
        return Ok(());
    }
    if core.ensure(program, typing, owner, checks, scratch)?.is_none() {
        let Some(row) = program.head_row(owner)? else {
            return Err(unchecked_owner(&*program, build_i, owner));
        };
        if let Some(entry) = (&mut *core.asked).get_mut(&owner) {
            *entry = Some(row);
        }
    }
    Ok(())
}

/// Result of [`pull_constants`]: either every constant need was pulled, or a coroutine held by
/// one of the constant needs' arguments requires its owner fn to be checked first.
enum PullStep {
    Done,
    Check(ItemKey),
}

/// The per-item constant pull of build_from's step (`const_at::needs_of`, `const_at::pull`),
/// and every constant the body reads at no arguments (`const_at::plain_needs_of`): the walk's
/// builds and its verifier read every constant from the one pulled table (rule 30). A
/// closure's and a coroutine's function read their owner's body at the owner's arguments, as
/// `build_one` builds them, so they pull the owner's needs there.
#[inline(never)]
fn pull_constants<P: FrontEnd>(program: &mut P, core: &mut MakerCore, i: usize, instance: Instance, fn_alloc: Alloc<'_>) -> Result<PullStep, RunError> {
    let MakerCore { checked, body_scans, tables, work, .. } = &mut *core;
    work.needs.clear();
    let function = program.function(i).ok_or_else(|| missing_row(i))?;
    // A shim reader's `Err` (the instance's arguments past the ground table) is this step's
    // refusal, never "not this shim".
    let shim_refused = |error| RunError::Build { function: function.named(), error, range: None };
    // A ctor's fn reads no constant: its fields in, its value out. Nor a builtin clone (a copy,
    // or its fields' own clones), nor a shim of a fn with no body.
    if (function.kind == FnKind::Ctor && function.body.is_none())
        || (function.body.is_none()
            && (instance.item != function.key
                || crate::clone_shim::language_clone(&*program, instance, &work.ground).map_err(shim_refused)?.is_some()
                || crate::clone_shim::language_from(&*program, instance, &work.ground).map_err(shim_refused)?.is_some()))
        || (instance.item == function.key
            && (crate::clone_shim::language_fn_ptr(&*program, instance, &work.ground).map_err(shim_refused)?.is_some()
                || crate::fn_shim::is_fn_ptr_shim(&*program, instance, &work.ground)))
    {
        return Ok(PullStep::Done);
    }
    let (Some((body, _)), Some(done)) = (function.body, checked.as_slice().get(i).and_then(Option::as_ref)) else {
        return Err(callee_refusal(&*program, function.named(), instance.args, instance, crate::callee_shown::CalleeGap::NoBody, work.ground.view()));
    };
    let malformed = |_| RunError::Build { function: function.named(), error: BuildError::Malformed { what: "an instance's arguments past the ground table" }, range: None };
    let unchecked_coro = Tables::with_bodies(tables, checked.as_slice(), work, fn_alloc, |bodies, work| -> Result<_, RunError> {
        let facts = CachedFront { front: FrontAdts(&*program, i, &[], &work.langs, bodies), cache: &work.query_cache };
        // Match build_one's arguments. Shims without a body have no constant needs.
        let at = if instance.item == function.key {
            instance.args
        } else if let Some(target) = blaze_build::witness_body_of(instance, work.ground.view()) {
            target.erased_args
        } else if let Some((of, _)) = crate::front2::coroutines::part_of(&facts, instance, &work.ground) {
            of.owner_args
        } else {
            if crate::fn_shim::fn_shim_of(&facts, instance, &work.ground).map_err(shim_refused)?.is_some()
                || blaze_build::reify_shim_of(instance, work.ground.view()).is_some()
                || blaze_build::vtable_shim_of(instance, work.ground.view()).is_some()
                || blaze_build::test_report_shim_of(instance, work.ground.view()).is_some()
                || blaze_build::mono_outline_of(instance, work.ground.view()).is_some()
            {
                return Ok(None);
            }
            let ground = work.ground.view();
            let args = ground.list(instance.args).map_err(malformed)?;
            let Some(of) = args.first().copied().and_then(|t| blaze_build::closure_of(ground, t)) else {
                return Ok(None);
            };
            of.owner_args
        };
        let args = work.ground.view().list(at).map_err(malformed)?;
        let scan = body_scans.as_mut_slice().get_mut(i).ok_or_else(|| {
            shim_refused(BuildError::Malformed { what: "missing constant scan for checked body" })
        })?;
        if scan.no_const_sites {
            return Ok(None);
        }
        let view = body.view(program.body_types(i));
        let args = with alloc = fn_alloc { Covariant::new(CapVec::from_slice(args), fn_alloc) };
        crate::front2::const_at::needs_of(&view, done, &args, &mut work.ground, &facts, fn_alloc, &mut work.needs)
            .and_then(|()| crate::front2::const_at::plain_needs_of(done, &mut work.needs))
            .map_err(|error| RunError::Build { function: function.named(), error, range: None })?;
        // Every site pushes a need even when its grounded argument list is empty.
        // Only a successful empty scan proves absence for all instances of this body.
        if work.needs.is_empty() {
            scan.no_const_sites = true;
            return Ok(None);
        }

        // Lay out coroutines held by value first so constant evaluation sees the same StateShape
        // as the build. Their shapes stay in bodies.coroutines.states until lay_and_build_one.
        let mut need_tys = Covariant::new(CapVec::new(), fn_alloc);
        for (_, a) in work.needs.iter() {
            with alloc = fn_alloc { need_tys.extend_from_slice(a) };
        }
        if need_tys.is_empty() {
            return Ok(None);
        }
        need_tys.sort_unstable();
        dedup_sorted(&mut need_tys);
        let roots = crate::front2::coroutine_needs::referenced_coroutines(&mut work.ground, &need_tys, &facts, fn_alloc)
            .map_err(|error| RunError::Build { function: function.named(), error, range: None })?;
        if roots.is_empty() {
            return Ok(None);
        }
        match lay_only(&*program, &[], &work.langs, bodies, &work.query_cache, &mut work.ground, &mut work.layouts, i, &roots, fn_alloc)? {
            LaidOnly::Done(_) => Ok(None),
            LaidOnly::Unchecked(owner) => Ok(Some(owner)),
        }
    }).ok_or_else(|| tables_gone(function.key))??;
    if let Some(owner) = unchecked_coro {
        return Ok(PullStep::Check(owner));
    }
    if work.needs.is_empty() {
        return Ok(PullStep::Done);
    }
    let table = tables.as_mut().ok_or_else(|| tables_gone(instance.item))?;
    let pull_res = crate::front2::const_at::pull(
        &mut *program,
        &work.needs,
        work.ground.view(),
        &mut table.const_at,
        crate::front2::const_at::BuildFacts::new(&table.closures, &table.coroutines).with_checked(checked.as_slice()),
    );
    if let Err(refusal) = pull_res {
        let item = refusal.need.item();
        let path = program.item_named(item);
        return Err(with_name(program, i, |function| RunError::ConstAt { function, refusal, path }));
    }
    Ok(PullStep::Done)
}

/// Caching wrapper around [`FrontAdts`] backed by [`Work::query_cache`]. Sits strictly below
/// [`Recorded`] so every build's [`ReadLog`] records the exact same questions and answers while
/// repeated `normalize` and `drop_impl` queries over `Work::ground` hit in O(1).
pub(super) struct CachedFront<'w, P> {
    pub(super) front: FrontAdts<'w, P>,
    pub(super) cache: &'w core::cell::RefCell<QueryCache>,
}

fn cached_has_drop_impl<P: FrontEnd>(
    program: &P,
    cache: &core::cell::RefCell<QueryCache>,
    row: usize,
    drop_trait: Option<ItemKey>,
    adt: ItemKey,
    scratch: Alloc<'_>,
) -> Result<bool, blaze_typeck::ResolveError> {
    let Some(drop_trait) = drop_trait else { return Ok(false) };
    if let Some(&hit) = cache.borrow().drop_impl.get().0.get(&adt) {
        return Ok(hit.is_some());
    }
    if let Some(hit) = program.shared_front().and_then(|shared| shared.get_drop_impl(adt)) {
        cache.borrow_mut().remember_drop_impl(adt, hit);
        return Ok(hit.is_some());
    }
    let found = program.adt_drop_impl(row, drop_trait, adt, scratch)?;
    cache.borrow_mut().remember_drop_impl(adt, found);
    if let Some(shared) = program.shared_front() {
        let _ = shared.put_drop_impl(adt, found);
    }
    Ok(found.is_some())
}

impl<P: FrontEnd> blaze_build::layout::LayoutFacts for CachedFront<'_, P> {
    fn adt(&self, key: ItemKey) -> Option<blaze_typeck::Adt<'_>> {
        self.front.0.adt(key)
    }

    fn repr(&self, key: ItemKey) -> Result<blaze_build::layout::ReprAttrs, blaze_build::layout::Missing> {
        self.front.repr(key)
    }

    fn discriminant(&self, adt: ItemKey, variant: u32) -> Result<Option<i128>, blaze_build::layout::Missing> {
        self.front.discriminant(adt, variant)
    }

    fn valid_range(&self, key: ItemKey) -> Result<blaze_build::layout::ValidRange, blaze_build::layout::Missing> {
        self.front.valid_range(key)
    }

    fn normalize(&self, trait_: ItemKey, name: blaze_typeck::Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, BuildError> {
        let alloc = self.cache.borrow().alloc;
        let key = (trait_, name, SmallArgs::of(args, alloc));
        if let Some(&hit) = self.cache.borrow().normalize.get().0.get(&key) {
            return Ok(hit);
        }
        let res = self.front.normalize(trait_, name, args, ground)?;
        with alloc = alloc {
            self.cache.borrow_mut().normalize.insert(key, res);
        }
        Ok(res)
    }

    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::layout::ClosureFacts<'_>> {
        self.front.closure(owner, ordinal)
    }

    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::CoroutineFacts<'_>> {
        self.front.coroutine(owner, ordinal)
    }

    fn coroutine_state(&self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: PTys<'_>) -> Result<Option<blaze_build::StateShape>, blaze_build::layout::Missing> {
        self.front.coroutine_state(owner, ordinal, args, ground)
    }

    fn opaque_hidden(&self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<PTy, BuildError> {
        let alloc = self.cache.borrow().alloc;
        let key = (opaque, SmallArgs::of(args, alloc));
        if let Some(&hit) = self.cache.borrow().opaque_hidden.get().0.get(&key) {
            return Ok(hit);
        }
        let res = crate::front2::coroutines::opaque_hidden(self.front.0, self.front.4.checked, self, opaque, args, ground, self.front.4.alloc)?;
        with alloc = alloc {
            self.cache.borrow_mut().opaque_hidden.insert(key, res);
        }
        Ok(res)
    }
}

impl<P: FrontEnd> blaze_build::Adts for CachedFront<'_, P> {
    fn target_layout(&self) -> blaze_build::layout::TargetLayout { self.front.target_layout() }

    fn fn_call_sig(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
        self.front.fn_call_sig(item)
    }

    fn call_arg_binding(&self, owner: ItemKey, call: blaze_typeck::ExprId) -> Option<&blaze_typeck::ArgBindingPlan> {
        self.front.call_arg_binding(owner, call)
    }

    fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<blaze_build::ParamDefault> {
        self.front.fn_param_default(item, slot)
    }

    fn adt(&self, key: ItemKey) -> Option<blaze_typeck::Adt<'_>> { self.front.0.adt(key) }
    fn opaque_of(&self, opaque: ItemKey) -> Option<(ItemKey, u32)> { self.front.opaque_of(opaque) }
    fn overflow_checks(&self) -> OverflowChecks { self.front.overflow_checks() }
    fn ub_checks(&self) -> blaze_build::UbChecks { self.front.ub_checks() }
    fn panic(&self) -> blaze_build::Panic { self.front.panic() }
    fn facts(&self) -> &dyn blaze_build::layout::LayoutFacts { self }
    fn int_lit(&self, owner: ItemKey, expr: blaze_typeck::ExprId) -> Option<u128> { self.front.int_lit(owner, expr) }
    fn int_pat(&self, owner: ItemKey, pat: blaze_typeck::PatId) -> Option<u128> { self.front.int_pat(owner, pat) }
    fn byte_str(&self, owner: ItemKey, expr: blaze_typeck::ExprId) -> Option<&[u8]> { self.front.byte_str(owner, expr) }
    fn str_lit(&self, owner: ItemKey, expr: blaze_typeck::ExprId) -> Option<&str> { self.front.str_lit(owner, expr) }
    fn format_template(&self, owner: ItemKey, expr: blaze_typeck::ExprId) -> Option<&[blaze_build::FmtPiece<'_>]> { self.front.format_template(owner, expr) }
    fn fmt_argument_new(&self, trait_: blaze_typeck::FmtTrait) -> Option<ItemKey> { self.front.fmt_argument_new(trait_) }
    fn fmt_argument_adt(&self) -> Option<ItemKey> { self.front.fmt_argument_adt() }
    fn float_lit(&self, owner: ItemKey, expr: blaze_typeck::ExprId) -> Option<u128> { self.front.float_lit(owner, expr) }
    fn float_pat(&self, owner: ItemKey, pat: blaze_typeck::PatId) -> Option<u128> { self.front.float_pat(owner, pat) }
    fn str_pat(&self, owner: ItemKey, pat: blaze_typeck::PatId) -> Option<&[u8]> { self.front.str_pat(owner, pat) }
    fn fn_trait_method(&self, which: blaze_build::FnTrait) -> Option<ItemKey> { self.front.fn_trait_method(which) }
    fn lang_fn(&self, name: &str) -> Option<ItemKey> { self.front.lang_fn(name) }
    fn type_names(&self) -> Option<&dyn blaze_build::type_name::TypeNames> { self.front.type_names() }
    fn future_poll(&self) -> Option<ItemKey> { self.front.future_poll() }
    fn async_items(&self) -> Option<blaze_build::AsyncItems> { self.front.async_items() }

    fn drop_impl(&self, ty: PTy, ground: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
        let Some((trait_, f)) = self.front.0.drop_trait() else { return Ok(None) };
        let PNode::Adt(adt, _) = ground.view().node(ty).map_err(|_| BuildError::Malformed { what: "a type past the ground table" })? else {
            return Ok(None);
        };
        let has_drop = cached_has_drop_impl(self.front.0, self.cache, self.front.1, Some(trait_), adt, ground.alloc())
            .map_err(BuildError::Select)?;
        if !has_drop {
            return Ok(None);
        }
        f.map(Some).ok_or(BuildError::Malformed { what: "the `drop` lang trait has no `drop` fn" })
    }

    fn drop_with_impl(
        &self,
        ty: PTy,
        context: PTy,
        ground: &mut PortableTys<'_>,
    ) -> Result<Instance, BuildError> {
        self.front.drop_with_impl(ty, context, ground)
    }

    fn index_fn(&self, mutbl: blaze_typeck::Mutbl) -> Option<ItemKey> { self.front.index_fn(mutbl) }
    fn deref_fn(&self, mutbl: blaze_typeck::Mutbl) -> Option<ItemKey> { self.front.deref_fn(mutbl) }
    fn lang_adt(&self, item: LangItem) -> Option<ItemKey> { self.front.lang_adt(item) }
    fn object_trait(&self, t: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> { self.front.object_trait(t) }
    fn abi(&self, item: ItemKey) -> Option<blaze_build::Abi> { self.front.abi(item) }
    fn nounwind(&self, owner: ItemKey) -> Option<bool> { self.front.nounwind(owner) }
    fn fn_attrs(&self, owner: ItemKey) -> blaze_lir::func::FnAttrs { self.front.fn_attrs(owner) }
    fn track_caller(&self, instance: Instance, ground: &mut PortableTys<'_>) -> Result<Option<bool>, BuildError> {
        let item = match super::track_caller_item(self.front.0, &self.front, self.front.1, instance, ground)? {
            super::TrackedBy::Item(item) => item,
            by @ super::TrackedBy::LanguageBody => return Ok(by.answer(self.front.0)),
        };
        Ok(blaze_build::Adts::item_track_caller(self, item))
    }
    fn item_track_caller(&self, item: ItemKey) -> Option<bool> {
        if let Some(&hit) = self.cache.borrow().track_caller.get().0.get(&item) {
            return Some(hit);
        }
        if let Some(shared) = self.front.0.shared_front() {
            if let Some(hit) = shared.get_track_caller(item) {
                let mut cache = self.cache.borrow_mut();
                with alloc = cache.alloc {
                    cache.track_caller.insert(item, hit);
                }
                return Some(hit);
            }
        }
        let ans = self.front.0.track_caller(item)?;
        {
            let mut cache = self.cache.borrow_mut();
            with alloc = cache.alloc {
                cache.track_caller.insert(item, ans);
            }
        }
        if let Some(shared) = self.front.0.shared_front() {
            let _ = shared.put_track_caller(item, ans);
        }
        Some(ans)
    }
    fn location_adt(&self) -> Option<ItemKey> { self.front.location_adt() }
    fn caller_site(&self, owner: ItemKey, expr: blaze_typeck::ExprId) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> { self.front.caller_site(owner, expr) }
    fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> { self.front.caller_site_at(owner, offset) }
    fn def_site(&self, item: ItemKey) -> Result<blaze_build::CallerSite<'_>, blaze_build::SiteGap> { self.front.def_site(item) }
    fn expr_site(&self, owner: ItemKey, expr: blaze_typeck::ExprId) -> Option<u32> { self.front.expr_site(owner, expr) }
    fn fn_sig_meta(&self, item: ItemKey) -> blaze_build::FnSigMeta<'_> { self.front.fn_sig_meta(item) }
    fn c_variadic(&self, item: ItemKey) -> Option<u32> { self.front.c_variadic(item) }
    fn legacy_const_generics(&self, item: ItemKey) -> &[u32] { self.front.legacy_const_generics(item) }
    fn static_item(&self, item: ItemKey) -> Option<StaticItem> { self.front.static_item(item) }
    fn const_value(&self, item: ItemKey, args: &[PTy]) -> Option<&crate::seam::SeamData> { self.front.const_value(item, args) }
    fn const_block_value(&self, owner: ItemKey, block: blaze_typeck::ExprId, args: &[PTy]) -> Option<&crate::seam::SeamData> { self.front.const_block_value(owner, block, args) }
    fn promoted_value(&self, owner: ItemKey, borrow: blaze_typeck::ExprId, args: &[PTy]) -> Option<&crate::seam::SeamData> { self.front.promoted_value(owner, borrow, args) }
    fn const_fn_instance(&self, key: blaze_build::InstanceKey, ground: &mut PortableTys<'_>) -> Option<Instance> { self.front.const_fn_instance(key, ground) }
    fn const_vtable_ref(&self, key: blaze_build::vtable::VtableKey, ground: &mut PortableTys<'_>) -> Option<blaze_build::vtable::VtableRef> { self.front.const_vtable_ref(key, ground) }
    fn intrinsic(&self, item: ItemKey) -> Option<blaze_build::Intrinsic> { self.front.intrinsic(item) }
    fn witness_builtin(&self, item: ItemKey) -> Option<blaze_build::WitnessBuiltin> {
        self.front.witness_builtin(item)
    }
}

fn shared_resolve_lookup(
    shared: &crate::front2::program::lazy::SharedLazyFront,
    item: ItemKey,
    args: List,
    ground: &mut PortableTys<'_>,
    scratch: Alloc<'_>,
    key_bytes: &mut CapVec<u8>,
) -> (bool, Option<(ItemKey, List)>) {
    key_bytes.clear();
    let encoded = with alloc = scratch { encode_instance_into(item, args, ground.view(), key_bytes) };
    if encoded.is_err() {
        return (false, None);
    }
    let Some(val_bytes) = shared.get_resolve(key_bytes.as_slice()) else {
        return (true, None);
    };
    // Identity answers already name this worker's interned argument list.
    // Compare full canonical encodings before reusing the local IDs.
    if val_bytes.as_slice() == key_bytes.as_slice() {
        return (true, Some((item, args)));
    }
    (true, decode_instance(val_bytes.as_slice(), ground, scratch).ok())
}

fn shared_resolve_publish(
    shared: &crate::front2::program::lazy::SharedLazyFront,
    key_bytes: &[u8],
    key: (ItemKey, List),
    hit: (ItemKey, List),
    ground: PTys<'_>,
    scratch: Alloc<'_>,
) {
    if hit == key {
        let _ = shared.put_resolve(key_bytes, key_bytes);
        return;
    }
    let mut val_bytes = Covariant::new(CapVec::new(), scratch);
    let encoded = with alloc = scratch { encode_instance_into(hit.0, hit.1, ground, &mut val_bytes) };
    if encoded.is_ok() {
        let _ = shared.put_resolve(key_bytes, val_bytes.as_slice());
    }
}

/// The one interface a build asks the world through (F20; rule 30: the recorder of
/// code_reads.rs, no second one): the build's facts through [`Recorded`] over [`CachedFront`]
/// ([`Asking::world`]), and the questions beyond them (a call's instance, a C symbol) by its
/// own methods, each logged in `log` as it is answered.
struct Asking<'w, P> {
    front: CachedFront<'w, P>,
    log: &'w ReadLog<'static>,
}

impl<'w, P: FrontEnd> Asking<'w, P> {
    fn new(
        program: &'w P,
        i: usize,
        langs: &'w BackLangs,
        bodies: &'w Bodies<'w>,
        cache: &'w core::cell::RefCell<QueryCache>,
        log: &'w ReadLog<'static>,
    ) -> Asking<'w, P> {
        Asking { front: CachedFront { front: FrontAdts(program, i, &[], langs, bodies), cache }, log }
    }

    /// The build's facts, each answer logged.
    fn world(&self) -> Recorded<'_, 'static> {
        Recorded::new(&self.front, self.log)
    }

    /// The checked bodies (not a fact of the world: which fns this run checked).
    fn checked(&self) -> &'w [Option<Checked<'static>>] {
        self.front.front.4.checked
    }

    /// The instance a call of `called` from this build's fn runs (the seam's `resolve`, in the
    /// fn's world), logged (`ReadKind::Resolve`) with the refusal as given (`ask_resolve`).
    fn resolve(&self, called: Instance, ground: &mut PortableTys<'_>, scratch: Alloc<'_>) -> Result<(ItemKey, List), blaze_typeck::ResolveError> {
        let key = (called.item, called.args);
        // Internal and export binding record additional reads against the
        // caller. A replayed Resolve row alone cannot stand in for those.
        let program = self.front.front.0;
        let shareable = program.can_share_resolve(called.item, None);
        if shareable {
            let cache = self.front.cache.borrow();
            if let Some(&(hit, read)) = cache.resolve.get().0.get(&key) {
                if program.can_share_resolve(called.item, Some(hit.0)) {
                    if let Some(index) = read {
                        if let Some(answer) = cache.resolve_reads.as_slice().get(index) {
                            self.log.absorb(answer);
                            return Ok(hit);
                        }
                        // A missing read log invalidates the hit. Resolve it again below.
                    } else {
                        self.log.ask_resolve(called, Ok(hit), ground.view(), scratch);
                        return Ok(hit);
                    }
                }
            }
        }
        let shared = shareable.then(|| program.shared_front()).flatten();
        let mut key_bytes = Covariant::new(CapVec::new(), scratch);
        let key_encoded = if let Some(ref shared) = shared {
            let (ok, hit) = shared_resolve_lookup(shared, called.item, called.args, ground, scratch, &mut key_bytes);
            if let Some(hit) = hit {
                if program.can_share_resolve(called.item, Some(hit.0)) {
                    self.front.cache.borrow_mut().remember_resolve(called, hit, ground.view(), scratch, self.log);
                    return Ok(hit);
                }
            }
            ok
        } else {
            false
        };
        let answer = program.resolve(self.front.front.1, called.item, called.args, ground);
        match answer {
            Ok(hit) if shareable && program.can_share_resolve(called.item, Some(hit.0)) => {
                self.front.cache.borrow_mut().remember_resolve(called, hit, ground.view(), scratch, self.log);
                if key_encoded {
                    if let Some(ref shared) = shared {
                        shared_resolve_publish(shared, key_bytes.as_slice(), key, hit, ground.view(), scratch);
                    }
                }
            }
            Ok(_) | Err(_) => self.log.ask_resolve(called, answer, ground.view(), scratch),
        }
        answer
    }

    /// `called` with its fn item self resolved (fn_item_resolve.rs), that resolution logged.
    fn shim_self(&self, called: Instance, ground: &mut PortableTys<'static>, scratch: Alloc<'_>) -> Result<Instance, crate::clone_shim::NoteError> {
        let world = self.world();
        crate::fn_item_resolve::shim_self_resolved_by(self.front.front.0, &world, self.front.front.1, called, ground, |item, args, ground| {
            self.resolve(Instance { item, args }, ground, scratch)
        })
    }

    /// Static `s`'s C symbol (`None`: a record of its own), logged.
    fn foreign_static(&self, s: ItemKey) -> Option<&'w str> {
        let answer = self.front.front.0.foreign_static(s);
        self.log.ask_foreign_static(s, answer);
        answer
    }

    /// Fn row `c`'s C symbol when it is an `extern` block's fn (`None`: an instance of its
    /// own), logged under its item.
    fn foreign_fn(&self, c: usize) -> Option<&'w str> {
        let f = self.front.front.0.function(c)?;
        let answer = (f.kind == FnKind::Foreign).then_some(f.symbol);
        self.log.ask_foreign_fn(f.key, answer);
        answer
    }
}

/// Resolve the trait goal Clone<Self> to the selected builtin shim. The trait's
/// key is distinct from every method call (including field Clone::clone calls).
/// Its answer is the whole-program key argument list, never the shim's ABI args.
#[derive(Clone, Copy)]
struct CloneQuery {
    trait_: ItemKey,
    copy: Option<ItemKey>,
}

impl CloneQuery {
    fn new<P: FrontEnd>(program: &P, method: ItemKey) -> Result<Self, RunError> {
        let trait_ = program.lang_item(LangItem::Clone).map_err(RunError::Lang)?
            .ok_or(RunError::OneBody { key: method, why: "builtin clone has no Clone lang trait" })?;
        Ok(Self { trait_, copy: program.lang_item(LangItem::Copy).map_err(RunError::Lang)? })
    }

    fn select<P: FrontEnd>(
        self,
        program: &P,
        i: usize,
        shim: crate::clone_shim::CloneShim,
        facts: &dyn LayoutFacts,
        ground: &mut PortableTys<'_>,
        scratch: Alloc<'_>,
    ) -> Result<crate::clone_shim::ClonePlan, crate::clone_shim::NoteError> {
        shim.plan(self.copy, facts, ground, scratch, |trait_, ty, ground| program.holds(i, trait_, ty, ground))
    }
}

/// The questions of a read list beyond `Adts`, asked again of today's program in fn `i`'s
/// world, as [`Asking`] asked them.
struct Today<'p, P> {
    program: &'p P,
    i: usize,
    clone_query: Option<CloneQuery>,
    facts: &'p dyn LayoutFacts,
    scratch: Alloc<'p>,
    // Beyond::resolve can only return solver errors. Preserve grounding errors
    // for the enclosing verification before it accepts any answers.
    clone_error: Option<(ItemKey, BuildError)>,
    /// Each coroutine the rows name, laid again in full and digested (lay_states.rs `relay`).
    laid: &'p [(blaze_build::CoroutineOf, ContentId)],
}

impl<P: FrontEnd> reads::Beyond for Today<'_, P> {
    fn resolve(&mut self, item: ItemKey, args: List, ground: &mut PortableTys<'_>) -> Result<(ItemKey, List), blaze_typeck::ResolveError> {
        if let Some(query) = self.clone_query.filter(|query| query.trait_ == item) {
            let method = self.program.function(self.i).ok_or(ResolveError::NotGround { item })?.key;
            let called = Instance { item: method, args };
            let selected = crate::clone_shim::language_clone(self.program, called, ground)
                .map_err(crate::clone_shim::NoteError::Build)
                .and_then(|shim| match shim {
                    Some(shim) => query.select(self.program, self.i, shim, self.facts, ground, self.scratch),
                    None => Err(crate::clone_shim::NoteError::Resolve(ResolveError::NotGround { item })),
                });
            return match selected {
                Ok(plan) => Ok((method, plan.key_args)),
                // ask_resolve turns Missing into an unmade row, never a cached refusal.
                Err(crate::clone_shim::NoteError::Resolve(error))
                | Err(crate::clone_shim::NoteError::Build(BuildError::Select(error @ ResolveError::Missing(_)))) => Err(error),
                Err(crate::clone_shim::NoteError::Build(error)) => {
                    self.clone_error = Some((item, error));
                    Err(ResolveError::NotGround { item })
                }
            };
        }
        let shared = self.program.can_share_resolve(item, None).then(|| self.program.shared_front()).flatten();
        let scratch = ground.alloc();
        let mut key_bytes = Covariant::new(CapVec::new(), scratch);
        let key_encoded = if let Some(ref shared) = shared {
            let (ok, hit) = shared_resolve_lookup(shared, item, args, ground, scratch, &mut key_bytes);
            if let Some(hit) = hit {
                if self.program.can_share_resolve(item, Some(hit.0)) {
                    return Ok(hit);
                }
            }
            ok
        } else {
            false
        };
        let answer = self.program.resolve(self.i, item, args, ground);
        if let Ok(hit) = answer {
            if key_encoded && self.program.can_share_resolve(item, Some(hit.0)) {
                if let Some(ref shared) = shared {
                    shared_resolve_publish(shared, key_bytes.as_slice(), (item, args), hit, ground.view(), scratch);
                }
            }
        }
        answer
    }

    fn foreign_static(&mut self, item: ItemKey) -> Result<Option<&str>, ReadsError> {
        Ok(self.program.foreign_static(item))
    }

    fn foreign_fn(&mut self, item: ItemKey) -> Result<Option<&str>, ReadsError> {
        // Its row was made from its head before the read list was asked ([`verify_instance`]);
        // no row today: the row does not hold (code_reads.rs `verify_today`).
        let Some(c) = self.program.fn_index(item) else {
            return Err(ReadsError::Unanswered { kind: ReadKind::ForeignFn });
        };
        let f = self.program.function(c).ok_or(ReadsError::Unanswered { kind: ReadKind::ForeignFn })?;
        Ok((f.kind == FnKind::Foreign).then_some(f.symbol))
    }

    fn laid(&mut self, owner: ItemKey, ordinal: u32, args: List) -> Result<ContentId, ReadsError> {
        // `args` and each lay's were interned in the one ground table, so equal lists are one.
        self.laid
            .iter()
            .find(|(c, _)| c.owner == owner && c.ordinal == ordinal && c.owner_args == args)
            .map(|&(_, digest)| digest)
            .ok_or(ReadsError::Unanswered { kind: ReadKind::Laid })
    }

    fn poly_body_text(&mut self, item: ItemKey, scratch: Alloc<'_>) -> Result<Option<ContentId>, ReadsError> {
        let Some(c) = self.program.fn_index(item) else {
            return Err(ReadsError::Unanswered { kind: ReadKind::PolyBodyText });
        };
        let Some(text) = self.program.item_text(c) else {
            return Ok(None);
        };
        let impl_header = self.program.impl_header_text(c);
        let f = self.program.function(c).ok_or(ReadsError::Unanswered { kind: ReadKind::PolyBodyText })?;
        let sig = self.program.sig(c).ok_or(ReadsError::Unanswered { kind: ReadKind::PolyBodyText })?;
        // A signature the table does not hold today: the question is malformed, never a digest.
        crate::front2::poly_canon::poly_body_text_digest(text, impl_header, &sig, f.abi, self.program.verification_enabled(item), scratch)
            .map(Some)
            .map_err(|_| ReadsError::Malformed { kind: ReadKind::PolyBodyText, item })
    }
}

/// Whether code `entry`, found under an instance key of fn `tabled`, holds today: every row of
/// its read list asked again of today's program in `tabled`'s world (code_reads.rs
/// `verify_today`), no body checked but an opaque type's defining fn and the owner of a
/// coroutine whose state a row reads (laid again: lay_states.rs `relay`). Before the rows are
/// asked, what a fresh program answers only once made is made, by name, from each row: a fn's
/// head row (its ABI, unwinding, caller tracking, C symbol), a trait's object table, a static's
/// value, the constants the rows read (pulled as a make pulls them); an ADT head a row meets
/// unmade is made by the program's ask-again (`make_asked`) and the rows asked again, bounded
/// (rule 18). Only an item a row names that is gone today ([`unless_gone`]) or a row that
/// answers otherwise is `Stale`; every other refusal of these is the instance's error, returned
/// as its make returns it (rule 3: read as "stale" it rebuilt the entry, a whole make taken
/// as the route around an error, and hid the error behind the rebuild).
///
/// Whether a read-list row's verified answer is safe to share across workers through
/// [`crate::front2::program::lazy::SharedLazyFront::verify_answers`]. Coroutine layouts stay
/// per worker. A Resolve digest alone cannot prove that the binding is caller-independent.
#[inline]
fn is_shared_verify_kind(kind: ReadKind) -> bool {
    !matches!(kind, ReadKind::Resolve | ReadKind::Laid | ReadKind::CoroutineState | ReadKind::CoroutineNiche)
}

/// Checks whether a single raw read-list row `(bytes, answer)` is already verified by `answers`
/// (or by `shared` for worker-independent kinds, mirroring shared hits into `answers`).
#[inline]
fn verify_row_cached(
    bytes: &[u8],
    answer: ContentId,
    answers: &mut Answers<'_>,
    shared: Option<&SharedLazyFront>,
) -> bool {
    let Ok(kind) = reads::valid_question_head(bytes) else {
        return false;
    };
    if let Some(today) = answers.get(bytes) {
        return today == answer;
    }
    if is_shared_verify_kind(kind) && shared.is_some_and(|front| front.get_verify_answer(bytes) == Some(answer)) {
        answers.keep(bytes, answer);
        return true;
    }
    false
}

fn entry_read_rows(entry: &[u8]) -> Result<ReadRows<'_>, EntryError> {
    if entry.starts_with(crate::body_ids::LIR_STUB_MAGIC) {
        crate::body_ids::LirStubView::read(entry).map(|view| view.reads())
    } else {
        EntryView::read(entry).map(|view| view.reads())
    }
}

/// Check already decoded rows without reopening the enclosing code record.
pub fn reads_all_in_shared(mut rows: ReadRows<'_>, shared: &SharedLazyFront) -> bool {
    rows.all(|row| {
        let Ok((question, answer)) = row else { return false };
        reads::valid_question_head(question).is_ok_and(is_shared_verify_kind)
            && shared.get_verify_answer(question) == Some(answer)
    })
}

/// Cost per found entry of N rows: each row a hash lookup in the run's [`Answers`] (a
/// question many entries ask, the same ADT's layout, is asked of the front end once a run), or
/// one decode, one front-end answer and one digest; the preparation above is once per item a
/// run. Answers are kept only from an entry that held.
pub fn verify_instance<'n, T: Typing<RecordsProgram<'n>>>(
    program: &mut RecordsProgram<'n>,
    typing: &mut T,
    state: &mut MakerState,
    checks: &mut CheckCount,
    tabled: ItemKey,
    entry: &[u8],
) -> Result<Verdict, RunError> {
    verify_instance_rows(program, typing, state, checks, tabled, entry_read_rows(entry))
}

fn verify_instance_rows<'n, T: Typing<RecordsProgram<'n>>>(
    program: &mut RecordsProgram<'n>,
    typing: &mut T,
    state: &mut MakerState,
    checks: &mut CheckCount,
    tabled: ItemKey,
    rows: Result<ReadRows<'_>, EntryError>,
) -> Result<Verdict, RunError> {
    let MakerState { core, fn_frame } = state;
    let fn_guard = ResetOnDrop(fn_frame);
    let fn_erased = blaze_own::Erased::new(&*fn_guard.0);
    verify_instance_in(program, typing, core, checks, tabled, rows, fn_erased.handle())
}

fn verify_instance_in<P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    checks: &mut CheckCount,
    tabled: ItemKey,
    mut parsed: Result<ReadRows<'_>, EntryError>,
    fn_alloc: Alloc<'_>,
) -> Result<Verdict, RunError> {
    let shared = program.shared_front();
    if let Ok(rows) = &mut parsed {
        loop {
            let mut next = rows.clone();
            let Some(row) = next.next() else { return Ok(Verdict::Holds) };
            if !row.is_ok_and(|(question, answer)| {
                verify_row_cached(question, answer, &mut core.work.answers, shared.as_deref())
            }) {
                break;
            }
            *rows = next;
        }
    }
    let Some(i) = program.head_row(tabled)? else {
        return Err(RunError::OneBody { key: tabled, why: "a found code entry's fn has no row today (make_one.rs `verify_instance`)" });
    };
    let refused = |program: &P, error| with_name(program, i, |function| RunError::CodeRecord { function, error });
    let rows = parsed.map_err(|e| refused(&*program, CodeRecordError::Entry(e)))?;
    let mut owners = Covariant::new(blaze_hash::cap::OrderSet::new(), fn_alloc);
    // The coroutines whose states the rows read: laid again below, as the build's lay laid
    // them, before any row is asked.
    let mut roots = Covariant::new(CapVec::new(), fn_alloc);
    let mut root_keys = Covariant::new(CapSet::new(), fn_alloc);
    let mut held_tys = Covariant::new(CapVec::new(), fn_alloc);
    let mut held_kind: Option<ReadKind> = None;
    core.work.needs.clear();
    // The cursor starts at the first missed row. Its cache lookup already ran above.
    for (offset, row) in rows.clone().enumerate() {
        let (bytes, answer) = row.map_err(|e| refused(&*program, CodeRecordError::Entry(e)))?;
        if offset != 0 && verify_row_cached(bytes, answer, &mut core.work.answers, shared.as_deref()) {
            continue;
        }
        // Prepare any body-local items (`LibKey::INNER` set) declared inside `tabled` (same crate
        // prefix) before any head/static/const/read lookup, so macro-generated local fns (e.g.
        // `const_eval_select!` -> `runtime`, `thread_local!`) are filed in O(1) from `tabled`'s
        // body instead of scanning the crate (`ensure_local_index`) or returning `NotFound` ->
        // false `Verdict::Stale`.
        let kind = reads::valid_question_head(bytes).map_err(|e| refused(&*program, CodeRecordError::Reads(e)))?;
        let crate_prefix = tabled.0 >> 64;
        let name = bytes.get(9..).ok_or_else(|| refused(&*program, CodeRecordError::Reads(ReadsError::Question)))?;
        crate::body_ids::each_item(name, |k| {
            if crate::front2::program::lazy::typed::is_local(k) && (k.0 >> 64) == crate_prefix && k != tabled {
                program.prepare_local_read(k, &[tabled]);
            }
        }).map_err(|error| {
            use crate::body_ids::NameError;
            use crate::symbols::SymbolError;
            let why = match error {
                NameError::Truncated { at } => SymbolError::Truncated { at },
                NameError::Tag { tag, at } => SymbolError::UnknownTag { tag, at },
                NameError::Ref { at } => SymbolError::Ref { at },
                NameError::Trailing { at } => SymbolError::Trailing { at },
            };
            refused(&*program, CodeRecordError::Reads(ReadsError::Symbol { kind, item: tabled, why }))
        })?;
        match kind {
            ReadKind::Laid | ReadKind::CoroutineState | ReadKind::CoroutineNiche
            | ReadKind::Abi
            | ReadKind::Nounwind
            | ReadKind::TrackCaller
            | ReadKind::Resolve
            | ReadKind::Normalize
            | ReadKind::DropImpl
            | ReadKind::DropWithImpl
            | ReadKind::FnMode
            | ReadKind::CVariadic
            | ReadKind::LegacyConstGenerics
            | ReadKind::ForeignFn
            | ReadKind::PolyBodyText
            | ReadKind::ObjectTrait
            | ReadKind::OpaqueHidden
            | ReadKind::Static
            | ReadKind::ForeignStatic
            | ReadKind::Const
            | ReadKind::ConstBlock
            | ReadKind::Promoted => {}
            ReadKind::Adt | ReadKind::Repr | ReadKind::Discriminant | ReadKind::ValidRange => continue,
        }
        let (kind, extra, item, list) = reads::question(bytes, &mut core.work.ground, fn_alloc).map_err(|e| refused(&*program, CodeRecordError::Reads(e)))?;
        let stale = Verdict::Stale { kind, item };
        let expr = u32::try_from(extra).ok().map(blaze_typeck::ExprId);
        let need = match kind {
            ReadKind::Laid | ReadKind::CoroutineState | ReadKind::CoroutineNiche => {
                let Ok(ordinal) = u32::try_from(extra) else {
                    return Err(refused(&*program, CodeRecordError::Reads(ReadsError::Question)));
                };
                let args = core.work.ground.view().list(list).map_err(|_| refused(&*program, CodeRecordError::Reads(ReadsError::Question)))?;
                if !args.is_empty() {
                    held_kind.get_or_insert(kind);
                    with alloc = fn_alloc { held_tys.extend_from_slice(args); }
                }
                let c = blaze_build::CoroutineOf { owner: item, owner_args: list, ordinal };
                with alloc = fn_alloc {
                    if root_keys.insert((c.owner, c.owner_args, c.ordinal)) {
                        roots.push(c);
                    }
                }
                continue;
            }
            ReadKind::TrackCaller => {
                if unless_gone(program.head_row(item))?.is_none() {
                    return Ok(stale);
                }
                let args = core.work.ground.view().list(list).map_err(|_| refused(&*program, CodeRecordError::Reads(ReadsError::Question)))?;
                if !args.is_empty() {
                    held_kind.get_or_insert(kind);
                    with alloc = fn_alloc { held_tys.extend_from_slice(args); }
                }
                continue;
            }
            ReadKind::Resolve | ReadKind::Normalize | ReadKind::DropImpl | ReadKind::DropWithImpl => {
                let args = core.work.ground.view().list(list).map_err(|_| refused(&*program, CodeRecordError::Reads(ReadsError::Question)))?;
                if !args.is_empty() {
                    held_kind.get_or_insert(kind);
                    with alloc = fn_alloc { held_tys.extend_from_slice(args); }
                }
                continue;
            }
            // Each answered from the fn's row (lazy front_end.rs: tabled rows only): its row
            // made from its head; the row's answer decides whether it holds.
            ReadKind::Abi
            | ReadKind::Nounwind
            | ReadKind::FnMode
            | ReadKind::CVariadic
            | ReadKind::LegacyConstGenerics
            | ReadKind::ForeignFn
            | ReadKind::PolyBodyText => {
                if unless_gone(program.head_row(item))?.is_none() {
                    return Ok(stale);
                }
                continue;
            }
            ReadKind::ObjectTrait => {
                if unless_gone(program.object_table(item))?.is_none() {
                    return Ok(stale);
                }
                continue;
            }
            ReadKind::OpaqueHidden => {
                // Named by its owner row (code_reads.rs `Recorded::opaque_hidden`): `item` is
                // the fn whose head made it, checked here, by name, though no body of this
                // program named it yet (a fn declared in a body); an alias's is its defining
                // fn (`FrontEnd::opaque_definer`'s rule). A miss is the build's refusal.
                let Ok(index) = u32::try_from(extra) else {
                    return Err(refused(&*program, CodeRecordError::Reads(ReadsError::Question)));
                };
                let args = core.work.ground.view().list(list).map_err(|_| refused(&*program, CodeRecordError::Reads(ReadsError::Question)))?;
                if !args.is_empty() {
                    held_kind.get_or_insert(kind);
                    with alloc = fn_alloc { held_tys.extend_from_slice(args); }
                }
                let definer = if crate::front2::tait::of_alias(index) { program.alias_definer(item).ok() } else { Some(item) };
                if let Some(owner) = definer {
                    with alloc = fn_alloc { owners.insert(owner); }
                }
                continue;
            }
            ReadKind::Static | ReadKind::ForeignStatic => {
                if unless_gone(program.prepare_static_read(item))? != Some(true) {
                    return Ok(stale);
                }
                continue;
            }
            ReadKind::Const => ConstNeed::Item(item),
            ReadKind::ConstBlock | ReadKind::Promoted => {
                let Some(expr) = expr else {
                    return Err(refused(&*program, CodeRecordError::Reads(ReadsError::Question)));
                };
                if kind == ReadKind::ConstBlock {
                    ConstNeed::Block { owner: item, block: expr }
                } else {
                    ConstNeed::Promoted { owner: item, borrow: expr }
                }
            }
            ReadKind::Adt | ReadKind::Repr | ReadKind::Discriminant | ReadKind::ValidRange => continue,
        };
        let args = core.work.ground.view().list(list).map_err(|_| refused(&*program, CodeRecordError::Reads(ReadsError::Question)))?;
        core.work.needs.push(need, args).map_err(|error| with_name(program, i, |function| RunError::Build { function, error, range: None }))?;
    }
    // An opaque type's hidden type is its defining fn's check's (coroutines.rs `opaque_hidden`);
    // a required trait fn's RPITIT has no body and needs only its signature row (`head_row`).
    for &owner in owners.iter() {
        let gone = Verdict::Stale { kind: ReadKind::OpaqueHidden, item: owner };
        let Some(at) = unless_gone(core.ensure(program, typing, owner, checks, fn_alloc))? else {
            return Ok(gone);
        };
        if at.is_none() {
            let Some(row) = unless_gone(program.head_row(owner))?.flatten() else {
                return Ok(gone);
            };
            if let Some(entry) = (&mut *core.asked).get_mut(&owner) {
                *entry = Some(row);
            }
        }
    }
    // Ensure opaque definers, closure/coroutine owners, object tables, and fn heads referenced in
    // any read-list instance arguments (`TrackCaller`, `Resolve`, `Normalize`, `DropImpl`,
    // `OpaqueHidden`, `Laid`, `CoroutineState`, `CoroutineNiche`) so `verify_today` sees the same
    // concrete impl / closure captures / hidden types as during build, and rows referencing a
    // closure or opaque whose owner is gone today (e.g. a `#[cfg(test)]` fn when building non-test)
    // return `Verdict::Stale` instead of `Gap::ForeignClosure`.
    if !held_tys.is_empty() {
        held_tys.sort_unstable();
        dedup_sorted(&mut held_tys);
        if !verify_held(program, typing, core, checks, &held_tys, tabled, fn_alloc)? {
            return Ok(Verdict::Stale { kind: held_kind.unwrap_or(ReadKind::TrackCaller), item: tabled });
        }
    }
    // Also include any coroutine held by value in the constant needs' arguments (e.g.
    // `Box::new(async move { .. })` verifying `<{coroutine} as SizedTypeProperties>::LAYOUT`),
    // laid BEFORE `const_at::pull` below so constant evaluation sees their laid `StateShape`s.
    if !core.work.needs.is_empty() {
        let mut need_tys = Covariant::new(CapVec::new(), fn_alloc);
        for (_, a) in core.work.needs.iter() {
            with alloc = fn_alloc { need_tys.extend_from_slice(a); }
        }
        need_tys.sort_unstable();
        dedup_sorted(&mut need_tys);
        // Ensure any closure/coroutine/opaque owners, object tables, and fn heads referenced in
        // `need_tys` (including closures owned by `tabled` itself, which has only had `head_row`
        // called above, not `core.ensure`) so `referenced_coroutines` and `const_at::pull` find
        // their closure capture layouts instead of returning a false `Verdict::Stale`.
        let gone = Verdict::Stale { kind: ReadKind::Const, item: tabled };
        if !verify_held(program, typing, core, checks, &need_tys, tabled, fn_alloc)? {
            return Ok(gone);
        }
        let mut ask_progress = AskProgress::new_in(fn_alloc);
        let mut checked_owners = 0usize;
        while !need_tys.is_empty() {
            let found = core.with_bodies(tabled, fn_alloc, |bodies, work| {
                let facts = FrontAdts(&*program, i, &[], &work.langs, bodies);
                crate::front2::coroutine_needs::referenced_coroutines(&mut work.ground, &need_tys, &facts, fn_alloc)
            })?;
            match found {
                Ok(extra) => {
                    with alloc = fn_alloc {
                        for c in extra {
                            if root_keys.insert((c.owner, c.owner_args, c.ordinal)) {
                                roots.push(c);
                            }
                        }
                    }
                    break;
                }
                Err(
                    BuildError::OpaqueOwnerUnchecked { owner, .. }
                    | BuildError::ClosureOwnerUnchecked { owner, .. }
                    | BuildError::CoroutineOwnerUnchecked { owner, .. },
                ) if checked_owners < MOST_HELD_COROUTINES => {
                    checked_owners += 1;
                    let Some(at) = unless_gone(core.ensure(program, typing, owner, checks, fn_alloc))? else {
                        return Ok(gone);
                    };
                    if at.is_none() {
                        return Err(unchecked_owner(&*program, i, owner));
                    }
                }
                // As the make's `pull_constants_until_done`: progress-gated `AskProgress`
                // (`MOST_PROGRESS_ROUNDS`) so wide/deep transitive ADT graphs (e.g.
                // `core::mem::align_of<ReadError>`) materialize all ADT heads instead of stopping
                // at `MOST_ROUNDS` (256). What was noted naming an item gone today (`unless_gone`,
                // or a gone ADT key absent from today's program): stale.
                Err(error) => {
                    if build_error_asks_again(&error) && ask_progress.allow_key(build_error_ask_key(&error)) {
                        let Some(made) = unless_gone(program.make_asked(i))? else {
                            return Ok(gone);
                        };
                        if made {
                            continue;
                        }
                    }
                    if matches!(error, BuildError::NoAdt { adt } | BuildError::MissingRecord { item: adt } if program.adt_is_gone(adt)) {
                        return Ok(gone);
                    }
                    return Err(with_name(program, i, |function| RunError::Build { function, error, range: None }));
                }
            }
        }
    }
    // The coroutine states the rows (and constant needs) read, laid again as the build's lay laid
    // them (lay_states.rs `relay`: the same order, the same `lay_one`), so a `CoroutineState` or
    // `CoroutineNiche` row or constant evaluation is asked of the same facts and a `Laid` row
    // compared with the same digest: a row moves only when its answer does. An owner not checked
    // is checked and an ADT head a lay met unmade is made, then the lay again (bounded, rule 18);
    // an owner gone today leaves the entry stale; a lay refused with nothing left to make is
    // the instance's refusal, returned (rule 3), never read as "stale".
    let mut relaid = Covariant::new(CapVec::new(), fn_alloc);
    let mut recorded = Covariant::new(CapVec::new(), fn_alloc);
    let mut lay_owners = 0usize;
    let mut lay_asks = AskProgress::new_in(fn_alloc);
    while !roots.is_empty() {
        let out = core.with_bodies(tabled, fn_alloc, |bodies, work| {
            super::lay_states::relay(&*program, &work.langs, bodies, &work.query_cache, &mut work.ground, &mut work.layouts, i, &roots, fn_alloc)
        })?;
        let stale = Verdict::Stale { kind: ReadKind::Laid, item: tabled };
        match out {
            Ok(super::lay_states::Relaid::Done { recorded: r, laid }) => {
                recorded = r;
                relaid = laid;
                break;
            }
            Ok(super::lay_states::Relaid::Unchecked(owner)) => {
                lay_owners += 1;
                if lay_owners > MOST_HELD_COROUTINES {
                    let error = BuildError::UnsupportedSig { what: "a found entry whose coroutine states needed more than 4096 owner fns checked to lay again" };
                    return Err(with_name(program, i, |function| RunError::Build { function, error, range: None }));
                }
                let Some(at) = unless_gone(core.ensure(program, typing, owner, checks, fn_alloc))? else {
                    return Ok(stale);
                };
                if at.is_none() {
                    return Err(unchecked_owner(&*program, i, owner));
                }
            }
            Err(e) => {
                if asks_again(&e) && lay_asks.allow(&e) {
                    // What was noted naming an item gone today ([`unless_gone`]): stale.
                    match unless_gone(program.make_asked(i))? {
                        None => return Ok(stale),
                        Some(true) => continue,
                        Some(false) => {}
                    }
                }
                if let RunError::Build { error: BuildError::NoAdt { adt } | BuildError::MissingRecord { item: adt }, .. } = &e {
                    if program.adt_is_gone(*adt) {
                        return Ok(stale);
                    }
                }
                return Err(e);
            }
        }
    }
    // The constants the rows read, pulled as a make pulls them (`pull_constants`), with the
    // relaid coroutine states visible to constant evaluation: a constant refused with nothing
    // left to make is the instance's refusal (`RunError::ConstAt`, as the make returns it),
    // never "stale". Every way out passes the forgetting below.
    let verdict = 'asked: {
        let mut pull_asks = AskProgress::new_in(fn_alloc);
        while !core.work.needs.is_empty() {
            let MakerCore { checked, tables, work, .. } = &mut *core;
            let Some(table) = tables.as_mut() else {
                break 'asked Err(tables_gone(tabled));
            };
            let Err(refusal) = crate::front2::const_at::pull(
                &mut *program,
                &work.needs,
                work.ground.view(),
                &mut table.const_at,
                crate::front2::const_at::BuildFacts::new(&table.closures, &table.coroutines).with_checked(checked.as_slice()),
            ) else {
                break;
            };
            if pull_asks.allow_key(const_at_ask_key(&refusal)) {
                match unless_gone(program.make_asked(i)) {
                    Ok(Some(true)) => continue,
                    Ok(Some(false)) => {}
                    // What was noted names an item gone today ([`unless_gone`]): stale.
                    Ok(None) => break 'asked Ok(Verdict::Stale { kind: ReadKind::Const, item: tabled }),
                    Err(e) => break 'asked Err(e),
                }
            }
            if let crate::front2::const_at::ConstAtWhy::Eval(crate::front2::consts::ConstFail::AdtRow { adt, .. }) = &refusal.why {
                if program.adt_is_gone(*adt) {
                    break 'asked Ok(Verdict::Stale { kind: ReadKind::Const, item: tabled });
                }
            }
            let path = program.item_named(refusal.need.item());
            break 'asked Err(with_name(program, i, |function| RunError::ConstAt { function, refusal, path }));
        }
        verify_rows(program, core, i, tabled, rows, &relaid, shared.as_deref(), fn_alloc)
    };
    // The states laid again above were built into nothing: forgotten, so a make that follows
    // lays and builds them (lay_states.rs `forget_laid`).
    if let Some(t) = core.tables.as_ref() {
        forget_laid_in(&t.coroutines, &recorded, core.work.ground.view());
    }
    verdict
}

/// A reference may be used both by a call and as a value. The value wins.
/// Mark by directory place, since several RefIds can name the same target.
fn address_uses<'a>(
    view: blaze_lir::View<'_>, count: usize, alloc: Alloc<'a>,
) -> Result<Covariant<'a, CapVec<bool>>, BuildError> {
    use blaze_lir::func::{AsmOperandKind, RefId};
    let mut taken = with alloc = alloc { Covariant::new(CapVec::from_elem(false, count), alloc) };
    if view.refs.is_empty() {
        return Ok(taken);
    }
    let mut mark = |id| -> Result<(), BuildError> {
        if let Some(place) = session::func_place(&view, id) {
            *taken.get_mut(place).ok_or(BuildError::Malformed {
                what: "LIR function address outside the instance directory",
            })? = true;
        }
        Ok(())
    };
    for at in 0..view.len() {
        if view.op(at) == blaze_lir::Op::FuncAddr {
            mark(view.operands(at).reference())?;
        }
    }
    for reloc in view.data_relocs {
        mark(RefId(reloc.target))?;
    }
    for operand in view.asm_operands {
        if matches!(AsmOperandKind::from_byte(operand.kind), Some(AsmOperandKind::Sym)) {
            mark(RefId(operand.aux))?;
        }
    }
    Ok(taken)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DirectCalls {
    All,
    Normal,
}

/// Extracts sorted, deduplicated direct `Space::Func` callee symbols from a verified LIR view
/// (`Op::Call`, `Op::Invoke`, `Op::TailCall`), excluding `Op::FuncAddr` and C externs.
fn extract_lir_direct_calls<'f>(
    view: blaze_lir::View<'_>,
    funcs: &[Callee<'_>],
    selection: DirectCalls,
    alloc: Alloc<'f>,
) -> Covariant<'f, CapVec<[u8; 32]>> {
    let places = (0..=u32::MAX)
        .take(view.blocks())
        .map(blaze_lir::Block)
        .filter(|&block| selection == DirectCalls::All || view.block_kind(block) == blaze_lir::BlockKind::Normal)
        .flat_map(|block| view.block(block))
        .filter_map(|at| {
            if !matches!(view.op(at), blaze_lir::Op::Call | blaze_lir::Op::Invoke | blaze_lir::Op::TailCall) {
                return None;
            }
            session::func_place(&view, session::call_ref(&view, at)?)
        });
    resolve_direct_calls(places, funcs, alloc)
}

fn resolve_direct_calls<'f>(
    places: impl Iterator<Item = usize>,
    funcs: &[Callee<'_>],
    alloc: Alloc<'f>,
) -> Covariant<'f, CapVec<[u8; 32]>> {
    let mut out = Covariant::new(CapVec::new(), alloc);
    for place in places {
        if let Some(&Callee::Symbol(sym)) = funcs.get(place) {
            with alloc = alloc { out.push(sym.0); }
        }
    }
    out.sort_unstable();
    dedup_sorted(&mut out);
    out
}

/// A front-end ask of [`verify_instance`] split by what failed (rule 3): `Ok(None)` only where
/// an item asked of is gone from today's program, so the row that named it cannot hold and the
/// entry is stale. Two refusals say "gone": `LazyRefusal::NotFound` (the lazy program searched
/// the key's crate and found no item), and an impl question the ask-again (`make_asked`) made
/// for a row that names a nominal type or trait whose key neither the key map nor its crate's
/// records hold today (`ImplQuestionError::NoLibraryKey`: an entry made in a world that had the
/// item, e.g. a `cfg(test)` type of a crate built as the crate under test, found by a world
/// that builds that crate without it). A records read that failed on the way is filed by the
/// source where it was met (front2/source.rs `key_beginning`), not hidden here. Every other
/// refusal is returned as the instance's error, as its make returns it; the make that follows
/// a stale entry meets any question that is really the instance's and refuses it by name.
pub(crate) fn unless_gone<T>(asked: Result<T, RunError>) -> Result<Option<T>, RunError> {
    match asked {
        Ok(answer) => Ok(Some(answer)),
        Err(RunError::Front2(Front2Refusal::Lazy(LazyRefusal::NotFound { .. }))) => Ok(None),
        Err(RunError::Front2(Front2Refusal::Asked {
            error:
                crate::front2::check::CheckFail::ImplQuestion {
                    error: crate::front2::buckets::ImplQuestionError::NoLibraryKey { .. },
                    ..
                },
            ..
        })) => Ok(None),
        Err(error) => Err(error),
    }
}

/// What the ground types `tys` a found entry's rows read hold, made before the rows are asked,
/// as [`run_instance_loop`] makes them for its instance ([`held_owners_slice`]): each opaque's
/// defining fn whose head is loaded, each `dyn` principal's object table, each fn item's head
/// row, each closure, coroutine and opaque owner checked. `Ok(false)`: an item they name is
/// gone today ([`unless_gone`]); every other refusal is returned.
fn verify_held<P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    checks: &mut CheckCount,
    tys: &[PTy],
    tabled: ItemKey,
    fn_alloc: Alloc<'_>,
) -> Result<bool, RunError> {
    let Held { owners, items, objects, missing_opaques } = held_owners_slice(&*program, core.work.ground.view(), tys, None, tabled, fn_alloc)?;
    for &opaque in missing_opaques.iter() {
        let Some(loaded) = unless_gone(program.opaque_head(opaque))? else { return Ok(false) };
        // A definer not found is the row's to refuse by name, as the make leaves it to its
        // build (`MakerState::owners_named`).
        if loaded {
            if let Some(Ok(owner)) = program.opaque_definer(opaque) {
                if unless_gone(core.ensure(program, typing, owner, checks, fn_alloc))?.is_none() {
                    return Ok(false);
                }
            }
        }
    }
    for &object in objects.iter() {
        if unless_gone(program.object_table(object))?.is_none() {
            return Ok(false);
        }
    }
    for &item in items.iter() {
        if unless_gone(program.head_row(item))?.is_none() {
            return Ok(false);
        }
    }
    for &owner in owners.iter() {
        if unless_gone(core.ensure(program, typing, owner, checks, fn_alloc))?.is_none() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// [`verify_instance`]'s asking: every remaining row asked again (code_reads.rs
/// `verify_today`) over the states laid again (`relaid`), by rounds while the program makes
/// what the rows noted unmade.
#[expect(clippy::too_many_arguments, reason = "verification takes the function, read cursor, laid states, and shared answers")]
fn verify_rows<P: FrontEnd>(
    program: &mut P,
    core: &mut MakerCore,
    i: usize,
    tabled: ItemKey,
    rows: ReadRows<'_>,
    relaid: &[(blaze_build::CoroutineOf, ContentId)],
    shared: Option<&SharedLazyFront>,
    fn_alloc: Alloc<'_>,
) -> Result<Verdict, RunError> {
    let refused = |program: &P, error| with_name(program, i, |function| RunError::CodeRecord { function, error });
    let mut rounds = AskProgress::new_in(fn_alloc);
    // Reuse Resolve rows only within this verification. Today::resolve can
    // still reuse canonical instances after checking both ends of the binding.
    let mut known = Answers::new_in(fn_alloc);
    for row in rows.clone() {
        let (question, _) = row.map_err(|e| refused(&*program, CodeRecordError::Entry(e)))?;
        if let Some(answer) = core.work.answers.get(question) {
            known.keep(question, answer);
        }
    }
    // Keep safe answers learned during Needs rounds, and publish once the whole entry holds.
    let mut publish = guard(CapVec::new(), fn_alloc);
    let clone_query = if program.lang_trait_fn(LangItem::Clone, "clone") == Some(tabled) {
        Some(CloneQuery::new(program, tabled)?)
    } else {
        None
    };
    loop {
        let (verified, clone_error) = core.with_bodies(tabled, fn_alloc, |bodies, work| {
            let front = FrontAdts(&*program, i, &[], &work.langs, bodies);
            let mut today = Today {
                program: &*program, i, clone_query, facts: &front, scratch: fn_alloc, clone_error: None, laid: relaid,
            };
            let result = reads::verify_today(
                rows.clone(), &front, &mut today, &mut known, true, &mut work.ground, fn_alloc,
                |kind, question, answer| {
                    if kind != ReadKind::Resolve {
                        work.answers.keep(question, answer);
                    }
                    if shared.is_some() && is_shared_verify_kind(kind) {
                        with alloc = fn_alloc {
                            publish.0.push((question, answer));
                        }
                    }
                },
            );
            (result, today.clone_error)
        })?;
        let verified = verified.map_err(|e| refused(&*program, CodeRecordError::Reads(e)))?;
        if let Some((item, error)) = clone_error {
            // A new capture may need a lazy ADT head, or the recorded closure
            // ordinal may have vanished even though its owner still exists.
            let stale = Verdict::Stale { kind: ReadKind::Resolve, item };
            if build_error_asks_again(&error) {
                if rounds.allow_key(build_error_ask_key(&error)) && unless_gone(program.make_asked(i))? == Some(true) {
                    continue;
                }
                return Ok(stale);
            }
            if build_error_unchecked_owner(&error).is_some() {
                return Ok(stale);
            }
            return Err(with_name(program, i, |function| RunError::Build { function, error, range: None }));
        }
        match verified.verdict {
            Verdict::Holds => {
                if let Some(shared) = shared {
                    for &(question, answer) in publish.0.iter() {
                        shared.put_verify_answer(question, answer);
                    }
                }
                return Ok(Verdict::Holds);
            }
            // A row asked before the record it reads was made (a lazy front's unmade ADT head:
            // its `repr`, `valid_range`, `discriminant` answer `Missing`, D194): a NEED, never
            // compared. What the rows noted is made and they are asked again; nothing made (the
            // item is gone today), the need is handed up as a need (the walk's first moved row
            // then says so) and the make that follows meets the question itself. A
            // refusal of the making is the instance's error, never "stale".
            // What the rows noted naming an item gone today ([`unless_gone`]: an impl question
            // about a type no crate of today's program holds) is a row that cannot hold: stale.
            needs @ Verdict::Needs { kind, item, .. } => {
                if rounds.allow_key(Some(AskKey::Row(kind, item))) {
                    match unless_gone(program.make_asked(i))? {
                        Some(true) => continue,
                        Some(false) => {}
                        None => return Ok(Verdict::Stale { kind, item }),
                    }
                }
                return Ok(needs);
            }
            // A row answered otherwise: what the rows asked is made (a row may differ only for
            // a fact asked of another, unmade record) and they are asked again; nothing made,
            // or what they noted names an item gone today, the entry is stale.
            stale @ Verdict::Stale { kind, item } => {
                if rounds.allow_key(Some(AskKey::Row(kind, item))) && unless_gone(program.make_asked(i))? == Some(true) {
                    continue;
                }
                return Ok(stale);
            }
        }
    }
}

/// Phase 1 of making one instance: lays out coroutine states and lowers the body to LIR
/// (`blaze_build::build`) inside the per-function bump frame `fn_alloc`, recording Phase 1's reads
/// in `work.reads`. Returns an owned [`BuiltPhase`] so Phase 2 can retry
/// reference/vtable resolution without ever rebuilding LIR.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "per-function front-end context, build policy, and allocator")]
fn build_lir_phase<'f, P: FrontEnd>(
    program: &P,
    bodies: &Bodies<'_>,
    work: &mut Work,
    i: usize,
    instance: Instance,
    witness_trampoline: Option<&WitnessTrampolinePlan>,
    stream_cold_air: bool,
    fn_alloc: Alloc<'f>,
) -> Result<Phase1<'f>, RunError> {
    let function = program.function(i).ok_or_else(|| missing_row(i))?;
    let signature = || program.sig(i).ok_or_else(|| missing_row(i));
    let name = || function.named();
    if instance.item == blaze_build::vtable::VWT_ENUM_TAG_ITEM {
        work.reads.clear();
        let tag = blaze_build::vtable::VwtEnumTag::of(instance, work.ground.view())
            .ok_or(BuildError::Malformed { what: "invalid value witness enum tag instance" });
        let built = tag.and_then(|tag| tag.build(fn_alloc))
            .map_err(|error| build_refusal(program, name(), None, error))?;
        return Ok(Phase1::Built(BuiltPhase::Generated(built)));
    }
    if let Some(trampoline) = witness_trampoline {
        let malformed = |_| RunError::Build {
            function: name(),
            error: BuildError::Malformed { what: "a witness trampoline's arguments past the ground table" },
            range: None,
        };
        work.reads.clear();
        let asking = Asking::new(program, i, &work.langs, bodies, &work.query_cache, &work.reads);
        let adts = asking.world();
        work.reads.ask_poly_body_text(function.key, trampoline.poly_digest);
        let tables = trampoline.tables.get(..usize::from(trampoline.table_count)).ok_or_else(|| RunError::Build {
            function: name(),
            error: BuildError::Malformed { what: "witness trampoline table count exceeds its table storage" },
            range: None,
        })?;
        for &table in tables {
            if !is_synthetic_item_key(table.principal) {
                let _ = adts.object_trait(table.principal);
            }
        }
        let args = with alloc = fn_alloc {
            Covariant::new(CapVec::from_slice(work.ground.view().list(instance.args).map_err(malformed)?), fn_alloc)
        };
        let mut subst = Subst { args: &args, ground: &mut work.ground, scratch: fn_alloc };
        let built = blaze_build::build_witness_trampoline(
            function.key,
            &signature()?,
            trampoline.witness_target,
            tables,
            &mut subst,
            &adts,
            fn_alloc,
        )
        .map_err(|error| build_refusal(program, name(), None, error))?;
        return Ok(Phase1::Built(BuiltPhase::Generated(built)));
    }
    let ctor_row = if matches!(function.kind, FnKind::Ctor) && function.body.is_none() {
        program.ctor_of(function.key).map(|(_, variant)| variant)
    } else {
        None
    };
    // A shim reader's `Err` (the instance's arguments past the ground table) is this
    // instance's refusal, never "not this shim".
    let shim_refused = |error| RunError::Build { function: name(), error, range: None };
    let builtin_clone = match function.body {
        None if instance.item == function.key => crate::clone_shim::language_clone(program, instance, &work.ground).map_err(shim_refused)?,
        None | Some(_) => None,
    };
    let builtin_from = match function.body {
        None if instance.item == function.key && builtin_clone.is_none() => crate::clone_shim::language_from(program, instance, &work.ground).map_err(shim_refused)?,
        None | Some(_) => None,
    };
    let builtin_fn_ptr = if instance.item == function.key && builtin_clone.is_none() && builtin_from.is_none() {
        crate::clone_shim::language_fn_ptr(program, instance, &work.ground).map_err(shim_refused)?
    } else {
        None
    };
    let is_own_instance = instance.item == function.key;
    let is_vtable_shim = !is_own_instance && blaze_build::vtable_shim_of(instance, work.ground.view()).is_some();
    let is_reify_shim = !is_own_instance && blaze_build::reify_shim_of(instance, work.ground.view()).is_some();
    let is_test_report_shim = !is_own_instance && blaze_build::test_report_shim_of(instance, work.ground.view()).is_some();
    let is_fn_shim = crate::fn_shim::fn_shim_for(&FrontAdts(program, i, &[], &work.langs, bodies), instance, &work.ground, is_own_instance).map_err(shim_refused)?.is_some();
    let checked = match (function.body, bodies.checked.get(i).and_then(Option::as_ref)) {
        (Some((body, _)), Some(done)) => Some((body, done)),
        (None, _) | (Some(_), None) if ctor_row.is_some()
            || builtin_clone.is_some()
            || builtin_from.is_some()
            || builtin_fn_ptr.is_some()
            || is_vtable_shim
            || is_reify_shim
            || is_test_report_shim
            || is_fn_shim =>
        {
            None
        }
        (None, _) | (Some(_), None) => return Err(callee_refusal(program, name(), instance.args, instance, crate::callee_shown::CalleeGap::NoBody, work.ground.view())),
    };
    let malformed = |_| RunError::Build { function: name(), error: BuildError::Malformed { what: "an instance's arguments past the ground table" }, range: None };
    work.reads.clear();
    let asking = Asking::new(program, i, &work.langs, bodies, &work.query_cache, &work.reads);
    let adts = asking.world();
    let vtable_shim = if instance.item == function.key {
        None
    } else {
        blaze_build::vtable_shim_of(instance, work.ground.view())
            .map(|target| super::vtable_shim_plan(&adts, target, &work.ground))
            .transpose()
            .map_err(shim_refused)?
    };
    let reify = if instance.item == function.key || vtable_shim.is_some() { None } else { blaze_build::reify_shim_of(instance, work.ground.view()) };
    let test_report = if instance.item == function.key || vtable_shim.is_some() || reify.is_some() {
        None
    } else {
        blaze_build::test_report_shim_of(instance, work.ground.view())
    };
    let mono_outline = if instance.item == function.key || vtable_shim.is_some() || reify.is_some() || test_report.is_some() {
        None
    } else {
        blaze_build::mono_outline_of(instance, work.ground.view())
    };
    let witness_body = if instance.item == function.key || vtable_shim.is_some() || reify.is_some() || test_report.is_some() || mono_outline.is_some() {
        None
    } else {
        blaze_build::witness_body_of(instance, work.ground.view())
    };
    let coroutine = if instance.item == function.key || vtable_shim.is_some() || reify.is_some() || test_report.is_some() || mono_outline.is_some() || witness_body.is_some() {
        None
    } else {
        crate::front2::coroutines::part_of(&adts, instance, &work.ground)
    };
    let shim = if vtable_shim.is_some() || reify.is_some() || test_report.is_some() || mono_outline.is_some() || witness_body.is_some() || coroutine.is_some() {
        None
    } else {
        crate::fn_shim::fn_shim_for(&adts, instance, &work.ground, is_own_instance).map_err(shim_refused)?
    };
    let closure = if instance.item == function.key || vtable_shim.is_some() || reify.is_some() || test_report.is_some() || mono_outline.is_some() || witness_body.is_some() || shim.is_some() || coroutine.is_some() {
        None
    } else {
        let first = work.ground.view().list(instance.args).map_err(malformed)?.first().copied();
        let of = first.and_then(|t| blaze_build::closure_of(work.ground.view(), t));
        let which = [blaze_build::FnTrait::Fn, blaze_build::FnTrait::FnMut, blaze_build::FnTrait::FnOnce]
            .into_iter()
            .find(|&w| adts.fn_trait_method(w) == Some(instance.item));
        match (of, which) {
            (Some(of), Some(which)) => Some((of, which)),
            (None, _) | (Some(_), None) => return Err(callee_refusal(program, name(), instance.args, instance, crate::callee_shown::CalleeGap::NotOwnInstance, work.ground.view())),
        }
    };
    let owner_args = if let Some(plan) = vtable_shim {
        plan.owner_args
    } else if let Some(target) = reify {
        target.args
    } else if test_report.is_some() || mono_outline.is_some() {
        List::EMPTY
    } else if let Some(target) = witness_body {
        target.erased_args
    } else {
        match shim {
            Some(s) => s.item.map_or(List::EMPTY, |(_, fn_args)| fn_args),
            None => match coroutine {
                Some((of, _)) => of.owner_args,
                None => closure.map_or(instance.args, |(of, _)| of.owner_args),
            },
        }
    };
    let args = with alloc = fn_alloc {
        Covariant::new(CapVec::from_slice(work.ground.view().list(owner_args).map_err(malformed)?), fn_alloc)
    };
    let twice = || RunError::Build { function: name(), error: BuildError::Malformed { what: "a coroutine's function its instance's build did not leave (asked for twice)" }, range: None };
    let from_coroutine: Option<(usize, usize)> = match coroutine {
        None => None,
        Some((of, part)) => {
            let find = |stash: &[BuiltParts]| stash.iter().position(|b| b.owner == of.owner && b.ordinal == of.ordinal && b.args.as_slice() == args.as_slice());
            let mut cached = find(&work.stash);
            if cached.and_then(|at| work.stash.get(at)).and_then(|row| row.parts.get(part.index())).and_then(Option::as_ref).is_none() {
                // Forget only our own shape, whether laid without code or already consumed.
                bodies.coroutines.states.forget(of.owner, of.ordinal, &args);
                if let Some(at) = cached {
                    work.stash.swap_remove(at);
                    cached = find(&work.stash);
                }
            }
            let at = if let Some(at) = cached {
                at
            } else {
                let clock = work.clock;
                let lay_from = clock.map(|c| c.now());
                let laid = lay_and_build_one(program, &[], &work.langs, bodies, &work.query_cache, &mut work.ground, &mut work.layouts, &mut work.stash, i, of, true, work.alloc, fn_alloc);
                if let (Some(c), Some(from)) = (clock, lay_from) {
                    work.times.lower_breakdown.coro_lay += c.now().saturating_sub(from);
                }
                match laid? {
                    Lay::Done => {}
                    Lay::Unchecked(owner) => return Ok(Phase1::Check(owner)),
                    Lay::PullConstants(missing) => return Ok(Phase1::PullConstants(missing)),
                }
                find(&work.stash).ok_or_else(|| RunError::Build {
                    function: name(),
                    error: BuildError::Malformed { what: "a coroutine laid out and built whose functions are not in the stash (lay_states.rs)" },
                    range: None,
                })?
            };
            let row = work.stash.get(at).ok_or_else(twice)?;
            row.parts.get(part.index()).and_then(Option::as_ref).ok_or_else(twice)?;
            work.reads.absorb(&row.reads);
            work.reads.ask_laid(of.owner, of.ordinal, &args, row.laid);
            Some((at, part.index()))
        }
    };
    if from_coroutine.is_none() {
        let include_body = shim.is_none() && vtable_shim.is_none() && test_report.is_none() && builtin_clone.is_none() && builtin_from.is_none() && builtin_fn_ptr.is_none();
        let extra_args = (instance.args != owner_args).then_some(instance.args);
        let roots = roots_of_instance(program, bodies, &adts, i, &args, extra_args, include_body, &mut work.ground, fn_alloc)?;
        if !roots.is_empty() {
            // Non-coroutine callers (e.g. `Pin::as_mut`, `DerefMut::deref_mut`, `Box::into_pin`,
            // `drop_glue`, async callers) only need each referenced coroutine's `StateShape`
            // (types only), never its LIR — each coroutine builds its own LIR lazily when its
            // `poll`/`resume`/`drop` entry is actually demanded.
            let clock = work.clock;
            let lay_from = clock.map(|c| c.now());
            let laid = lay_only(program, &[], &work.langs, bodies, &work.query_cache, &mut work.ground, &mut work.layouts, i, &roots, fn_alloc);
            if let (Some(c), Some(from)) = (clock, lay_from) {
                work.times.lower_breakdown.coro_lay += c.now().saturating_sub(from);
            }
            match laid? {
                LaidOnly::Done(_) => {}
                LaidOnly::Unchecked(owner) => return Ok(Phase1::Check(owner)),
            }
        }
    }
    let exec = checked.map(|(_, done)| published_exec(program, i, done)).transpose()?;
    let built_from = work.clock.map(|c| c.now());
    let built = if let Some((at, part)) = from_coroutine {
        BuiltPhase::Coroutine { at, part }
    } else {
        let mut subst = Subst { args: &args, ground: &mut work.ground, scratch: fn_alloc };
        let g = fn_alloc;
        let made = if let Some(s) = shim {
            match s.item {
                Some(_) => blaze_build::build_fn_shim(s.callee, s.tuple, s.which, Some(&signature()?), &mut subst, &adts, g),
                None => blaze_build::build_fn_shim(s.callee, s.tuple, s.which, None, &mut subst, &adts, g),
            }
        } else if vtable_shim.is_some() || reify.is_some() || test_report.is_some() || builtin_clone.is_some() || builtin_from.is_some() || builtin_fn_ptr.is_some() {
            if let Some(plan) = vtable_shim {
                let sig = if plan.needs_sig { Some(signature()?) } else { None };
                blaze_build::build_vtable_shim(plan.target, sig.as_ref(), &mut subst, &adts, g)
            } else if let Some(target) = reify {
                blaze_build::build_reify_shim(target.item, &signature()?, &mut subst, &adts, g)
            } else if let Some(test_item) = test_report {
                let report_fn = program.termination_report().ok_or(BuildError::NoLangFn { expr: None, name: "termination::report" });
                report_fn.and_then(|report_fn| {
                    let report_row = program.fn_index(report_fn).ok_or(BuildError::NoAbi { item: report_fn })?;
                    let test_sig = program.sig(i).ok_or(BuildError::NoAbi { item: function.key })?;
                    let report_sig = program.sig(report_row).ok_or(BuildError::NoAbi { item: report_fn })?;
                    blaze_build::build_test_report_shim(test_item, &test_sig, report_fn, &report_sig, &mut subst, &adts, g)
                })
            } else if let Some(made) = builtin_clone {
                // The lazy front gives the bodiless method its trait's world (ctor_world).
                // The name keys the owner, but a capture's Copy impl may live elsewhere.
                let query = CloneQuery::new(program, made.clone)?;
                let plan = query.select(program, i, made, &adts, subst.ground, fn_alloc)
                    .map_err(|error| note_refusal(program, subst.ground, name(), instance, error))?;
                let goal = Instance { item: query.trait_, args: instance.args };
                work.reads.ask_resolve(goal, Ok((made.clone, plan.key_args)), subst.ground.view(), fn_alloc);
                blaze_build::build_builtin_clone(made.clone, plan.bytes, &mut subst, &adts, g)
            } else if let Some(made) = builtin_from {
                blaze_build::build_builtin_from(made.from, &mut subst, &adts, g)
            } else if let Some(made) = builtin_fn_ptr {
                blaze_build::build_builtin_fn_ptr(made.item, &signature()?, &mut subst, &adts, g)
            } else {
                Err(BuildError::Malformed { what: "unreachable builtin row" })
            }
        } else if let Some(variant) = ctor_row {
            blaze_build::build_ctor_fn(function.key, variant, &signature()?, &mut subst, &adts, g)
        } else if let Some(exec) = exec.as_ref() {
            let view = &exec.body();
            let done = exec.checked();
            if let Some(target) = mono_outline {
                blaze_build::build_mono_outline(view, done, &signature()?, target, &mut subst, &adts, g)
            } else if let Some(target) = witness_body {
                blaze_build::build_witness_body(view, done, &signature()?, target.bounds(), &mut subst, &adts, g)
            } else if let Some((of, which)) = closure {
                blaze_build::build_closure(view, done, of.ordinal, which, &signature()?, &mut subst, &adts, g)
            } else if Some(function.key) == program.fn_lang(FnLang::DropInPlace) {
                blaze_build::build_drop_glue(view, done, &signature()?, &mut subst, &adts, g)
            } else if blaze_build::has_do_exprs(view) {
                build_do_machine_instance(view, done, &signature()?, function.text, &mut subst, &adts, g)
            } else {
                let lowered = build_regular_air(
                    exec, &signature()?, &mut subst, &adts, stream_cold_air.then_some(work.isa), g,
                    work.clock.map(|clock| (clock, &mut work.times.lower_breakdown.regular)),
                )
                .map_err(|error| build_refusal(program, name(), checked.map(|(body, _)| body), error))?;
                if let (Some(c), Some(from)) = (work.clock, built_from) {
                    work.times.build += c.now().saturating_sub(from);
                }
                return Ok(Phase1::Built(lowered));
            }
        } else {
            Err(BuildError::Malformed { what: "a row with no body built as other than a ctor or its shim" })
        };
        BuiltPhase::Generated(made.map_err(|error| build_refusal(program, name(), checked.map(|(body, _)| body), error))?)
    };
    if let (Some(c), Some(from)) = (work.clock, built_from) {
        work.times.build += c.now().saturating_sub(from);
    }
    Ok(Phase1::Built(built))
}

fn build_regular_air<'a>(
    exec: &CheckedExecBody<'_>,
    sig: &blaze_typeck::FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    cold_isa: Option<Isa>,
    alloc: Alloc<'a>,
    timing: Option<(blaze_core::wait::Monotonic, &mut RegularBuild)>,
) -> Result<BuiltPhase<'a>, BuildError> {
    use blaze_own::{DropWith, LinearGuard};

    let start = timing.as_ref().map(|(clock, _)| clock.now());
    let air = blaze_build::lower_checked_to_air(&exec.body(), exec.checked(), sig, subst, adts, alloc)?;
    let lowered = timing.as_ref().map(|(clock, _)| clock.now());
    // Direct selection discards operand uses. Materialize bodies that can
    // generate FuncAddr or assembly symbols so name_ref can see those uses.
    // prepare_air_stage_b_cold already materializes constant data relocations.
    let needs_addresses = if cold_isa.is_some() {
        use blaze_typeck::typed_body::{CastKind, StmtKind, Value};
        match air.body.verify() {
            Ok(proof) => proof.view().statements.iter().any(|stmt| matches!(stmt.kind,
                StmtKind::Assign { value: Value::Cast {
                    kind: CastKind::ReifyFnPointer | CastKind::ClosureFnPointer, ..
                }, .. } | StmtKind::MakeClosure { .. } | StmtKind::InlineAsm { .. }
            )),
            Err(error) => {
                air.drop_with(alloc);
                return Err(BuildError::AirBody(error));
            }
        }
    } else {
        false
    };
    let scanned = if cold_isa.is_some() { timing.as_ref().map(|(clock, _)| clock.now()) } else { lowered };
    let built = if let Some(isa) = cold_isa.filter(|_| !needs_addresses) {
        let selection = crate::code_records::portable_selection(isa);
        match blaze_build::prepare_air_stage_b_cold(air, selection, subst, adts, alloc)? {
            blaze_build::ColdAirStageB::Direct(prepared) => BuiltPhase::PreparedAir(prepared),
            blaze_build::ColdAirStageB::Materialized(lir) => BuiltPhase::Air(lir),
        }
    } else {
        let air = LinearGuard::new(air, |air| air.drop_with(alloc));
        BuiltPhase::Air(blaze_build::build_air_stage_b(&air, subst, adts, None, alloc, alloc)?.into_plain()?)
    };
    if let (Some((clock, stats)), Some(from), Some(mid), Some(to)) = (timing, start, lowered, scanned) {
        stats.count += 1;
        stats.checked_to_air += mid.saturating_sub(from);
        stats.address_scan += to.saturating_sub(mid);
        stats.stage_b += clock.now().saturating_sub(to);
    }
    Ok(built)
}

/// Parses a decimal `u32` literal (allowing `_` separators) with zero allocation.
fn parse_u32_lit(s: &str) -> Option<u32> {
    let mut val: u32 = 0;
    let mut any = false;
    for b in s.trim().bytes() {
        match b {
            b'0'..=b'9' => {
                any = true;
                val = val.checked_mul(10)?.checked_add(u32::from(b - b'0'))?;
            }
            b'_' => {}
            _ => return None,
        }
    }
    any.then_some(val)
}

/// Extracts an optional `#[blaze::max_state_bytes(N)]` ceiling from a function item's leading
/// outer attributes (before its body `{`). Defaults to [`blaze_lir::coroutine_machine::MachineBudget::UNBOUNDED`].
fn parse_max_state_bytes_budget(text: &str) -> blaze_lir::coroutine_machine::MachineBudget {
    let header = text.split('{').next().unwrap_or(text);
    let needle = "max_state_bytes";
    let mut rest = header;
    while let Some((before, after)) = rest.split_once(needle) {
        if before.trim_end().strip_suffix("::").is_some_and(|prefix| prefix.trim_end().ends_with("blaze")) {
            let limit = after.trim_start().strip_prefix('(')
                .and_then(|inside| inside.split_once(')'))
                .and_then(|(number, _)| parse_u32_lit(number));
            if let Some(n) = limit {
                return blaze_lir::coroutine_machine::MachineBudget::max_bytes(n);
            }
        }
        rest = after;
    }
    blaze_lir::coroutine_machine::MachineBudget::UNBOUNDED
}

/// Lowers a `.do` workflow function (`blaze_build::has_do_exprs(view)`) through
/// [`blaze_build::split_do_machine_body_bounded`] into a verified zero-`Pin` machine `step`
/// entry (`(state: ptr, answer: ptr, out: ptr) -> (DO_STATUS_ASK | DO_STATUS_DONE, point)`),
/// verifying both `step` and `on_cancel` plus `zero_pin_proven` before handing the built LIR to
/// Phase 2 emission.
fn build_do_machine_instance<'a>(
    view: &blaze_typeck::BodyView<'_>,
    checked: &Checked<'_>,
    sig: &blaze_typeck::FnSig<'_>,
    text: &str,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: Alloc<'a>,
) -> Result<blaze_build::Built<Alloc<'a>>, BuildError> {
    let budget = parse_max_state_bytes_budget(text);
    let split = blaze_build::split_do_machine_body_bounded(
        view,
        checked,
        sig,
        subst,
        adts,
        0,
        budget,
        alloc,
    )
    .map_err(|err| match err {
        blaze_build::DoMachineError::Build(e) => e,
        blaze_build::DoMachineError::Machine(blaze_lir::coroutine_machine::MachineError::Inner(ce)) => {
            BuildError::Coroutine(ce)
        }
        blaze_build::DoMachineError::Machine(
            blaze_lir::coroutine_machine::MachineError::LocalSlotAddrAcrossSuspend { .. },
        ) => BuildError::Malformed {
            what: "a `.do` machine body keeps a local slot address live across a suspension point (violates zero-Pin Machine ABI)",
        },
        blaze_build::DoMachineError::Machine(
            blaze_lir::coroutine_machine::MachineError::StateSizeExceeded { .. },
        ) => BuildError::Malformed {
            what: "a `.do` machine's suspended state exceeds its `#[blaze::max_state_bytes]` budget",
        },
        blaze_build::DoMachineError::Machine(
            blaze_lir::coroutine_machine::MachineError::UnreachableResume { .. },
        ) => BuildError::Malformed {
            what: "a `.do` machine suspend point has an unreachable resume block",
        },
    })?;
    if !split.graph().zero_pin_proven {
        return Err(BuildError::Malformed {
            what: "a `.do` machine split did not prove the zero-Pin relocation invariant",
        });
    }
    let (step, on_cancel, _) = split.into_parts();
    let _on_cancel = blaze_lir::VerifiedFunc::new(on_cancel).map_err(BuildError::Verify)?;
    let func = blaze_lir::VerifiedFunc::new(step).map_err(BuildError::Verify)?;
    if !func.view().refs.is_empty() {
        return Err(BuildError::Unsupported {
            expr: view.root,
            what: "a `.do` machine body with external function/static references in `make_one`",
        });
    }
    Ok(blaze_build::Built {
        func,
        refs: std::vec::Vec::new_in(alloc),
        statics: std::vec::Vec::new_in(alloc),
        thread_locals: std::vec::Vec::new_in(alloc),
        vtables: std::vec::Vec::new_in(alloc),
        traps: std::vec::Vec::new_in(alloc),
        copy_insts: 0,
    })
}

/// Retain distinctions (notably the signedness of an integer) that LIR alone
/// can erase. For a generic, use the *requested* name before substitution.
fn post_lir_abi<P: FrontEnd>(
    program: &P, i: usize, name: &[u8], generic: bool, work: &Work, scratch: Alloc<'_>,
) -> Result<Option<ContentId>, RunError> {
    let f = program.function(i).ok_or_else(|| missing_row(i))?;
    let sig = program.sig(i).ok_or_else(|| missing_row(i))?;
    if f.export.is_some() || f.body.is_none() || sig.tracks_caller() || program.track_caller(f.key) == Some(true)
        || !sig.using_params.is_empty() || sig.c_variadic
        || !matches!(f.kind, FnKind::Free | FnKind::Impl(_))
    {
        return Ok(None);
    }
    if generic {
        let Some(summary) = work.poly_cache.get().0.get(&f.key) else { return Ok(None) };
        if !summary.analyzed || summary.usage.is_empty()
            || summary.usage.iter().any(|u| u.intersects(ParamUse::CONCRETE_MASK.union(ParamUse::WITNESS_REF)))
        {
            return Ok(None);
        }
        return Ok(quotient_arguments(name, f.key, scratch));
    }
    if sig.parent_count != 0 || sig.own_count != 0 {
        return Ok(None);
    }
    // Empty text leaves only the ABI and structural signature in the digest.
    match crate::front2::poly_canon::poly_body_text_digest("", None, &sig, f.abi, program.verification_enabled(f.key), scratch) {
        Ok(signature) => Ok(Some(signature)),
        // Exceeding the optional sharing walk's budget leaves the body unique.
        Err(crate::front2::poly_canon::PolyError::TypeWalkCap { .. }) => Ok(None),
        Err(error) => Err(RunError::Poly { function: f.named(), error }),
    }
}

/// Hash the unoptimized emission input, before LTO preparation can change it.
/// BLZLIR03 includes every LIR column, resolved directory, vtable payload, trap
/// and declaration. Never normalize self references or address-taken symbols.
fn post_lir_key(
    abi: ContentId, func: blaze_lir::Verified<'_>, names: &InstanceNames<'_>,
    data: &[(blaze_code::record::Symbol, OwnedVec<'_, u8>)], traps: &[blaze_code::record::TrapSource],
    declared: &[Declared<'_>], name: impl Fn() -> Named, scratch: Alloc<'_>,
) -> Result<ContentId, RunError> {
    let mut key = blaze_ids::Hasher::new("blaze-ladder JIT resolved LIR 1");
    key.id(&abi);
    if names.funcs.is_empty() && names.statics.is_empty() && names.c_statics.is_empty()
        && names.vtables.is_empty() && names.tls.is_empty() && data.is_empty()
        && traps.is_empty() && declared.is_empty()
    {
        // Leaves need no owned function copy or section table.
        let bytes = blaze_lir::persist::to_bytes_in(&func.view(), scratch);
        key.update(&[0]).update(bytes.as_slice());
    } else {
        let owned = session::build_owned_lir_in(func, names, data, traps, &name, scratch)?;
        let mut bytes = blaze_own::Vec::new_in(scratch);
        export_lto::encode_built_lir_checked_into(
            &owned, declared.len(), |i| declared.get(i).map(|row| (row.tabled, row.name)), scratch, &mut bytes,
        ).map_err(|error| RunError::CodeRecord {
            function: name(),
            error: CodeRecordError::LirWrite(error),
        })?;
        key.update(&[1]).update(bytes.as_slice());
    }
    Ok(key.finish())
}

/// Phase 2 of making one instance: resolves all call references and vtable datums over the
/// already-built LIR, batch-collecting all missing facts in one sweep, then seals the read log
/// and emits the entry (or hands back `BuiltLir`) using the per-function bump frame `fn_alloc`.
/// Never re-runs `blaze_build::build`.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "Reference resolution takes the explicit build state, allocator, and sink")]
fn resolve_and_emit_phase<'a, 'f, P: FrontEnd, A: core::alloc::Allocator + Copy>(
    program: &P,
    bodies: &Bodies<'_>,
    work: &mut Work,
    i: usize,
    instance: Instance,
    built_slot: &mut Option<BuiltPhase<'f>>,
    taken: &mut Option<Covariant<'f, CapVec<bool>>>,
    skip_lir_capture: bool,
    post_abi: Option<ContentId>,
    fn_alloc: Alloc<'f>,
    sink: &mut BuildSink<'_, 'a, A>,
) -> Result<Phase2<'f>, RunError> {
    let function = program.function(i).ok_or_else(|| missing_row(i))?;
    let name = || function.named();
    let twice = || RunError::Build { function: name(), error: BuildError::Malformed { what: "a coroutine's function its instance's build did not leave (asked for twice)" }, range: None };
    let built_phase = built_slot.as_ref().ok_or_else(twice)?;
    let built = match built_phase {
        BuiltPhase::PreparedAir(b) => {
            BuiltRef::of_air(CodeBody::PreparedAir(b), b.refs(), &[], &[], b.vtables())
        }
        BuiltPhase::Air(b) => BuiltRef::of_air(
            CodeBody::Lir(b.lir.verified()), &b.refs, &b.statics, b.statics.thread_locals(), &b.vtables,
        ),
        BuiltPhase::Generated(b) => BuiltRef::of(b),
        BuiltPhase::Coroutine { at, part } => BuiltRef::of(
            work.stash.get(*at).and_then(|row| row.parts.get(*part)).and_then(Option::as_ref).ok_or_else(twice)?,
        ),
    };
    let asking = Asking::new(program, i, &work.langs, bodies, &work.query_cache, &work.ref_reads);
    work.thread_locals |= !built.thread_locals.is_empty();
    let mut reach = Reach::new_in(fn_alloc);
    let mut funcs = with alloc = fn_alloc { Covariant::new(CapVec::with_capacity(built.refs.len()), fn_alloc) };
    let mut gaps = RefGaps::new_in(fn_alloc);
    let mut layouts: Layouts<Alloc<'f>> = super::native_layouts(work.isa, fn_alloc);
    let mut round_poly_stats = PolyCanonStats::default();
    // Deterministic mode for callee-side interprocedural polymorphization (Rules 16, 25, 73):
    // - Single-worker non-LIR-capture entry builds (`BuildSink::Entry { lir_capture: None }` with
    //   no `SharedLazyFront`): `Full` depth-4 BFS over checked bodies (`Unused`, `OpaquePtr`,
    //   `LayoutOnly`).
    // - Parallel `SharedLazyFront` builds, LIR-capturing / AOT entry builds (`--standalone` /
    //   `--release` / `--aot-experimental`), and `BuildSink::Lir`: `WitnessFree` (`Unused` / `OpaquePtr` only),
    //   derived purely from immutable head/sig/item-text and memoized in
    //   `SharedLazyFront::poly_witness_free` (zero `NeedPoly` retries, zero speculative
    //   `core.try_ensure`, 100% worker-order independent, 100% LIR-signature-invariant).
    // Note: O(1) `drop_in_place::<T>` -> `drop_in_place::<()>` canonicalization still runs in all
    // modes without `NeedPoly` or `poly_cache`.
    let resolve_from = work.clock.map(|c| c.now());
    let interproc_poly = interproc_poly_mode_for(sink, program.shared_front().is_some(), work.interproc_poly);
    if taken.is_none() {
        *taken = built.body.lir()
            .map(|func| address_uses(func.view(), built.refs.len(), fn_alloc))
            .transpose()
            .map_err(|error| RunError::Build { function: name(), error, range: None })?;
    }
    for (place, &called) in built.refs.iter().enumerate() {
        match name_ref(
            program,
            &asking,
            &mut work.ground,
            &mut layouts,
            &work.poly_cache,
            &mut round_poly_stats,
            interproc_poly,
            fn_alloc,
            &mut reach,
            i,
            instance.args,
            called,
            match taken.as_ref() {
                Some(uses) => *uses.as_slice().get(place).ok_or_else(|| RunError::OneBody {
                    key: instance.item, why: "missing address-use flag for a built reference",
                })?,
                None => false,
            },
        ) {
            Ok(Named1::Instance(symbol)) => with alloc = fn_alloc { funcs.push(Callee::Symbol(symbol)) },
            Ok(Named1::C(c_name)) => with alloc = fn_alloc { funcs.push(Callee::C(c_name)) },
            Ok(Named1::Untabled(key, callee)) => gaps.record_untabled(key, callee, crate::callee_shown::CalleeGap::NotTabled),
            Ok(Named1::NeedPoly(key)) => {
                with alloc = fn_alloc {
                    if gaps.seen.insert(RefGapKey::Poly(key)) {
                        gaps.need_poly.push(key);
                    }
                }
            }
            Err(e) => gaps.record(e, fn_alloc)?,
        }
    }
    let mut vtable_data = Covariant::new(CapVec::new(), fn_alloc);
    let vtable_from = work.clock.filter(|_| !built.vtables.is_empty()).map(|c| c.now());
    for &want in built.vtables.iter() {
        let before = reach.tables.len();
        match vtable_rows(
            program,
            &asking,
            &mut work.ground,
            &mut layouts,
            fn_alloc,
            &mut reach,
            i,
            instance.args,
            want,
            &mut gaps,
            &mut vtable_data,
        ) {
            Ok(()) => {}
            Err(e) => {
                gaps.record(e, fn_alloc)?;
                // Another root may reach this failed supertable before a
                // different failing sibling. Preserve the traversal's first error.
                reach.rewind_tables(before);
            }
        }
    }
    if let (Some(c), Some(from)) = (work.clock, resolve_from) {
        let end = c.now();
        work.times.lower_breakdown.resolve_refs += end.saturating_sub(from);
        if let Some(start) = vtable_from {
            work.times.lower_breakdown.vtables += end.saturating_sub(start);
        }
    }
    if !gaps.is_empty() {
        return Ok(Phase2::Needs(gaps));
    }
    work.poly_stats.generic_calls += round_poly_stats.generic_calls;
    work.poly_stats.canonicalized_calls += round_poly_stats.canonicalized_calls;
    if let Some(shared) = program.shared_front() {
        for _ in 0..round_poly_stats.canonicalized_calls {
            shared.record_poly_call(true);
        }
        for _ in 0..round_poly_stats.generic_calls.saturating_sub(round_poly_stats.canonicalized_calls) {
            shared.record_poly_call(false);
        }
    }
    let sym = |e| RunError::CodeRecord { function: name(), error: CodeRecordError::Symbol(e) };
    let mut vtables = with alloc = fn_alloc { Covariant::new(CapVec::with_capacity(built.vtables.len()), fn_alloc) };
    for &table in built.vtables.iter() {
        let symbol = work.query_cache.borrow_mut().table_symbol(table, work.ground.view(), fn_alloc).map_err(sym)?;
        with alloc = fn_alloc { vtables.push(symbol) };
    }
    let mut c_statics = Covariant::new(CapVec::new(), fn_alloc);
    for &s in built.statics.iter() {
        if let Some(c) = asking.foreign_static(s) {
            let weak = asking.world().static_item(s).is_some_and(|st| st.extern_weak);
            with alloc = fn_alloc { c_statics.push(crate::code_records::ForeignStatic { item: s, name: c, weak }) };
        }
    }
    // Absorb Phase 2's clean read log into `work.reads` (which applies `work.reads.plant`).
    work.reads.absorb(&work.ref_reads);
    let lir = || built.body.lir().ok_or_else(|| RunError::Build {
        function: name(),
        error: BuildError::Malformed { what: "a cold streaming AIR body selected for LIR capture" },
        range: None,
    });
    let resolved = InstanceNames {
        funcs: &funcs,
        statics: built.statics,
        c_statics: &c_statics,
        vtables: &vtables,
        tls: built.thread_locals,
    };
    match sink {
        BuildSink::Lir { alloc, out, declared } => {
            let func = lir()?;
            let out_alloc = *alloc;
            if let Some(dst) = declared.as_deref_mut() {
                for row in reach.declarations(instance.item) {
                    let row = row?;
                    dst.push(row.tabled, row.name);
                }
            }
            let owned = session::build_owned_lir_in(func, &resolved, &vtable_data, built.traps, &name, out_alloc)?;
            if work.clock.is_some() {
                work.times.last = Some(MadeSizes::of(name(), built, &[]));
            }
            **out = Some(owned);
            let _ = built_slot.take();
            return Ok(Phase2::Done);
        }
        BuildSink::Entry { entry, lir_capture, wave } => {
            if let Some(capture) = wave.as_deref_mut() {
                let calls = match built.body {
                    CodeBody::Lir(func) => extract_lir_direct_calls(func.view(), &funcs, DirectCalls::Normal, fn_alloc),
                    CodeBody::PreparedAir(air) => resolve_direct_calls(
                        air.plan().normal_calls().iter().filter_map(|&place| usize::try_from(place).ok()), &funcs, fn_alloc,
                    ),
                };
                capture.calls = Some(blaze_own::Vec::from_slice_in(calls.as_slice(), capture.shared));
            }
            let mut declared = with alloc = fn_alloc { Covariant::new(CapVec::with_capacity(reach.rows.len()), fn_alloc) };
            with alloc = fn_alloc {
                for row in reach.declarations(instance.item) {
                    declared.push(row?);
                }
            };
            // The soft-float binding is fixed for the lifetime of this maker.
            // Hash its unbound inputs, just as the side-car capture does.
            let post_key = match post_abi {
                Some(abi) => Some(post_lir_key(
                    abi, lir()?, &resolved, &vtable_data, built.traps, &declared, &name, fn_alloc,
                )?),
                None => None,
            };
            // Capture before binding appends soft-float callees. Cold witness
            // trampolines must promote from the monomorphic body instead.
            let stub_calls = if let Some(cap) = lir_capture.as_mut().filter(|_| !skip_lir_capture) {
                let func = lir()?;
                let owned = session::build_owned_lir_in(func, &resolved, &vtable_data, built.traps, &name, cap.shared)?;
                let emitted_from = work.clock.map(|c| c.now());
                cap.encode(owned, &declared, fn_alloc, &name)?;
                if let (Some(c), Some(from)) = (work.clock, emitted_from) {
                    work.times.emit += c.now().saturating_sub(from);
                }
                (cap.mode == EmitMode::LirOnly).then(|| extract_lir_direct_calls(func.view(), &funcs, DirectCalls::All, fn_alloc))
            } else {
                None
            };
            let routines = if stub_calls.is_none() && built.body.lir().is_some_and(|func| func_needs_soft_float(&func.view())) {
                let bound = session::CompileSession::routines(&work.routines, || {
                    crate::front2::builtins_shim::Bound::new(program.soft_float_routines(work.alloc), &work.ground, work.alloc)
                }).map_err(|_| RunError::OneBody {
                    key: instance.item,
                    why: "a compiler_builtins soft-float routine's instance name did not encode (front2/builtins_shim.rs `Bound::new`)",
                })?;
                with alloc = fn_alloc { bound.bind(&mut funcs) }.map_err(|error| RunError::CodeRecord { function: name(), error })?
            } else {
                crate::front2::builtins_shim::Routines::NONE
            };
            let mut carried = with alloc = fn_alloc { Covariant::new(CapVec::with_capacity(vtable_data.len()), fn_alloc) };
            for (symbol, datum) in vtable_data.iter() {
                with alloc = fn_alloc { carried.push(VtableDatum { symbol: *symbol, datum: datum.as_slice() }) };
            }
            let seal_from = work.clock.map(|c| c.now());
            let read_list = work.reads.seal(&mut work.ground, fn_alloc)
                .map_err(|error| RunError::CodeRecord { function: name(), error: CodeRecordError::Reads(error) })?;
            if let (Some(c), Some(from)) = (work.clock, seal_from) {
                let elapsed = c.now().saturating_sub(from);
                work.times.lower_breakdown.resolve_refs += elapsed;
                work.times.lower_breakdown.seal_reads += elapsed;
            }
            let emitted_from = work.clock.map(|c| c.now());
            // A matching record can have different incremental dependencies.
            // Rebuild the trailer from this instance's sealed reads alone.
            // Direct mapping keeps admission open after MAX_POLY_ENTRIES
            // misses. A slot collision can evict, but never authorize reuse.
            let post_slot = post_key.map(|key| {
                let [lo, hi, ..] = key.0;
                let index = usize::from(u16::from_le_bytes([lo, hi])) % MAX_POLY_ENTRIES;
                (index, key)
            });
            if let Some(prefix) = post_slot.and_then(|(index, key)| {
                let (stored, prefix) = work.post_lir.get().0.get(&index)?;
                (*stored == key).then_some(prefix)
            }) {
                let start = entry.len();
                with alloc = entry.get().1 { entry.extend_from_slice(prefix.as_slice()) };
                with alloc = fn_alloc {
                    write_merged_read_trailer(core::iter::empty(), &read_list, entry)
                }.map_err(|error| RunError::CodeRecord { function: name(), error })?;
                work.last_entry_prefix_len = Some(prefix.len());
                work.poly_stats.post_lir_hits += 1;
                if let (Some(c), Some(from)) = (work.clock, emitted_from) {
                    work.times.emit += c.now().saturating_sub(from);
                    let appended = entry.as_slice().get(start..).ok_or_else(|| RunError::OneBody {
                        key: instance.item, why: "entry shrank while appending a cached prefix",
                    })?;
                    work.times.last = Some(MadeSizes::of(name(), built, appended));
                }
                let _ = built_slot.take();
                return Ok(Phase2::Done);
            }
            let stub;
            let machine;
            let made = if let Some(mut direct_calls) = stub_calls {
                let own_statics = crate::code_records::local_statics(built.statics, &c_statics, fn_alloc);
                stub = crate::body_ids::make_lir_stub_entry(
                    &mut declared, &own_statics.0, built.thread_locals, &mut direct_calls,
                    &mut carried, &read_list, fn_alloc,
                ).map_err(|error| RunError::CodeRecord { function: name(), error })?;
                stub.as_slice()
            } else {
                let names = InstanceNames {
                    funcs: &funcs, statics: built.statics, c_statics: &c_statics, vtables: &vtables, tls: built.thread_locals,
                };
                let (made, direct_attempt) = make_body_entry_with_vtables(
                    built.body, &names, &mut carried, routines, &mut declared, &read_list, built.traps,
                    work.isa, work.builder_meta.as_ref().is_some_and(Builder::windows_hosted_tls), fn_alloc,
                ).map_err(|error| RunError::CodeRecord { function: name(), error })?;
                if work.isa.arch == blaze_emit::Arch::Arm64 {
                    work.direct_isel_stats.record(direct_attempt);
                }
                machine = made;
                machine.as_slice()
            };
            if let (Some(c), Some(from)) = (work.clock, emitted_from) {
                work.times.emit += c.now().saturating_sub(from);
                work.times.last = Some(MadeSizes::of(name(), built, made));
            }
            work.last_entry_prefix_len =
                read_list_tail_bytes(&read_list).and_then(|tail| made.len().checked_sub(tail));
            if let (Some((index, key)), Some(len)) = (post_slot, work.last_entry_prefix_len) {
                with alloc = work.alloc {
                    let bytes = made.get(..len).ok_or_else(|| RunError::OneBody {
                        key: instance.item, why: "entry prefix exceeds the emitted record",
                    })?;
                    let prefix = EntryBuffer::new(CapVec::from_slice(bytes), alloc);
                    work.post_lir.insert(index, (key, prefix));
                }
            }
            with alloc = entry.get().1 { entry.extend_from_slice(made) };
            // Only a committed entry consumes the part. A direct LIR request leaves it reusable.
            if let Some(BuiltPhase::Coroutine { at, part }) = built_slot.take() {
                *work.stash.get_mut(at).and_then(|row| row.parts.get_mut(part)).ok_or_else(twice)? = None;
            }
        }
    }
    Ok(Phase2::Done)
}

/// build_from's mapping of a build error to the run's refusal, by the body's ranges (a ctor's
/// fn has no body, so no range).
pub(super) fn build_refusal<P: FrontEnd>(program: &P, function: Named, body: Option<&blaze_typeck::zir::TypeckBody>, error: BuildError) -> RunError {
    let ranges = |all: &[blaze_typeck::Range], i: u32| usize::try_from(i).ok().and_then(|at| all.get(at)).copied();
    let range = match error {
        BuildError::Unsupported { expr, .. }
        | BuildError::UnsupportedType { expr, .. }
        | BuildError::NoConstBlockValue { expr, .. }
        | BuildError::NoConstFnInstance { expr: Some(expr), .. }
        | BuildError::NoConstVtable { expr: Some(expr), .. }
        | BuildError::Become { expr, .. } => {
            body.and_then(|body| ranges(&body.expr_ranges, expr.0))
        }
        BuildError::UnsupportedPat { pat, .. } => body.and_then(|body| ranges(&body.pat_ranges, pat.0)),
        BuildError::NoAdt { adt }
        | BuildError::NoAbi { item: adt }
        | BuildError::NoStatic { item: adt, .. }
        | BuildError::NoConstValue { item: adt, .. }
        | BuildError::NoPatConstValue { item: adt, .. }
        | BuildError::MissingRecord { item: adt } => {
            // A refused static carries the evaluator's explanation in left_out.
            if let Some(why) = program.left_out(adt) {
                return RunError::LeftOut { function, item: adt, path: program.item_named(adt), why: Box::from(why) };
            }
            if matches!(error, BuildError::NoAdt { .. }) {
                return RunError::NoAdt { function, adt, path: program.item_named(adt) };
            }
            if !matches!(error, BuildError::NoAbi { .. }) {
                return RunError::ItemRefused { function, error, item: adt, path: program.item_named(adt) };
            }
            None
        }
        BuildError::Projection { .. } => {
            if let Some(why) = program.last_projection() {
                return RunError::Projection { function, why };
            }
            None
        }
        BuildError::Erasure(_)
        | BuildError::AirBody(_)
        | BuildError::AirDrop { .. }
        | BuildError::AirStageB(_)
        | BuildError::AirSink(_)
        | BuildError::NoCleanup { .. }
        | BuildError::Operator { .. }
        | BuildError::UnsupportedSig { .. }
        | BuildError::Malformed { .. }
        | BuildError::MalformedField { .. }
        | BuildError::Diagnostics { .. }
        | BuildError::NoLiteralValue { .. }
        | BuildError::NoPatValue { .. }
        | BuildError::NoLangFn { .. }
        | BuildError::Select(_)
        | BuildError::NoPromotedValue { .. }
        | BuildError::NoConstFnInstance { expr: None, .. }
        | BuildError::NoConstVtable { expr: None, .. }
        | BuildError::OpaqueOwnerUnchecked { .. }
        | BuildError::ClosureOwnerUnchecked { .. }
        | BuildError::CoroutineOwnerUnchecked { .. }
        | BuildError::Intrinsic { .. }
        | BuildError::Target { .. }
        | BuildError::CAbi { .. }
        | BuildError::Vtable { .. }
        | BuildError::Lir(_)
        | BuildError::Verify(_)
        | BuildError::Coroutine(_)
        | BuildError::CoroutineRecipe { .. }
        | BuildError::Unsize { .. }
        | BuildError::TrackCaller { .. }
        | BuildError::FieldOrder { .. }
        | BuildError::UnsizeTailsPast { .. } => None,
    };
    RunError::Build { function, error, range }
}

/// The instances one made entry declares: (tabled fn, name) rows over one arena, each once.
struct Reach<'a> {
    rows: Covariant<'a, CapVec<(ItemKey, usize, usize)>>,
    seen: Covariant<'a, CapSet<(ItemKey, [u8; 32])>>,
    text: Covariant<'a, CapVec<u8>>,
    tables: Covariant<'a, blaze_hash::cap::OrderMap<VtableRef, ()>>,
    shapes: Covariant<'a, CapMap<ItemKey, Shape<'a>>>,
    // Supertraits, witness masks and canonical drop glue can repeat a word
    // across distinct tables. Its declaration and reads live in this attempt.
    words: Covariant<'a, CapMap<(Instance, bool), blaze_code::record::Symbol>>,
    carried_symbols: Covariant<'a, CapSet<[u8; 32]>>,
    scratch: EntryBuffer<'a>,
}

impl<'a> Reach<'a> {
    fn new_in(alloc: Alloc<'a>) -> Reach<'a> {
        Reach {
            rows: Covariant::new(CapVec::new(), alloc),
            seen: Covariant::new(CapSet::new(), alloc),
            text: Covariant::new(CapVec::new(), alloc),
            tables: Covariant::new(blaze_hash::cap::OrderMap::new(), alloc),
            shapes: Covariant::new(CapMap::new(), alloc),
            words: Covariant::new(CapMap::new(), alloc),
            carried_symbols: Covariant::new(CapSet::new(), alloc),
            scratch: EntryBuffer::new(CapVec::new(), alloc),
        }
    }

    fn rewind_tables(&mut self, before: usize) {
        while self.tables.len() > before {
            if self.tables.pop().is_none() {
                break;
            }
        }
    }

    /// Roots and their supertables share a traversal only within one attempt.
    /// The shape depends on the principal alone. Concrete arguments and witness
    /// masks still distinguish tables. A retry rebuilds both sets and the read log.
    fn visit_table<'w>(
        &mut self, table: VtableRef, facts: impl Fn(ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'w>>,
    ) -> Result<Option<&Shape<'a>>, blaze_build::vtable::VtableError> {
        use blaze_hash::cap::Entry;
        let alloc = self.shapes.get().1;
        let repeated = with alloc = alloc { self.tables.insert(table, ()).is_some() };
        if repeated {
            return Ok(None);
        }
        let entry = with alloc = alloc { self.shapes.entry(table.principal) };
        let shape = match entry {
            Entry::Occupied(slot) => slot.into_mut(),
            Entry::Vacant(slot) => slot.insert(Shape::of(table.principal, facts, alloc)?),
        };
        Ok(Some(shape))
    }

    fn declarations(&self, key: ItemKey) -> impl Iterator<Item = Result<Declared<'_>, RunError>> {
        self.rows.iter().map(move |&(tabled, start, end)| {
            let name = self.text.as_slice().get(start..end).ok_or(RunError::OneBody {
                key, why: "declaration name extends past the text arena",
            })?;
            Ok(Declared { tabled, name })
        })
    }

    /// Declares `callee` (tabled as `tabled`) and returns its symbol.
    fn declare(
        &mut self, cache: &core::cell::RefCell<QueryCache>, tabled: ItemKey, callee: Instance, ground: &PortableTys<'_>,
    ) -> Result<blaze_code::record::Symbol, crate::symbols::SymbolError> {
        let key = (callee.item, callee.args);
        let mut cache = cache.borrow_mut();
        let refs = &mut cache.refs;
        if let Some(&(symbol, start, end)) = refs.names.get().0.get(&key) {
            let bytes = refs.bytes.as_slice().get(start..end)
                .ok_or(crate::symbols::SymbolError::Truncated { at: start })?;
            return Ok(self.declare_encoded(tabled, symbol, Some(bytes)));
        }
        self.scratch.clear();
        with alloc = self.scratch.get().1 { encode_instance_into(callee.item, callee.args, ground.view(), &mut self.scratch) }?;
        let symbol = fn_symbol_of_name(&self.scratch);
        let start = refs.bytes.len();
        with alloc = refs.bytes.get().1 {
            refs.bytes.extend_from_slice(&self.scratch);
            refs.names.insert(key, (symbol, start, refs.bytes.len()));
        }
        Ok(self.declare_encoded(tabled, symbol, None))
    }

    fn declare_encoded(
        &mut self, tabled: ItemKey, symbol: blaze_code::record::Symbol, cached: Option<&[u8]>,
    ) -> blaze_code::record::Symbol {
        let name = cached.unwrap_or(self.scratch.as_slice());
        with alloc = self.scratch.get().1 {
            if self.seen.insert((tabled, symbol.0)) {
                let at = self.text.len();
                self.text.extend_from_slice(name);
                self.rows.push((tabled, at, self.text.len()));
            }
        }
        symbol
    }
}

/// How one reference of a built body is named.
enum Named1<'p> {
    Instance(blaze_code::record::Symbol),
    C(&'p str),
    /// The fn a trait's fn resolved to (the selected impl's) is tabled by no row yet: a lazy
    /// front end tables a body's callees as the body names them, and an impl's fn a call
    /// reaches only at ground arguments (`Future::poll` of an `.await`ed future) is named by
    /// no body. [`run_resolve_and_emit_phase2`] recovers the row or reports the instance in `.1`.
    Untabled(ItemKey, Instance),
    /// A generic callee needs its polymorphization usage summary computed before deciding whether
    /// to canonicalize this call site.
    NeedPoly(ItemKey),
}

/// build_from's reference loop for one reference, by name: a closure's, a coroutine's or a
/// shim's instance tabled as its owner; a trait's fn as the selected impl's; an outside fn by
/// its C name. A reference with no instance is this instance's refusal (no stub on this path).
fn name_ref<'p, 'f, P: FrontEnd>(
    program: &'p P,
    asking: &Asking<'_, P>,
    ground: &mut PortableTys<'static>,
    layouts: &mut Layouts<Alloc<'f>>,
    poly_cache: &CapMap<ItemKey, PolyCached>,
    poly_stats: &mut PolyCanonStats,
    interproc_poly: InterprocPolyMode,
    alloc: Alloc<'f>,
    reach: &mut Reach<'_>,
    i: usize,
    at: List,
    called: Instance,
    address_taken: bool,
) -> Result<Named1<'p>, RunError> {
    let world = asking.world();
    let adts = &world;
    let function = program.function(i).ok_or_else(|| missing_row(i))?;
    let name = || function.named();
    let sym = |e| RunError::CodeRecord { function: name(), error: CodeRecordError::Symbol(e) };
    // A fn item of a trait's method as an `Fn*` value: resolved first (fn_item_resolve.rs).
    let called = match asking.shim_self(called, ground, alloc) {
        Ok(c) => c,
        Err(error) => return Err(note_refusal(program, ground, name(), called, error)),
    };
    // A shim reader's `Err` (the call's arguments past the ground table) is this instance's
    // refusal, never "not this shim".
    let shim_refused = |error| RunError::Build { function: name(), error, range: None };
    // A callee whose name passes its cap (rustc's type-length limit) is this instance's
    // refusal, the callee shown by its head path and arguments (rule 19); the test's NOT RUN.
    let named = |e: crate::symbols::SymbolError, callee: Instance, ground: &PortableTys<'static>| match e {
        crate::symbols::SymbolError::TooLarge { nodes, bytes } => {
            callee_refusal(program, name(), at, callee, crate::callee_shown::CalleeGap::NameTooLarge { nodes, bytes }, ground.view())
        }
        e => sym(e),
    };
    if let Some(c) = language_owner(program, adts, called, ground).map_err(shim_refused)? {
        return reach.declare(asking.front.cache, program.function(c).ok_or_else(|| missing_row(c))?.key, called, ground).map(Named1::Instance).map_err(|e| named(e, called, &*ground));
    }
    // A fn item's (or a closure's) `Fn*` method whose item no row tables yet: the fn item was
    // passed as a zero-sized value, named by no body's callees (fn_shim.rs `untabled_owner`).
    // Checked, which tables its row, then this instance made again: the shim is declared then.
    if let Some(owner) = crate::fn_shim::untabled_owner(program, adts, called, ground).map_err(shim_refused)? {
        return Ok(Named1::Untabled(owner.item, owner));
    }
    let mut declare_shim = |item: ItemKey, ground: &PortableTys<'static>| -> Result<Named1<'p>, RunError> {
        let Some(c) = program.fn_index(item) else {
            return Ok(Named1::Untabled(item, called));
        };
        reach.declare(asking.front.cache, program.function(c).ok_or_else(|| missing_row(c))?.key, called, ground).map(Named1::Instance).map_err(|e| named(e, called, ground))
    };
    // `Clone::clone` at a fn item, fn pointer, tuple or closure: the language's clone, no impl
    // item to select (clone_shim.rs `language_clone`; t1800: proptest's derived `Clone for
    // Config` cloning its `fn(..)` field, 30 tests NOT RUN; t1855d: the same `Config` cloning a
    // tuple field, 30 NOT RUN). Tabled at the trait's `clone` row; a tuple's field clones are
    // resolved in that row's world (world_items.rs `ctor_world`: its trait's).
    if let Some(crate::clone_shim::CloneShim { clone, .. }) = crate::clone_shim::language_clone_unconditional(program, called, ground).map_err(shim_refused)? {
        return declare_shim(clone, ground);
    }
    if let Some(crate::clone_shim::LanguageFrom { from }) = crate::clone_shim::language_from(program, called, ground).map_err(shim_refused)? {
        return declare_shim(from, ground);
    }
    if let Some(crate::clone_shim::LanguageFnPtr { item }) = crate::clone_shim::language_fn_ptr(program, called, ground).map_err(shim_refused)? {
        return declare_shim(item, ground);
    }
    // A ctor is no trait's fn: it runs as itself, with no world asked (build_from's refs loop).
    // Known by its ADT's head (`ctor_of`), whether or not a row tables it yet: a lazy front end
    // tables a body's CALLEES, and a ctor used as a value (`let p: fn(..) -> S = S`) is none.
    let is_ctor = program.ctor_of(called.item).is_some();
    let is_lang_clone_from = crate::clone_shim::language_clone_from_unconditional(program, called, ground).map_err(shim_refused)?.is_some();
    let selected = match is_ctor || is_lang_clone_from {
        true => Ok((called.item, called.args)),
        false => asking.resolve(called, ground, alloc),
    };
    let (item, resolved) = match selected {
        Ok(r) => r,
        Err(blaze_typeck::ResolveError::NoImpl { trait_, .. }) => {
            if let Some(crate::clone_shim::CloneShim { clone, .. }) = crate::clone_shim::language_clone_adt(program, i, called, trait_, ground)
                .map_err(|error| resolve_refusal(program, adts, ground, name(), called, error))?
            {
                return declare_shim(clone, ground);
            }
            if let Some((hook_item, hook_args)) = crate::clone_shim::language_auto_struct_method_adt(program, i, called, trait_, ground)
                .map_err(|error| resolve_refusal(program, adts, ground, name(), called, error))?
            {
                (hook_item, hook_args)
            } else {
                return Err(resolve_refusal(program, adts, ground, name(), called, blaze_typeck::ResolveError::NoImpl { trait_, item: called.item }));
            }
        }
        Err(error) => return Err(resolve_refusal(program, adts, ground, name(), called, error)),
    };
    let callee = Instance { item, args: resolved };
    // `at`: the arguments of the instance whose body makes this call (its `Self` first).
    let Some(c) = program.fn_index(callee.item) else {
        // Owed a row whatever names it: a ctor's ([`run_resolve_and_emit_phase2`] makes it by the seam's
        // `head_row`), a selected impl's fn, and a fn the body names as a VALUE, which its
        // caller's check does not table as a callee (bstd `main!`'s `guest::start(table,
        // hosted)`: the local `hosted` passed as a fn item, hello world's stop of 2026-11-17
        // g080047). A fn a check of it tables no row for is refused when met again.
        return Ok(Named1::Untabled(callee.item, callee));
    };
    let target = program.function(c).ok_or_else(|| missing_row(c))?;
    if asking.foreign_fn(c).is_some() {
        return Ok(Named1::C(target.symbol));
    }
    if bodied(program, asking.checked(), c) {
        if address_taken {
            return reach.declare(asking.front.cache, target.key, callee, ground)
                .map(Named1::Instance).map_err(|e| named(e, callee, &*ground));
        }
        if callee.args != List::EMPTY && !is_ctor && matches!(target.kind, FnKind::Free | FnKind::Impl(_)) {
            if let Some(shared) = program.shared_front() {
                if shared.profiles_witness_calls() || !shared.witness_specializations().is_empty() {
                    if let (Some(caller), Some(target_text)) = (program.item_text(i), program.item_text(c)) {
                        let caller_body_digest = crate::code_records::body_digest(caller, None);
                        let selected = shared.witness_specializations();
                        let first = selected.partition_point(|context| context.caller_body_digest < caller_body_digest);
                        if shared.profiles_witness_calls()
                            || selected.get(first).is_some_and(|context| context.caller_body_digest == caller_body_digest)
                        {
                            reach.scratch.clear();
                            with alloc = reach.scratch.get().1 { encode_instance_into(callee.item, callee.args, ground.view(), &mut reach.scratch) }
                                .map_err(|e| named(e, callee, &*ground))?;
                            let context = CallContextKey {
                                caller_body_digest,
                                callee_body_digest: crate::code_records::body_digest(target_text, None),
                                type_arg_shape_digest: crate::symbols::witness_type_arg_shape_digest(
                                    reach.scratch.as_slice().get(16..).ok_or_else(|| sym(crate::symbols::SymbolError::Truncated { at: 16 }))?,
                                ),
                            };
                            let specialized = selected.binary_search(&context).is_ok();
                            let plan = cached_witness_free_poly_plan(program, asking.front.cache, callee.item, c, alloc, &name)?;
                            let witness_eligible = matches!(plan, WitnessFreePlan::Usage { shared_witness_eligible: true, .. });
                            let layout_eligible = match plan {
                                WitnessFreePlan::Usage { can_canon, .. } => can_canon
                                    || poly_cache.get(&callee.item).is_some_and(|cached| cached.can_canon),
                                WitnessFreePlan::DropInPlaceWrapper
                                | WitnessFreePlan::PtrMetadata
                                | WitnessFreePlan::PtrFromRawParts { .. }
                                | WitnessFreePlan::PtrSliceFromRawParts
                                | WitnessFreePlan::SliceFromRawParts
                                | WitnessFreePlan::SliceThinElem => true,
                            };
                            if (specialized || shared.profiles_witness_calls()) && (witness_eligible || layout_eligible) {
                                with alloc = reach.scratch.get().1 { append_witness_context(&mut reach.scratch, context, specialized) };
                                let symbol = fn_symbol_of_name(&reach.scratch);
                                return Ok(Named1::Instance(reach.declare_encoded(target.key, symbol, None)));
                            }
                        }
                    }
                }
            }
        }
        let callee = match canonicalize_callee(
            program,
            asking,
            &world,
            ground,
            layouts,
            poly_cache,
            poly_stats,
            interproc_poly,
            alloc,
            &name,
            at,
            callee,
            c,
            target.kind,
            is_ctor,
        )? {
            PolyCalleeStep::Use(inst) => inst,
            PolyCalleeStep::NeedPoly(key) => return Ok(Named1::NeedPoly(key)),
            PolyCalleeStep::Untabled(key) => {
                return Ok(Named1::Untabled(key, Instance { item: key, args: List::EMPTY }));
            }
        };
        return reach.declare(asking.front.cache, target.key, callee, ground).map(Named1::Instance).map_err(|e| named(e, callee, &*ground));
    }
    Err(callee_refusal(program, name(), at, callee, crate::callee_shown::CalleeGap::NoBody, ground.view()))
}

// ---------------------------------------------------------------------------
// Polymorphization Layout-Canonicalization Pipeline Wiring
// ---------------------------------------------------------------------------

/// Maximum distinct generic callees analyzed in one bounded interprocedural BFS closure (Rule 18).
const MAX_POLY_CALLEES: usize = 16;
/// Maximum call-graph depth explored for one generic callee's polymorphization closure (Rule 18).
const MAX_POLY_DEPTH: u8 = 4;
/// Maximum distinct ADTs gathered for one polymorphization closure's
/// [`AdtGraphSummary`](crate::front2::poly_canon::AdtGraphSummary) (Rule 18).
const MAX_POLY_ADTS: usize = 64;

enum PolyCalleeStep {
    Use(Instance),
    NeedPoly(ItemKey),
    Untabled(ItemKey),
}

struct FrontPolyFacts<'p, 'a, P> {
    program: &'p P,
    phantom_data: Option<ItemKey>,
    manually_drop: Option<ItemKey>,
    own_box: Option<ItemKey>,
    adt_graph: &'a crate::front2::poly_canon::AdtGraphSummary<'a>,
}

fn intrinsic_which<P: FrontEnd>(program: &P, item: ItemKey) -> Option<blaze_build::intrinsics::Which> {
    let blaze_build::Intrinsic::Table(which) = program.intrinsic(item)? else { return None };
    Some(which)
}

impl<P: FrontEnd> crate::front2::poly_canon::AnalysisFacts for FrontPolyFacts<'_, '_, P> {
    fn phantom_data(&self) -> Option<ItemKey> {
        self.phantom_data
    }

    fn manually_drop(&self) -> Option<ItemKey> {
        self.manually_drop
    }

    fn own_box(&self) -> Option<ItemKey> {
        self.own_box
    }

    fn adt_summary(&self, adt: ItemKey) -> Option<(&[crate::front2::poly_canon::AdtParamUse], bool)> {
        self.adt_graph.get(adt)
    }

    fn intrinsic_which(&self, item: ItemKey) -> Option<blaze_build::intrinsics::Which> {
        intrinsic_which(self.program, item)
    }

    fn is_trait_method(&self, item: ItemKey) -> bool {
        self.program.fn_index(item).and_then(|c| self.program.function(c)).is_some_and(|f| matches!(f.kind, FnKind::Trait(_)))
    }
}

const MAX_WALK_NODES: usize = crate::front2::poly_canon::MAX_TYPE_WALK_NODES;

/// Walks every [`PNode`] reachable from `roots` and `lists` inside `tys` using an explicit
/// worklist stack and an O(1) `visited` set in `alloc` (zero recursion, zero full-arena scan).
/// Returns whether the walk reached every node within its bound and with valid type handles.
///
/// Complexity: O(|reachable|) time and space instead of O(|tys.nodes()|), completely independent
/// of unrelated types interned in a shared `Store.tys` arena (Rules 16, 18, 25).
fn walk_ty_roots<'a>(
    tys: blaze_typeck::PTys<'_>,
    roots: &[PTy],
    lists: &[List],
    alloc: Alloc<'a>,
    mut visit: impl FnMut(PNode),
) -> bool {
    let mut complete = true;
    let mut stack = guard(CapVec::new(), alloc);
    with alloc = alloc {
        stack.0.reserve_exact(roots.len());
        for &list in lists.iter().rev() {
            if let Ok(items) = tys.list(list) {
                for &ty in items.iter().rev() {
                    stack.0.push(ty);
                }
            } else {
                complete = false;
            }
        }
        for &ty in roots.iter().rev() {
            stack.0.push(ty);
        }
    }
    let mut seen = guard(CapSet::new(), alloc);
    let mut children = guard(CapVec::new(), alloc);
    with alloc = alloc {
        while let Some(ty) = stack.0.pop() {
            if !seen.0.insert(ty) {
                continue;
            }
            if seen.0.len() > MAX_WALK_NODES {
                return false;
            }
            let Ok(node) = tys.node(ty) else {
                complete = false;
                continue;
            };
            visit(node);
            children.0.clear();
            if tys.children_of(node, &mut crate::guarded::ExtendScratch(&mut children.0, alloc)).is_ok() {
                for &child in children.0.iter().rev() {
                    if !seen.0.contains(&child) {
                        stack.0.push(child);
                    }
                }
            } else {
                complete = false;
            }
        }
    }
    complete
}

/// Walk only runtime roots. The shared table may also contain verification types.
fn collect_checked_ty_roots(
    exec: &CheckedExecBody<'_>,
    roots: &mut CapVec<PTy>,
    lists: &mut CapVec<List>,
) using alloc: Alloc<'_> {
    let done = exec.checked();
    roots.clear();
    lists.clear();
    roots.extend_from_slice(done.expr_ty.as_slice());
    roots.extend_from_slice(done.pat_ty.as_slice());
    roots.extend_from_slice(done.local_ty.as_slice());
    roots.extend_from_slice(done.adjusts.column::<2>());
    roots.extend_from_slice(done.capture_places.column::<5>());
    roots.extend_from_slice(done.capture_projs.column::<3>());
    roots.extend_from_slice(done.closures.column::<2>());
    for opt_ty in done.closures.column::<3>() {
        if let Some(ty) = *opt_ty {
            roots.push(ty);
        }
    }
    for &(_, ty) in done.hidden.iter() {
        roots.push(ty);
    }
    for &(_, ty) in done.awaited.iter() {
        roots.push(ty);
    }
    roots.extend_from_slice(done.fru_fields.column::<2>());
    if let Some(ty) = done.inferred_output {
        roots.push(ty);
    }

    lists.extend_from_slice(done.callees.column::<2>());
    lists.extend_from_slice(done.const_args.column::<1>());
    lists.extend_from_slice(done.pat_const_args.column::<1>());
    for proj in done.selected.iter() {
        lists.push(proj.args);
        if let blaze_typeck::Selected::Impl { args, .. } = proj.selected {
            lists.push(args);
        }
    }
}

/// Stores a concrete (non-canonicalizable) entry for `root_key` in `core.work.poly_cache`,
/// optionally publishing it to `SharedLazyFront`.
fn store_poly_concrete<P: FrontEnd>(
    core: &mut MakerCore,
    root_key: ItemKey,
    analyzed: bool,
    publish: bool,
    program: &P,
) {
    let alloc = core.work.alloc;
    with alloc = alloc {
        core.work.poly_cache.insert(
            root_key,
            PolyCached {
                usage: Covariant::new(CapVec::new(), alloc),
                deps: Covariant::new(CapVec::new(), alloc),
                adt_deps: Covariant::new(CapVec::new(), alloc),
                can_canon: false,
                analyzed,
            },
        );
    }
    if publish {
        if let Some(shared) = program.shared_front() {
            if let Some(root_origin) = program.key_origin(root_key, shared.alloc()) {
                let salloc = shared.alloc();
                shared.put_poly_usage(
                    root_key,
                    &root_origin,
                    &[],
                    SharedVec::new_in(salloc),
                    SharedVec::new_in(salloc),
                    false,
                );
            }
        }
    }
}

/// Deterministic mode for callee-side interprocedural polymorphization (Rules 16, 25, 73).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum InterprocPolyMode {
    /// Witness-free (`Unused` / `OpaquePtr` only) derived purely from immutable head/signature/item
    /// text and memoized in `SharedLazyFront::poly_witness_free` (zero `NeedPoly` retries, zero
    /// speculative `core.try_ensure`, 100% worker-order independent, 100% LIR-signature-invariant
    /// for parallel, `BuildSink::Lir`, and `--aot-experimental` / `--standalone` / `--release` builds).
    WitnessFree,
    /// Full depth-4 BFS over checked bodies (`Unused`, `OpaquePtr`, `LayoutOnly`) via `NeedPoly`
    /// and `compute_poly_summary` (single-worker non-LIR-capture JIT entry builds).
    Full,
}

/// Deterministic gate deciding the callee-side interprocedural polymorphization mode for
/// `(sink, has_shared_front, allow_full_bfs)`.
///
/// - Single-worker non-LIR-capture entry builds with `allow_full_bfs == true`: `Full` (depth-4
///   checked-body BFS over `Unused`, `OpaquePtr`, and `LayoutOnly`).
/// - All other `BuildSink::Entry` builds (including production `Maker::of_roots`/`of_start`,
///   parallel `SharedLazyFront` builds, and `--aot-experimental` / `--standalone` / `--release` LIR-capturing
///   builds) and `BuildSink::Lir`: `WitnessFree` (`Unused` / `OpaquePtr` only, zero `try_ensure`,
///   zero `NeedPoly` retries, 100% worker-order independent, 100% LIR-signature-invariant).
#[inline]
fn interproc_poly_mode_for<A: core::alloc::Allocator>(
    sink: &BuildSink<'_, '_, A>,
    has_shared_front: bool,
    allow_full_bfs: bool,
) -> InterprocPolyMode {
    match sink {
        BuildSink::Entry { lir_capture: None, .. } if !has_shared_front && allow_full_bfs => {
            InterprocPolyMode::Full
        }
        BuildSink::Entry { .. } | BuildSink::Lir { .. } => InterprocPolyMode::WitnessFree,
    }
}

struct LangFacts {
    phantom_data: Option<ItemKey>,
    manually_drop: Option<ItemKey>,
    own_box: Option<ItemKey>,
}

impl LangFacts {
    fn load<P: FrontEnd>(program: &P) -> Result<Self, RunError> {
        Ok(Self {
            phantom_data: program.lang_item(LangItem::PhantomData).map_err(RunError::Lang)?,
            manually_drop: program.lang_item(LangItem::ManuallyDrop).map_err(RunError::Lang)?,
            own_box: program.lang_item(LangItem::OwnedBox).map_err(RunError::Lang)?,
        })
    }

    fn collect_witness_adt(&self, node: PNode, keys: &mut CapVec<ItemKey>, seen: &mut CapSet<ItemKey>)
    using alloc: Alloc<'_> {
        if let PNode::Adt(key, args) = node {
            if args != List::EMPTY
                && self.phantom_data != Some(key)
                && self.manually_drop != Some(key)
                && keys.len() < MAX_POLY_ADTS
                && seen.insert(key)
            {
                keys.push(key);
            }
        }
    }
}

fn poly_drop_trait<P: FrontEnd>(program: &P) -> Result<Option<ItemKey>, RunError> {
    match program.drop_trait() {
        Some((key, _)) => Ok(Some(key)),
        None => program.lang_item(LangItem::Drop).map_err(RunError::Lang),
    }
}

impl AnalysisFacts for LangFacts {
    fn phantom_data(&self) -> Option<ItemKey> { self.phantom_data }
    fn manually_drop(&self) -> Option<ItemKey> { self.manually_drop }
    fn own_box(&self) -> Option<ItemKey> { self.own_box }
}

/// Keep the field buffers alive only for analysis. The resulting graph borrows
/// scratch independently of the program and the temporary input slices.
fn analyze_loaded_adts<'a, P: FrontEnd>(
    program: &P,
    flags: &[(ItemKey, bool)],
    facts: &LangFacts,
    scratch: Alloc<'a>,
    name: &dyn Fn() -> Named,
) -> Result<crate::front2::poly_canon::AdtGraphSummary<'a>, RunError> {
    with alloc = scratch {
        let mut heads = Covariant::new(CapVec::with_capacity(flags.len()), scratch);
        for &(key, has_drop_impl) in flags {
            let Some(adt) = program.adt(key) else {
                return Err(RunError::NoAdt { function: name(), adt: key, path: program.item_named(key) });
            };
            let mut fields = Covariant::new(CapVec::with_capacity(adt.fields.len()), scratch);
            for field in adt.fields {
                fields.push(field.ty);
            }
            heads.push((key, has_drop_impl, adt.generics, adt.types, fields));
        }
        let mut inputs = Covariant::new(CapVec::with_capacity(heads.len()), scratch);
        for &(key, has_drop_impl, param_count, tys, ref fields) in heads.iter() {
            inputs.push(AdtDefInput { key, param_count, field_tys: fields.as_slice(), has_drop_impl, tys });
        }
        analyze_adt_graph(inputs.as_slice(), facts, scratch)
            .map_err(|error| RunError::Poly { function: name(), error })
    }
}

/// Resolves and memoizes the per-ADT [`AdtParamUse`] summary (via `analyze_adt_graph` over
/// immutable ADT heads, zero `check_one`) for `root_adt` across worker-local
/// `QueryCache::adt_param_use` and command-scoped `SharedLazyFront::adt_param_use` (Rule 25).
#[expect(clippy::too_many_arguments, reason = "memoizes immutable ADT graph summary across worker cache and SharedLazyFront")]
fn cached_witness_free_adt_summary<P: FrontEnd>(
    program: &P,
    cache: &core::cell::RefCell<QueryCache>,
    callee_row: usize,
    root_adt: ItemKey,
    facts: &LangFacts,
    drop_trait: Option<ItemKey>,
    scratch: Alloc<'_>,
    name: &dyn Fn() -> Named,
) -> Result<(), RunError> {
    if cache.borrow().adt_param_use.contains_key(&root_adt) {
        return Ok(());
    }
    if let Some(shared) = program.shared_front() {
        if let Some(entry) = shared.get_adt_param_use(root_adt) {
            let mut c = cache.borrow_mut();
            let calloc = c.alloc;
            with alloc = calloc {
                let uses = Covariant::new(CapVec::from_slice(entry.uses.as_slice()), calloc);
                let adt_deps = Covariant::new(CapVec::from_slice(entry.adt_deps.as_slice()), calloc);
                c.adt_param_use.insert(
                    root_adt,
                    CachedAdtParamUse { uses, has_drop_impl: entry.has_drop_impl, adt_deps },
                );
            }
            return Ok(());
        }
    }

    // BFS over transitive generic ADTs reachable from `root_adt`'s fields (capped at `MAX_POLY_ADTS`).
    let mut adt_keys = Covariant::new(CapVec::new(), scratch);
    let mut adt_seen = guard(CapSet::new(), scratch);
    with alloc = scratch {
        adt_keys.push(root_adt);
        adt_seen.0.insert(root_adt);
    }

    let mut field_roots = Covariant::new(CapVec::new(), scratch);
    let mut cursor = 0usize;
    while let Some(&k) = adt_keys.as_slice().get(cursor) {
        cursor += 1;
        let Some(adt) = program.adt(k) else {
            return Err(RunError::NoAdt { function: name(), adt: k, path: program.item_named(k) });
        };
        field_roots.clear();
        with alloc = scratch {
            field_roots.reserve(adt.fields.len());
            field_roots.extend_from_iter(adt.fields.iter().map(|f| f.ty));
        }
        walk_ty_roots(adt.types, field_roots.as_slice(), &[], scratch, |node| {
            if let PNode::Adt(inner, args) = node {
                if args != List::EMPTY
                    && facts.phantom_data != Some(inner)
                    && adt_keys.len() < MAX_POLY_ADTS
                    && (with alloc = scratch { adt_seen.0.insert(inner) })
                {
                    with alloc = scratch { adt_keys.push(inner); }
                }
            }
        });
    }

    // Resolve `has_drop_impl` for each ADT in the closure (memoized in QueryCache + SharedLazyFront).
    let mut adt_drop_flags = with alloc = scratch {
        Covariant::new(CapVec::with_capacity(adt_keys.len()), scratch)
    };
    for &k in adt_keys.iter() {
        let has_drop = cached_has_drop_impl(program, cache, callee_row, drop_trait, k, scratch)
            .map_err(|error| RunError::Build { function: name(), error: BuildError::Select(error), range: None })?;
        with alloc = scratch { adt_drop_flags.push((k, has_drop)); }
    }

    let graph = analyze_loaded_adts(program, adt_drop_flags.as_slice(), facts, scratch, name)?;

    if let Some((root_uses, root_has_drop)) = graph.get(root_adt) {
        if let Some(shared) = program.shared_front() {
            if let Some(root_origin) = program.key_origin(root_adt, shared.alloc()) {
                let all_non_local = adt_keys.iter().all(|&k| {
                    program
                        .key_origin(k, shared.alloc())
                        .is_some_and(|orig| !orig.is_body_local())
                });
                if all_non_local {
                    let _ = shared.put_adt_param_use(
                        root_adt,
                        &root_origin,
                        root_uses,
                        root_has_drop,
                        adt_keys.as_slice(),
                    );
                }
            }
        }
        let mut c = cache.borrow_mut();
        let calloc = c.alloc;
        with alloc = calloc {
            let uses = Covariant::new(CapVec::from_slice(root_uses), calloc);
            let deps = Covariant::new(CapVec::from_slice(adt_keys.as_slice()), calloc);
            c.adt_param_use.insert(
                root_adt,
                CachedAdtParamUse { uses, has_drop_impl: root_has_drop, adt_deps: deps },
            );
        }
    }
    Ok(())
}
struct WitnessFreeFacts<'p, 'a, P> {
    program: &'p P,
    phantom_data: Option<ItemKey>,
    manually_drop: Option<ItemKey>,
    own_box: Option<ItemKey>,
    adts: &'a CapMap<ItemKey, (Covariant<'a, CapVec<AdtParamUse>>, bool, Covariant<'a, CapVec<ItemKey>>)>,
}
impl<P: FrontEnd> AnalysisFacts for WitnessFreeFacts<'_, '_, P> {
    fn phantom_data(&self) -> Option<ItemKey> { self.phantom_data }
    fn manually_drop(&self) -> Option<ItemKey> { self.manually_drop }
    fn own_box(&self) -> Option<ItemKey> { self.own_box }
    fn adt_summary(&self, adt: ItemKey) -> Option<(&[AdtParamUse], bool)> {
        self.adts.get(&adt).map(|(uses, has_drop, _)| (uses.as_slice(), *has_drop))
    }
    fn adt_field_is_primitive(&self, adt: ItemKey, field_name: &str) -> bool {
        let Some(def) = self.program.adt(adt) else {
            return false;
        };
        if def.kind != blaze_typeck::AdtKind::Struct || def.variants.len() != 1 {
            return false;
        }
        let field_ty = if let Ok(idx) = field_name.parse::<usize>() {
            def.fields.get(idx).map(|f| f.ty)
        } else {
            let target = blaze_typeck::Name::of(field_name);
            def.fields.iter().find(|f| f.name == target).map(|f| f.ty)
        };
        field_ty.is_some_and(|ty| {
            matches!(
                def.types.node(ty),
                Ok(PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_))
            )
        })
    }
}


/// Memoizes worker-order-independent [`WitnessFreePlan`]s per callee `ItemKey` across
/// worker-local `QueryCache::poly_walk_plan` and command-scoped `SharedLazyFront::poly_witness_free`
/// using ONLY immutable head/signature/item-text/impl-header/ADT-field facts (zero `check_one`,
/// zero `try_ensure`, Rule 25).
fn cached_witness_free_poly_plan<'f, P: FrontEnd>(
    program: &P,
    cache: &core::cell::RefCell<QueryCache>,
    callee_key: ItemKey,
    callee_row: usize,
    alloc: Alloc<'f>,
    name: &dyn Fn() -> Named,
) -> Result<crate::front2::poly_canon::WitnessFreePlan<'f>, RunError> {
    if let Some(plan) = cache.borrow().poly_walk_plan.get().0.get(&callee_key) {
        return Ok(plan.clone_in(alloc));
    }

    if let Some(shared) = program.shared_front() {
        if let Some(entry) = shared.get_poly_witness_free(callee_key) {
            // Copy the shared plan directly into the caller's allocation.
            let plan_out = WitnessFreePlan::Usage {
                usage: Covariant::new(with alloc = alloc { CapVec::from_slice(entry.usage.as_slice()) }, alloc),
                adt_deps: Covariant::new(with alloc = alloc { CapVec::from_slice(entry.adt_deps.as_slice()) }, alloc),
                can_canon: entry.can_canon,
                shared_witness_eligible: true,
            };
            let mut c = cache.borrow_mut();
            let owned = plan_out.clone_in(c.alloc);
            with alloc = c.alloc {
                c.poly_walk_plan.insert(callee_key, owned);
            }
            return Ok(plan_out);
        }
    }

    let f = program.function(callee_row).ok_or_else(|| missing_row(callee_row))?;
    let sig = program.sig(callee_row).ok_or_else(|| missing_row(callee_row))?;
    let impl_header = program.impl_header_text(callee_row);
    let is_impl_method = matches!(f.kind, FnKind::Impl(_)) || impl_header.is_some();
    let plan = if program.ctor_of(callee_key).is_some()
        || program.intrinsic(callee_key).is_some()
        || Some(callee_key) == program.fn_lang(FnLang::DropInPlace)
        || !matches!(f.kind, FnKind::Free | FnKind::Impl(_))
        || sig.parent_count.saturating_add(sig.own_count) == 0
    {
        WitnessFreePlan::Usage {
            usage: Covariant::new(CapVec::new(), alloc),
            adt_deps: Covariant::new(CapVec::new(), alloc),
            can_canon: false,
            shared_witness_eligible: true,
        }
    } else if let Some(text) = program.item_text(callee_row) {
        let lang = LangFacts::load(program)?;
        let LangFacts { phantom_data, manually_drop, own_box } = lang;

        // Collect distinct generic ADTs referenced in `sig.inputs` / `sig.output` and populate
        // their immutable `AdtParamUse` summaries via `SharedLazyFront::adt_param_use`.
        let mut sig_adts = Covariant::new(CapVec::new(), alloc);
        let mut seen = guard(CapSet::new(), alloc);
        let sig_roots = with alloc = alloc {
            let mut roots = Covariant::new(CapVec::with_capacity(sig.inputs.len().saturating_add(1)), alloc);
            roots.extend_from_slice(sig.inputs);
            roots.push(sig.output);
            roots
        };
        walk_ty_roots(sig.types, sig_roots.as_slice(), &[], alloc, |node| {
            with alloc = alloc { lang.collect_witness_adt(node, &mut sig_adts, &mut seen.0); }
        });
        if !sig_adts.is_empty() {
            let drop_trait = poly_drop_trait(program)?;
            for &adt_k in sig_adts.iter() {
                cached_witness_free_adt_summary(
                    program,
                    cache,
                    callee_row,
                    adt_k,
                    &lang,
                    drop_trait,
                    alloc,
                    name,
                )?;
            }
        }

        // Snapshot resolved ADT summaries into `alloc` so `cache` is not borrowed during analysis.
        let adt_entries = with alloc = alloc {
            let mut entries = guard(CapMap::with_capacity(sig_adts.len()), alloc);
            let c = cache.borrow();
            for &adt_k in sig_adts.iter() {
                if let Some(entry) = c.adt_param_use.get().0.get(&adt_k) {
                    let uses = Covariant::new(CapVec::from_slice(entry.uses.as_slice()), alloc);
                    let deps = Covariant::new(CapVec::from_slice(entry.adt_deps.as_slice()), alloc);
                    entries.0.insert(adt_k, (uses, entry.has_drop_impl, deps));
                }
            }
            entries
        };

        let wf_facts = WitnessFreeFacts {
            program,
            phantom_data,
            manually_drop,
            own_box,
            adts: &adt_entries.0,
        };

        let mut raw_plan = analyze_witness_free_plan(
            &sig,
            f.abi,
            is_impl_method,
            text,
            impl_header,
            &wf_facts,
            alloc,
            alloc,
        )
        .map_err(|error| RunError::Poly { function: name(), error })?;

        // Expand `adt_deps` with each consulted ADT's transitive BFS field-ADT closure so callers
        // record `ReadKind::Adt` for every transitive ADT definition (Rule 21).
        if let WitnessFreePlan::Usage { ref mut adt_deps, can_canon: true, .. } = raw_plan {
            if !adt_deps.is_empty() {
                // Moved into WitnessFreePlan::Usage.adt_deps below.
                let mut expanded = Covariant::new(with alloc = alloc { CapVec::with_capacity(adt_deps.len()) }, alloc);
                let mut seen_expanded = with alloc = alloc { guard(CapSet::with_capacity(adt_deps.len()), alloc) };
                for &root_k in adt_deps.iter() {
                    if let Some((_, _, deps)) = adt_entries.0.get(&root_k) {
                        for &d in deps.iter() {
                            let inserted = with alloc = alloc { seen_expanded.0.insert(d) };
                            if inserted {
                                with alloc = alloc { expanded.push(d) }
                            }
                        }
                    } else {
                        let inserted = with alloc = alloc { seen_expanded.0.insert(root_k) };
                        if inserted {
                            with alloc = alloc { expanded.push(root_k) }
                        }
                    }
                }
                *adt_deps = expanded;
            }
        }
        raw_plan
    } else {
        WitnessFreePlan::Usage {
            usage: Covariant::new(CapVec::new(), alloc),
            adt_deps: Covariant::new(CapVec::new(), alloc),
            can_canon: false,
            shared_witness_eligible: true,
        }
    };

    if let WitnessFreePlan::Usage { ref usage, ref adt_deps, can_canon, shared_witness_eligible: true } = plan {
        if let Some(shared) = program.shared_front() {
            if let Some(root_origin) = program.key_origin(callee_key, shared.alloc()) {
                shared.put_poly_witness_free(
                    callee_key,
                    &root_origin,
                    usage.as_slice(),
                    adt_deps.as_slice(),
                    can_canon,
                );
            }
        }
    }

    {
        let mut c = cache.borrow_mut();
        let owned = plan.clone_in(c.alloc);
        with alloc = c.alloc {
            c.poly_walk_plan.insert(callee_key, owned);
        }
    }

    Ok(plan)
}

/// Returns `true` iff `poly_canon::analyze_checked_body` is mathematically guaranteed to mark
/// every generic parameter of `row` as `CanonLevel::Concrete` without inspecting any ADTs or
/// callees (matching the fast whole-body guards in `poly_canon.rs`).
fn is_whole_body_concrete<P: FrontEnd>(program: &P, row: usize, done: &Checked<'_>) -> bool {
    let Some(f) = program.function(row) else { return false };
    let Some(sig) = program.sig(row) else { return false };
    if f.abi != blaze_build::Abi::Rust
        || sig.c_variadic
        || !sig.legacy_const_generics.is_empty()
        || program.has_inline_for(row)
        || !done.closures.is_empty()
        || !done.hidden.is_empty()
        || !done.awaited.is_empty()
        || !done.promoted.is_empty()
        || !done.default_fields.is_empty()
    {
        return true;
    }
    let Some((body, _)) = f.body else {
        return true;
    };
    let view = body.view(program.body_types(row));
    if view.coroutine.is_some() {
        return true;
    }
    view.exprs.iter().any(|expr| {
        matches!(
            expr,
            blaze_typeck::Expr::ConstBlock { .. }
                | blaze_typeck::Expr::Asm { .. }
                | blaze_typeck::Expr::Closure { .. }
                | blaze_typeck::Expr::AsyncBlock { .. }
                | blaze_typeck::Expr::Await(_)
                | blaze_typeck::Expr::Do(_)
                | blaze_typeck::Expr::Defer(_)
                | blaze_typeck::Expr::FormatArgs { .. }
                | blaze_typeck::Expr::OffsetOf { .. }
        )
    })
}

/// Memoizes `poly_canon::poly_body_text_digest` per function `ItemKey` in `QueryCache` so
/// generic function source text is lexed and digested at most once per worker epoch instead of
/// once per instantiation, call site, or retry round.
fn cached_poly_body_text_digest<P: FrontEnd>(
    program: &P,
    cache: &core::cell::RefCell<QueryCache>,
    dep: ItemKey,
    dep_c: usize,
    scratch: Alloc<'_>,
) -> Result<Option<ContentId>, crate::front2::poly_canon::PolyError> {
    if let Some(&hit) = cache.borrow().poly_body_text.get().0.get(&dep) {
        return Ok(hit);
    }
    let dep_f = program.function(dep_c).ok_or(crate::front2::poly_canon::PolyError::NotGround { what: "missing dependency function" })?;
    let digest = match program.item_text(dep_c) {
        None => None,
        Some(text) => {
            let dep_sig = program.sig(dep_c).ok_or(crate::front2::poly_canon::PolyError::NotGround { what: "missing dependency signature" })?;
            let impl_header = program.impl_header_text(dep_c);
            Some(crate::front2::poly_canon::poly_body_text_digest(
                text,
                impl_header,
                &dep_sig,
                dep_f.abi,
                program.verification_enabled(dep),
                scratch,
            )?)
        }
    };
    let mut c = cache.borrow_mut();
    with alloc = c.alloc {
        c.poly_body_text.insert(dep, digest);
    }
    Ok(digest)
}

/// Looks up `root_key` in `SharedLazyFront::poly_usage` (if attached) and imports its verified
/// deterministic depth-0 summary into `core.work.poly_cache`, returning `true` on a valid hit.
fn try_load_shared_poly_summary<P: FrontEnd>(
    program: &mut P,
    core: &mut MakerCore,
    root_key: ItemKey,
) -> bool {
    let Some(shared) = program.shared_front() else {
        return false;
    };
    let Some(entry) = shared.get_poly_usage(root_key) else {
        return false;
    };
    for item in entry.deps.iter() {
        if !program.ensure_key_origin(item.key, &item.origin) {
            return false;
        }
    }
    for item in entry.adt_deps.iter() {
        if !program.ensure_key_origin(item.key, &item.origin) {
            return false;
        }
    }
    let alloc = core.work.alloc;
    with alloc = alloc {
        let usage = Covariant::new(CapVec::from_slice(&entry.usage), alloc);
        let mut deps = Covariant::new(CapVec::with_capacity(entry.deps.len().min(MAX_POLY_CALLEES)), alloc);
        deps.extend_from_iter(entry.deps.iter().map(|item| item.key));
        let mut adt_deps = Covariant::new(CapVec::with_capacity(entry.adt_deps.len().min(MAX_POLY_ADTS)), alloc);
        adt_deps.extend_from_iter(entry.adt_deps.iter().map(|item| item.key));
        core.work.poly_cache.insert(
            root_key,
            PolyCached { usage, deps, adt_deps, can_canon: entry.can_canon, analyzed: true },
        );
    }
    true
}

/// Computes and caches the propagated polymorphization parameter-usage summary for `root_key`
/// over a bounded interprocedural BFS closure (single-worker builds without `SharedLazyFront`).
#[inline(never)]
fn compute_poly_summary<P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    checks: &mut CheckCount,
    root_key: ItemKey,
    fn_alloc: Alloc<'_>,
) -> Result<(), RunError> {
    if core.work.poly_cache.contains_key(&root_key) {
        return Ok(());
    }
    // Parallel multi-crate builds (`SharedLazyFront` attached) never perform callee-side
    // interprocedural canonicalization or speculative `core.try_ensure` (Rule 25). Guard here as
    // well so callee-side lookup can never observe depth-0 instance-side summaries published to
    // `SharedLazyFront::poly_usage`.
    if program.shared_front().is_some() {
        store_poly_concrete(core, root_key, false, false, &*program);
        return Ok(());
    }

    let drop_in_place = program.fn_lang(FnLang::DropInPlace);
    if Some(root_key) == drop_in_place || program.ctor_of(root_key).is_some() || program.intrinsic(root_key).is_some() {
        store_poly_concrete(core, root_key, true, false, &*program);
        return Ok(());
    }

    // 1. Bounded BFS over direct generic callees within `root_key`'s own crate (never
    //    speculatively crossing into unchecked transitive dep/toolchain crates).
    let root_crate_prefix = root_key.0 >> 64;
    let mut queue = guard(CapVec::new(), fn_alloc);
    let mut visited = guard(CapSet::new(), fn_alloc);
    let mut analyzed_rows = guard(CapVec::new(), fn_alloc);
    let mut body_roots = guard(CapVec::new(), fn_alloc);
    let mut body_lists = guard(CapVec::new(), fn_alloc);
    let mut had_ensure_err = false;
    with alloc = fn_alloc {
        queue.0.push((root_key, 0));
    }
    let mut qhead = 0usize;
    while analyzed_rows.0.len() < MAX_POLY_CALLEES {
        let Some(&(key, depth)) = queue.0.as_slice().get(qhead) else { break };
        qhead += 1;
        let fresh = with alloc = fn_alloc { visited.0.insert(key) };
        if !fresh {
            continue;
        }
        if depth > 0 && (key.0 >> 64) != root_crate_prefix {
            continue;
        }
        if Some(key) == drop_in_place || program.ctor_of(key).is_some() || program.intrinsic(key).is_some() {
            continue;
        }
        let row = match core.try_ensure(program, typing, key, checks, fn_alloc) {
            Ok(Some(c)) => c,
            Ok(None) => continue,
            Err(()) => {
                // Uncheckable callee (e.g. cold lib error or workspace check error): keep concrete
                // here so the root caller still compiles and `Walk` replays the callee's recorded
                // first refusal if reachable.
                had_ensure_err = true;
                continue;
            }
        };
        let f = program.function(row).ok_or_else(|| missing_row(row))?;
        if f.body.is_none() || program.item_text(row).is_none() || !matches!(f.kind, FnKind::Free | FnKind::Impl(_)) {
            continue;
        }
        let sig = program.sig(row).ok_or_else(|| missing_row(row))?;
        if sig.parent_count.saturating_add(sig.own_count) == 0 {
            continue;
        }
        let Some(done) = core.checked.as_slice().get(row).and_then(Option::as_ref) else {
            continue;
        };
        if depth == 0 && is_whole_body_concrete(&*program, row, done) {
            store_poly_concrete(core, root_key, true, false, &*program);
            return Ok(());
        }
        with alloc = fn_alloc {
            analyzed_rows.0.push((key, row));
        }

        if depth < MAX_POLY_DEPTH {
            let next_depth = depth + 1;
            let exec = published_exec(&*program, row, done)?;
            let done = exec.checked();
            let view = done.types.view();
            with alloc = fn_alloc {
                collect_checked_ty_roots(&exec, &mut body_roots.0, &mut body_lists.0);
            }
            let mut enqueue = |callee_key: ItemKey, arg_list: List| {
                if arg_list != List::EMPTY && !visited.0.contains(&callee_key) {
                    let is_trait = program.fn_index(callee_key).and_then(|c| program.function(c)).is_some_and(|f| matches!(f.kind, FnKind::Trait(_)));
                    if !is_trait && program.intrinsic(callee_key).is_none() && program.ctor_of(callee_key).is_none() {
                        with alloc = fn_alloc {
                            queue.0.push((callee_key, next_depth));
                        }
                    }
                }
            };
            walk_ty_roots(view, body_roots.0.as_slice(), body_lists.0.as_slice(), fn_alloc, |node| {
                if let PNode::FnDef(callee_key, arg_list) = node {
                    enqueue(callee_key, arg_list);
                }
            });
            let callee_items = done.callees.column::<1>();
            let callee_args = done.callees.column::<2>();
            for (&item, &args) in callee_items.iter().zip(callee_args.iter()) {
                enqueue(item, args);
            }
        }
    }

    finish_poly_summary(program, core, root_key, analyzed_rows.0.as_slice(), had_ensure_err, !had_ensure_err, fn_alloc)
}

/// Analyzes `root_key` locally at depth 0 using its ALREADY-checked body row `root_row` (ZERO
/// speculative `core.try_ensure` calls, 100% deterministic across parallel workers, Rule 25).
///
/// Because parallel `SharedLazyFront` builds keep checked `poly_usage` strictly separate from
/// witness-free `poly_witness_free` (`interproc_poly_mode_for`), depth-0 local summaries are
/// safely shared across parallel workers and epoch resets via `SharedLazyFront::poly_usage`
/// without affecting callee canonicalization order.
fn compute_poly_summary_checked_local<P: FrontEnd>(
    program: &mut P,
    core: &mut MakerCore,
    root_key: ItemKey,
    root_row: usize,
    fn_alloc: Alloc<'_>,
) -> Result<(), RunError> {
    if core.work.poly_cache.get().0.get(&root_key).is_some_and(|c| c.analyzed) {
        return Ok(());
    }
    let trivially_concrete = {
        let f = program.function(root_row).ok_or_else(|| missing_row(root_row))?;
        let sig = program.sig(root_row).ok_or_else(|| missing_row(root_row))?;
        match core.checked.as_slice().get(root_row).and_then(Option::as_ref) {
            None => true,
            Some(done) => {
                f.body.is_none()
                    || program.item_text(root_row).is_none()
                    || !matches!(f.kind, FnKind::Free | FnKind::Impl(_))
                    || sig.parent_count.saturating_add(sig.own_count) == 0
                    || is_whole_body_concrete(&*program, root_row, done)
            }
        }
    };
    if trivially_concrete {
        store_poly_concrete(core, root_key, true, false, &*program);
        return Ok(());
    }
    if try_load_shared_poly_summary(program, core, root_key) {
        return Ok(());
    }
    let analyzed_rows = [(root_key, root_row)];
    finish_poly_summary(program, core, root_key, &analyzed_rows, false, true, fn_alloc)
}

/// Runs Steps 2–4 (generic ADT graph gathering, body analysis, call-graph propagation, cache
/// storage) for `root_key` over `analyzed_rows`.
fn finish_poly_summary<P: FrontEnd>(
    program: &mut P,
    core: &mut MakerCore,
    root_key: ItemKey,
    analyzed_rows: &[(ItemKey, usize)],
    had_ensure_err: bool,
    publish: bool,
    fn_alloc: Alloc<'_>,
) -> Result<(), RunError> {
    let alloc = core.work.alloc;
    let Some(&(_, root_row)) = analyzed_rows.first().filter(|&&(k, _)| k == root_key) else {
        store_poly_concrete(core, root_key, true, publish && !had_ensure_err, &*program);
        return Ok(());
    };
    let root_trivially_concrete = core
        .checked
        .as_slice()
        .get(root_row)
        .and_then(Option::as_ref)
        .map_or(true, |done| is_whole_body_concrete(&*program, root_row, done));
    if root_trivially_concrete {
        store_poly_concrete(core, root_key, true, false, &*program);
        return Ok(());
    }

    let lang_facts = LangFacts::load(&*program)?;
    let LangFacts { phantom_data, manually_drop, own_box } = lang_facts;

    // 2. Collect ONLY generic ADTs (`args != List::EMPTY`, skipping `PhantomData` which is
    //    special-cased in `poly_canon`) reachable from analyzed function signatures, checked
    //    bodies, and transitively their fields, up to `MAX_POLY_ADTS`. Non-generic ADTs cannot
    //    wrap any generic parameter, so skipping them avoids loading unrelated heads/Drop impls.
    let mut adt_keys = Covariant::new(CapVec::new(), fn_alloc);
    let mut adt_fields_walked = Covariant::new(CapVec::new(), fn_alloc);
    let mut adt_drop_state = Covariant::new(CapVec::new(), fn_alloc);
    let mut adt_seen = guard(CapSet::new(), fn_alloc);
    let mut sig_roots = Covariant::new(CapVec::new(), fn_alloc);
    let mut body_roots = guard(CapVec::new(), fn_alloc);
    let mut body_lists = guard(CapVec::new(), fn_alloc);
    for &(_, row) in analyzed_rows.iter() {
        let sig = program.sig(row).ok_or_else(|| missing_row(row))?;
        sig_roots.clear();
        with alloc = fn_alloc {
            sig_roots.reserve(sig.inputs.len().saturating_add(1));
            sig_roots.extend_from_slice(sig.inputs);
            sig_roots.push(sig.output);
        }
        let mut collect = |node| {
            if let PNode::Adt(k, args) = node {
                if args != List::EMPTY
                    && phantom_data != Some(k)
                    && adt_keys.len() < MAX_POLY_ADTS
                    && (with alloc = fn_alloc { adt_seen.0.insert(k) })
                {
                    with alloc = fn_alloc {
                        adt_keys.push(k);
                        adt_fields_walked.push(false);
                        adt_drop_state.push(None);
                    }
                }
            }
        };
        walk_ty_roots(sig.types, sig_roots.as_slice(), &[], fn_alloc, &mut collect);
        if let Some(done) = core.checked.as_slice().get(row).and_then(Option::as_ref) {
            let exec = published_exec(&*program, row, done)?;
            with alloc = fn_alloc {
                collect_checked_ty_roots(&exec, &mut body_roots.0, &mut body_lists.0);
            }
            walk_ty_roots(done.types.view(), body_roots.0.as_slice(), body_lists.0.as_slice(), fn_alloc, collect);
        }
    }

    if !adt_keys.is_empty() {
        let drop_trait = poly_drop_trait(&*program)?;
        // Each ADT's head and `Drop` impl, made by the program's ask-again until none is unmade
        // (bounded, rule 18). An ADT whose head is not made, or whose `Drop` question is unanswered,
        // is a NEED: nothing made for it, the need itself is the refusal (never "no ADT" or "has a
        // `Drop`", which made the summary depend on what this worker had loaded).
        let mut field_roots = Covariant::new(CapVec::new(), fn_alloc);
        let mut rounds = 0u32;
        loop {
            let mut unmade: Option<RunError> = None;
            let mut cursor = 0usize;
            while let Some(&k) = adt_keys.as_slice().get(cursor) {
                let walked = adt_fields_walked.as_mut_slice().get_mut(cursor).ok_or_else(|| with_name(program, root_row, |function| RunError::NoAdt {
                    function, adt: k, path: program.item_named(k),
                }))?;
                cursor += 1;
                if *walked {
                    continue;
                }
                match program.adt(k) {
                    Some(adt) => {
                        *walked = true;
                        field_roots.clear();
                        with alloc = fn_alloc {
                            field_roots.reserve(adt.fields.len());
                            field_roots.extend_from_iter(adt.fields.iter().map(|f| f.ty));
                        }
                        walk_ty_roots(adt.types, field_roots.as_slice(), &[], fn_alloc, |node| {
                            if let PNode::Adt(inner, args) = node {
                                if args != List::EMPTY
                                    && phantom_data != Some(inner)
                                    && adt_keys.len() < MAX_POLY_ADTS
                                    && (with alloc = fn_alloc { adt_seen.0.insert(inner) })
                                {
                                    with alloc = fn_alloc {
                                        adt_keys.push(inner);
                                        adt_fields_walked.push(false);
                                        adt_drop_state.push(None);
                                    }
                                }
                            }
                        });
                    }
                    None => {
                        if unmade.is_none() {
                            unmade = Some(RunError::NoAdt {
                                function: program.function(root_row).ok_or_else(|| missing_row(root_row))?.named(),
                                adt: k,
                                path: program.item_named(k),
                            });
                        }
                    }
                }
            }
            for ((&k, &walked), state) in adt_keys.iter().zip(adt_fields_walked.iter()).zip(adt_drop_state.as_mut_slice().iter_mut()) {
                if state.is_some() || !walked {
                    continue;
                }
                let build_error = |error| with_name(program, root_row, |function| RunError::Build {
                    function,
                    error: BuildError::Select(error),
                    range: None,
                });
                match cached_has_drop_impl(&*program, &core.work.query_cache, root_row, drop_trait, k, fn_alloc) {
                    Ok(has_drop) => *state = Some(has_drop),
                    Err(error @ blaze_typeck::ResolveError::Missing(_)) => {
                        if unmade.is_none() {
                            unmade = Some(build_error(error));
                        }
                    }
                    Err(error) => return Err(build_error(error)),
                }
            }
            let Some(need) = unmade else { break };
            rounds += 1;
            if rounds > 8 || !program.make_asked(root_row)? {
                return Err(need);
            }
        }
    }
    let mut adt_drop_flags = with alloc = fn_alloc {
        Covariant::new(CapVec::with_capacity(adt_keys.len()), fn_alloc)
    };
    for (idx, &key) in adt_keys.iter().enumerate() {
        let Some(&Some(has_drop)) = adt_drop_state.as_slice().get(idx) else {
            return Err(with_name(program, root_row, |function| RunError::NoAdt { function, adt: key, path: program.item_named(key) }));
        };
        with alloc = fn_alloc { adt_drop_flags.push((key, has_drop)); }
    }

    // 3. Build AdtGraphSummary over loaded generic ADTs.
    let poly_refused = |program: &P, row: usize, error| with_name(program, row, |function| RunError::Poly { function, error });
    let facts = program.function(root_row).ok_or_else(|| missing_row(root_row))?;
    let adt_graph = analyze_loaded_adts(&*program, adt_drop_flags.as_slice(), &lang_facts, fn_alloc, &|| facts.named())?;

    let facts = FrontPolyFacts { program: &*program, phantom_data, manually_drop, own_box, adt_graph: &adt_graph };

    // 4. Analyze each checked body in the BFS closure and run fixed-point propagation.
    let mut analyses = with alloc = fn_alloc {
        Covariant::new(CapVec::<FnAnalysis<'_>>::with_capacity(analyzed_rows.len()), fn_alloc)
    };
    let mut kept_bodies = with alloc = fn_alloc {
        Covariant::new(CapVec::with_capacity(analyzed_rows.len()), fn_alloc)
    };
    for &(key, row) in analyzed_rows.iter() {
        let f = program.function(row).ok_or_else(|| missing_row(row))?;
        let Some(done) = core.checked.as_slice().get(row).and_then(Option::as_ref) else { continue };
        let sig = program.sig(row).ok_or_else(|| missing_row(row))?;
        let exec = published_exec(&*program, row, done)?;
        let has_inline_for = program.has_inline_for(row);
        let a = analyze_checked_body(key, &sig, f.abi, &exec.body(), exec.checked(), has_inline_for, &facts, fn_alloc).map_err(|e| poly_refused(&*program, row, e))?;
        with alloc = fn_alloc {
            analyses.push(a);
            kept_bodies.push(done);
        }
    }
    // The callback cannot return an error. Reject the result if propagation
    // requests a row outside the analyses and bodies pushed together above.
    let missing_body = core::cell::Cell::new(false);
    let propagated = propagate_call_graph(
        analyses.as_slice(),
        &|idx| match kept_bodies.as_slice().get(idx) {
            Some(done) => done.types.view(),
            None => {
                missing_body.set(true);
                PTys::EMPTY
            }
        },
        &facts,
        fn_alloc,
    )
    .map_err(|e| poly_refused(&*program, root_row, e))?;
    if missing_body.get() {
        return Err(poly_refused(&*program, root_row, crate::front2::poly_canon::PolyError::TableFull));
    }
    drop(kept_bodies);

    let Some(root_usage) = propagated.get(root_key) else {
        store_poly_concrete(core, root_key, true, publish && !had_ensure_err, &*program);
        return Ok(());
    };
    let can_canon = root_usage.iter().any(|u| u.level() != CanonLevel::Concrete);
    let mut deps = Covariant::new(CapVec::new(), alloc);
    let mut adt_deps = Covariant::new(CapVec::new(), alloc);
    let usage = with alloc = alloc {
        if can_canon {
            deps.reserve(analyses.len());
            deps.extend_from_iter(analyses.iter().map(|a| a.item));
            deps.sort_unstable();
            dedup_sorted(&mut deps);
            adt_deps.extend_from_slice(adt_keys.as_slice());
            adt_deps.sort_unstable();
            dedup_sorted(&mut adt_deps);
        }
        Covariant::new(CapVec::from_slice(root_usage), alloc)
    };
    if publish && !had_ensure_err {
        if let Some(shared) = program.shared_front() {
            if let Some(root_origin) = program.key_origin(root_key, shared.alloc()) {
                let salloc = shared.alloc();
                // SharedLazyFront::put_poly_usage takes ownership of both SharedAlloc buffers.
                let mut shared_deps = SharedVec::with_capacity_in(deps.len(), salloc);
                let mut shared_adts = SharedVec::with_capacity_in(adt_deps.len(), salloc);
                let mut all_origins = true;
                for &dep in deps.iter() {
                    match program.key_origin(dep, salloc) {
                        Some(origin) => shared_deps.push_in(SharedPolyItem { key: dep, origin }),
                        None => {
                            all_origins = false;
                            break;
                        }
                    }
                }
                if all_origins {
                    for &adt_k in adt_deps.iter() {
                        match program.key_origin(adt_k, salloc) {
                            Some(origin @ SharedKeyOrigin::Item(_)) => {
                                shared_adts.push_in(SharedPolyItem { key: adt_k, origin });
                            }
                            Some(SharedKeyOrigin::Member { .. }) | None => {
                                all_origins = false;
                                break;
                            }
                        }
                    }
                }
                if all_origins {
                    shared.put_poly_usage(root_key, &root_origin, usage.as_slice(), shared_deps, shared_adts, can_canon);
                }
            }
        }
    }
    with alloc = alloc {
        core.work.poly_cache.insert(root_key, PolyCached { usage, deps, adt_deps, can_canon, analyzed: true });
    }
    Ok(())
}

/// Phase 2 cold witness-trampoline plan prepared for one concrete generic instantiation
/// `(tabled, concrete_args)` on `PolySink::Entry(0, None)` (default cold JIT).
struct WitnessTrampolinePlan {
    witness_target: Instance,
    tables: [blaze_build::vtable::VtableRef; blaze_build::vtable::MAX_WITNESS_BOUNDS],
    table_count: u8,
    poly_digest: Option<ContentId>,
}

/// Checks whether concrete generic instantiation `(tabled, instance.args)` is eligible for Phase 2
/// reference/Box witness-table generics (`fn<T: Tr>(&T | &mut T | *const T | *mut T | &Box<T>)`)
/// on the cold JIT path, returning the 1× `WITNESS_BODY_ITEM` target and concrete witness tables.
struct WitnessFacts<'p, 'a, P> {
    program: &'p P,
    row: usize,
    alloc: Alloc<'a>,
    phantom_data: Option<ItemKey>,
    manually_drop: Option<ItemKey>,
    own_box: Option<ItemKey>,
    non_null: Option<ItemKey>,
    drop_trait: Option<ItemKey>,
    adts: &'a CapMap<ItemKey, (Covariant<'a, CapVec<AdtParamUse>>, bool)>,
}

impl<P: FrontEnd> crate::front2::poly_canon::AnalysisFacts for WitnessFacts<'_, '_, P> {
    fn phantom_data(&self) -> Option<ItemKey> { self.phantom_data }
    fn manually_drop(&self) -> Option<ItemKey> { self.manually_drop }
    fn own_box(&self) -> Option<ItemKey> { self.own_box }
    fn non_null(&self) -> Option<ItemKey> { self.non_null }
    fn adt_summary(&self, adt: ItemKey) -> Option<(&[crate::front2::poly_canon::AdtParamUse], bool)> {
        self.adts.get(&adt).map(|(uses, drop)| (uses.as_slice(), *drop))
    }
    fn witness_trivial_zst(&self, key: ItemKey) -> bool {
        self.program.adt(key).is_some_and(|adt| {
            adt.kind == blaze_typeck::AdtKind::Struct && adt.generics == 0 && adt.fields.is_empty()
        }) && self.program.repr(key) == Ok(blaze_build::layout::ReprAttrs::RUST)
            && self.drop_trait.map_or(true, |tr| matches!(
                self.program.adt_drop_impl(self.row, tr, key, self.alloc), Ok(None)
            ))
    }
    fn witness_uninhabited_adt(&self, key: ItemKey) -> bool {
        self.program.adt(key).is_some_and(|adt| {
            adt.kind == blaze_typeck::AdtKind::Enum && adt.variants.is_empty()
        })
    }
    fn witness_enum(&self, key: ItemKey) -> Option<[crate::front2::poly_canon::WitnessEnumPayload; 2]> {
        let adt = self.program.adt(key)?;
        if adt.kind != blaze_typeck::AdtKind::Enum || adt.variants.len() != 2
            || !self.adt_summary(key).is_some_and(|(_, drop)| !drop)
            || self.program.repr(key) != Ok(blaze_build::layout::ReprAttrs::RUST)
        {
            return None;
        }
        let mut payloads = [crate::front2::poly_canon::WitnessEnumPayload::Empty; 2];
        for (i, (variant, payload)) in adt.variants.iter().zip(payloads.iter_mut()).enumerate() {
            let Ok(i) = u32::try_from(i) else { return None };
            match self.program.discriminant(key, i) {
                Ok(None) => {}
                Ok(Some(d)) if d == i128::from(i) => {}
                Ok(Some(_)) | Err(_) => return None,
            }
            *payload = match adt.fields.get(variant.fields.range())? {
                [] => crate::front2::poly_canon::WitnessEnumPayload::Empty,
                [field] => match adt.types.node(field.ty).ok()? {
                    PNode::Param(p) => crate::front2::poly_canon::WitnessEnumPayload::Parameter(p),
                    PNode::Tuple(List::EMPTY) => crate::front2::poly_canon::WitnessEnumPayload::Empty,
                    PNode::Adt(k, List::EMPTY) if self.witness_trivial_zst(k) => {
                        crate::front2::poly_canon::WitnessEnumPayload::Empty
                    }
                    PNode::Int(_) | PNode::Uint(_) | PNode::Bool | PNode::Char | PNode::Float(_) => {
                        crate::front2::poly_canon::WitnessEnumPayload::Concrete
                    }
                    PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
                    | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
                    | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                    | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
                    | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => return None,
                },
                [_, _, ..] => return None,
            };
        }
        Some(payloads)
    }
    fn witness_constructor(&self, item: ItemKey) -> bool {
        self.program.ctor_of(item).is_some_and(|(key, _)| self.witness_enum(key).is_some())
    }
    fn witness_builtin(&self, item: ItemKey) -> Option<blaze_build::WitnessBuiltin> {
        super::witness_builtin(self.program, item)
    }
    fn intrinsic_which(&self, item: ItemKey) -> Option<blaze_build::intrinsics::Which> {
        intrinsic_which(self.program, item)
    }
    fn is_trait_method(&self, item: ItemKey) -> bool {
        self.program.trait_of_method(item).is_some()
    }
    fn trait_of_method(&self, item: ItemKey) -> Option<ItemKey> {
        self.program.trait_of_method(item)
    }
    fn object_trait(&self, trait_: ItemKey) -> Option<blaze_build::vtable::ObjectTrait<'_>> {
        self.program.object_trait(trait_)
    }
    fn trait_method_direct_witness_ok(&self, item: ItemKey) -> bool {
        let Some(row) = self.program.fn_index(item) else {
            return false;
        };
        let Some(f) = self.program.function(row) else { return false };
        let Some(sig) = self.program.sig(row) else { return false };
        f.abi == blaze_build::Abi::Rust
            && !sig.c_variadic
            && sig.using_params.is_empty()
            && self.program.track_caller(item) != Some(true)
    }
}

fn prepare_witness_trampoline_plan<'f, P: FrontEnd>(
    program: &mut P,
    core: &mut MakerCore,
    i: usize,
    tabled: ItemKey,
    instance: Instance,
    fn_alloc: Alloc<'f>,
) -> Result<Option<WitnessTrampolinePlan>, RunError> {
    if instance.item != tabled || instance.args == List::EMPTY {
        return Ok(None);
    }
    if core.work.read_plant != ReadPlant::None {
        return Ok(None);
    }
    let (abi, tracked) = {
        let f = program.function(i).ok_or_else(|| missing_row(i))?;
        if f.body.is_none()
            || program.item_text(i).is_none()
            || !matches!(f.kind, FnKind::Free | FnKind::Impl(_))
            || program.has_inline_for(i)
            || Some(tabled) == program.fn_lang(FnLang::DropInPlace)
            || program.ctor_of(tabled).is_some()
            || program.intrinsic(tabled).is_some()
        {
            return Ok(None);
        }
        (f.abi, program.track_caller(tabled) == Some(true))
    };

    // Pre-ensure `ObjectTrait` tables for every trait whose method is called inside `i`'s body
    // (head-only D194 ask, zero extra body checks), so `analyze_witness_plan` can verify slots
    // even when the program never constructed `dyn Trait`.
    let mut traits_to_load = Covariant::new(CapVec::new(), fn_alloc);
    let mut seen_traits = guard(CapSet::new(), fn_alloc);
    if let (Some((body, _)), Some(done)) = (
        program.function(i).ok_or_else(|| missing_row(i))?.body,
        core.checked.as_slice().get(i).and_then(Option::as_ref),
    ) {
        let view = body.view(program.body_types(i));
        let checked_tys = done.types.view();
        for &callee in done.callees.column::<1>() {
            if let Some(tr) = program.trait_of_method(callee) {
                if program.object_trait(tr).is_none() && (with alloc = fn_alloc { seen_traits.0.insert(tr) }) {
                    with alloc = fn_alloc { traits_to_load.push(tr); }
                }
            }
        }
        for &expr in view.exprs.iter() {
            let blaze_typeck::Expr::Call { callee, .. } = expr else { continue };
            let Some(&ty) = done.expr_ty.get(callee.ix()) else { continue };
            let Ok(PNode::FnDef(k, _)) = checked_tys.node(ty) else { continue };
            let Some(tr) = program.trait_of_method(k) else { continue };
            if program.object_trait(tr).is_none() && (with alloc = fn_alloc { seen_traits.0.insert(tr) }) {
                with alloc = fn_alloc { traits_to_load.push(tr); }
            }
        }
    }
    for &tr in traits_to_load.iter() {
        let _ = program.object_table(tr)?;
    }

    let lang = LangFacts::load(&*program)?;
    let LangFacts { phantom_data, manually_drop, own_box } = lang;
    let drop_trait = poly_drop_trait(&*program)?;
    let mut adt_keys = Covariant::new(CapVec::new(), fn_alloc);
    {
        let sig = program.sig(i).ok_or_else(|| missing_row(i))?;
        let mut seen = guard(CapSet::new(), fn_alloc);
        let mut collect = |node| {
            with alloc = fn_alloc { lang.collect_witness_adt(node, &mut adt_keys, &mut seen.0); }
        };
        walk_ty_roots(sig.types, sig.inputs, &[], fn_alloc, &mut collect);
        walk_ty_roots(sig.types, &[sig.output], &[], fn_alloc, &mut collect);
        if let Some(done) = core.checked.as_slice().get(i).and_then(Option::as_ref) {
            let exec = published_exec(&*program, i, done)?;
            let mut roots = guard(CapVec::new(), fn_alloc);
            let mut lists = guard(CapVec::new(), fn_alloc);
            with alloc = fn_alloc { collect_checked_ty_roots(&exec, &mut roots.0, &mut lists.0); }
            walk_ty_roots(done.types.view(), roots.0.as_slice(), lists.0.as_slice(), fn_alloc, collect);
        }
    }
    let cache = &core.work.query_cache;
    // Unlike callee resolution, witness planning runs outside the Phase 2 retry loop.
    // A cold worker may still need a field ADT or its Drop impl before analysis.
    let mut asked = AskProgress::new_in(fn_alloc);
    for &k in adt_keys.iter() {
        loop {
            let facts = program.function(i).ok_or_else(|| missing_row(i))?;
            let summary = cached_witness_free_adt_summary(
                &*program, cache, i, k, &lang, drop_trait, fn_alloc, &|| facts.named(),
            );
            match summary {
                Ok(()) => break,
                Err(error) if asks_again(&error) && asked.allow(&error) && program.make_asked(i)? => continue,
                Err(error) => return Err(error),
            }
        }
    }
    let adts = with alloc = fn_alloc {
        let mut entries = guard(CapMap::with_capacity(adt_keys.len()), fn_alloc);
        let c = cache.borrow();
        for &k in adt_keys.iter() {
            let Some(entry) = c.adt_param_use.get().0.get(&k) else { continue };
            // An owned wrapper's glue can reach another generic ADT's destructor even though
            // the enclosing wrapper has no Drop impl of its own. Borrowing the wrapper remains
            // eligible because walk_drop_ty does not follow borrowed storage.
            let has_drop = entry.has_drop_impl || entry.adt_deps.as_slice().iter().any(|dep| {
                c.drop_impl.get().0.get(dep).map_or(drop_trait.is_some(), Option::is_some)
            });
            let uses = Covariant::new(CapVec::from_slice(entry.uses.as_slice()), fn_alloc);
            entries.0.insert(k, (uses, has_drop));
        }
        entries
    };

    let plan = {
        let Some((body, _)) = program.function(i).ok_or_else(|| missing_row(i))?.body else {
            return Ok(None);
        };
        let Some(done) = core.checked.as_slice().get(i).and_then(Option::as_ref) else {
            return Ok(None);
        };
        let sig = program.sig(i).ok_or_else(|| missing_row(i))?;
        let view = body.view(program.body_types(i));
        let wfacts = WitnessFacts {
            program: &*program, row: i, alloc: fn_alloc, phantom_data, manually_drop, own_box,
            non_null: program.lang_named("non_null"), drop_trait, adts: &adts.0,
        };
        match analyze_witness_plan(
            tabled,
            &sig,
            abi,
            tracked,
            &view,
            done,
            program.has_inline_for(i),
            &wfacts,
            fn_alloc,
        ) {
            Ok(Some(plan)) => plan,
            Ok(None) | Err(_) => return Ok(None),
        }
    };

    let raw_args = match core.work.ground.view().list(instance.args) {
        Ok(list) => with alloc = fn_alloc { Covariant::new(CapVec::from_slice(list), fn_alloc) },
        Err(_) => return Ok(None),
    };
    if raw_args.len() != plan.levels.len() {
        return Ok(None);
    }

    // Verify each witness parameter's concrete argument:
    // - `WitnessRef`: thin pointee (`Tail::Sized` or `PNode::Foreign`).
    // - `WitnessByVal`: sized, inhabited (`!shape.uninhabited`), pure Rust ABI (`layout.is_some()`).
    // Unsized DSTs and uninhabited types (`!`) stay strictly concrete.
    let mut active_witness = with alloc = fn_alloc {
        Covariant::new(CapVec::from_elem(None, raw_args.len()), fn_alloc)
    };
    let mut witness_enum_sibling_ok = true;
    core.with_bodies(tabled, fn_alloc, |bodies, work| -> Result<(), RunError> {
        work.ref_reads.clear();
        let asking = Asking::new(&*program, i, &work.langs, bodies, &work.query_cache, &work.ref_reads);
        let world = asking.world();
        let mut layouts: Layouts<Alloc<'f>> = super::native_layouts(work.isa, fn_alloc);
        let facts = program.function(i).ok_or_else(|| missing_row(i))?;
        let fn_name = || facts.named();
        for ((&ty, &lvl), active) in raw_args.iter().zip(plan.levels.iter()).zip(active_witness.as_mut_slice().iter_mut()) {
            let need = match lvl {
                CanonLevel::WitnessRef => CanonLevel::OpaquePtr,
                CanonLevel::WitnessByVal => CanonLevel::LayoutOnly,
                CanonLevel::Unused | CanonLevel::OpaquePtr | CanonLevel::LayoutOnly | CanonLevel::Concrete => continue,
            };
            if let Ok(info) = poly_arg_info(
                ty, (need, false), &*program, &world, &mut work.ground, &mut layouts, fn_alloc, &fn_name,
            ) {
                if info.kind == ParamKind::Type
                    && info.thin_pointee
                    && (lvl == CanonLevel::WitnessRef || info.layout.is_some_and(|shape| !shape.uninhabited))
                {
                    *active = Some(lvl);
                }
            }
        }
        // Verify every witness enum that holds an active `WitnessByVal` parameter has only
        // sized, inhabited concrete sibling payloads (matching `layout_witness_enum`'s
        // invariant so enums like `ControlFlow<B, !>` / `Result<Infallible, E>` in
        // `FromResidual` cleanly monomorphize instead of refusing in LIR lowering).
        if active_witness.iter().any(|a| matches!(a, Some(CanonLevel::WitnessByVal))) {
            let wfacts = WitnessFacts {
                program: &*program, row: i, alloc: fn_alloc, phantom_data, manually_drop, own_box,
                non_null: program.lang_named("non_null"), drop_trait, adts: &adts.0,
            };
            let mut check_witness_enums = |tys: blaze_typeck::PTys<'_>, roots: &[PTy], lists: &[List]| -> bool {
                let mut bad_enum = false;
                walk_ty_roots(tys, roots, lists, fn_alloc, |node| {
                    if bad_enum {
                        return;
                    }
                    let PNode::Adt(k, l) = node else { return };
                    let Some(payloads) = crate::front2::poly_canon::AnalysisFacts::witness_enum(&wfacts, k) else {
                        return;
                    };
                    let Ok(args) = tys.list(l) else {
                        bad_enum = true;
                        return;
                    };
                    let has_byval = payloads.iter().any(|&p| {
                        let crate::front2::poly_canon::WitnessEnumPayload::Parameter(idx) = p else {
                            return false;
                        };
                        args.get(blaze_own::blaze_int::idx(idx)).is_some_and(|&arg| {
                            matches!(tys.node(arg), Ok(PNode::Param(gp)) if active_witness.as_slice().get(blaze_own::blaze_int::idx(gp)).copied().flatten() == Some(CanonLevel::WitnessByVal))
                        })
                    });
                    if !has_byval {
                        return;
                    }
                    for &p in payloads.iter() {
                        let crate::front2::poly_canon::WitnessEnumPayload::Parameter(idx) = p else {
                            continue;
                        };
                        let Some(&arg) = args.get(blaze_own::blaze_int::idx(idx)) else {
                            bad_enum = true;
                            return;
                        };
                        if matches!(tys.node(arg), Ok(PNode::Param(gp)) if active_witness.as_slice().get(blaze_own::blaze_int::idx(gp)).copied().flatten() == Some(CanonLevel::WitnessByVal)) {
                            continue;
                        }
                        let Ok(concrete) = blaze_build::instance::ground(
                            tys,
                            arg,
                            raw_args.as_slice(),
                            &mut work.ground,
                            fn_alloc,
                            world.facts(),
                        ) else {
                            bad_enum = true;
                            return;
                        };
                        let mut lcx = blaze_build::layout::LayoutCx {
                            ground: &mut work.ground,
                            facts: world.facts(),
                            scratch: fn_alloc,
                        };
                        let Ok(lid) = layouts.of(concrete, &mut lcx) else {
                            bad_enum = true;
                            return;
                        };
                        let l = layouts.get(lid);
                        if l.tail != blaze_build::layout::Tail::Sized || l.uninhabited {
                            bad_enum = true;
                            return;
                        }
                    }
                });
                !bad_enum
            };
            let sig = program.sig(i).ok_or_else(|| missing_row(i))?;
            witness_enum_sibling_ok = check_witness_enums(sig.types, sig.inputs, &[]);
            if witness_enum_sibling_ok {
                witness_enum_sibling_ok = check_witness_enums(sig.types, &[sig.output], &[]);
            }
            if witness_enum_sibling_ok {
                let Some(done) = bodies.checked.get(i).and_then(Option::as_ref) else {
                    return Err(RunError::OneBody { key: tabled, why: "a witness plan lost its checked body" });
                };
                let exec = published_exec(&*program, i, done)?;
                let mut roots = guard(CapVec::new(), fn_alloc);
                let mut lists = guard(CapVec::new(), fn_alloc);
                with alloc = fn_alloc { collect_checked_ty_roots(&exec, &mut roots.0, &mut lists.0); }
                witness_enum_sibling_ok = check_witness_enums(done.types.view(), roots.0.as_slice(), lists.0.as_slice());
            }
        }
        Ok(())
    })??;

    if !witness_enum_sibling_ok
        || active_witness.iter().zip(plan.levels.iter()).any(|(active, level)| {
            matches!(level, CanonLevel::WitnessRef | CanonLevel::WitnessByVal) && active.is_none()
        })
    {
        return Ok(None);
    }

    let Ok(opaque_thin) = core.work.ground.intern(PNode::Foreign(OPAQUE_THIN_FOREIGN_KEY)) else {
        return Ok(None);
    };
    let mut erased_args = with alloc = fn_alloc {
        Covariant::new(CapVec::with_capacity(raw_args.len()), fn_alloc)
    };
    for (idx, (&ty, &active)) in raw_args.iter().zip(active_witness.iter()).enumerate() {
        let erased_ty = match active {
            Some(CanonLevel::WitnessRef) => opaque_thin,
            Some(CanonLevel::WitnessByVal) => {
                let Ok(index) = u32::try_from(idx) else { return Ok(None) };
                let key = blaze_build::vtable::witness_byval_foreign_key(index);
                match core.work.ground.intern(PNode::Foreign(key)) {
                    Ok(t) => t,
                    Err(_) => return Ok(None),
                }
            }
            None | Some(CanonLevel::Unused | CanonLevel::OpaquePtr | CanonLevel::LayoutOnly | CanonLevel::Concrete) => ty,
        };
        with alloc = fn_alloc { erased_args.push(erased_ty); }
    }
    let Ok(erased_list) = core.work.ground.intern_list(erased_args.as_slice()) else {
        return Ok(None);
    };

    let checked_tys = match core.checked.as_slice().get(i).and_then(Option::as_ref) {
        Some(done) => done.types.view(),
        None => return Ok(None),
    };
    let mut poly_bounds = with alloc = fn_alloc {
        Covariant::new(CapVec::with_capacity(plan.bounds.len()), fn_alloc)
    };
    let mut vtable_refs = [VtableRef { concrete: PTy(0), principal: ItemKey(0), args: List::EMPTY, slot_mask: None }; MAX_WITNESS_BOUNDS];
    let mut table_count: usize = 0;

    for &b in plan.bounds.iter() {
        let Ok(param_index) = usize::try_from(b.param_index) else { return Ok(None) };
        if active_witness.as_slice().get(param_index).copied().flatten().is_none() {
            continue;
        }
        let Some(slot) = vtable_refs.get_mut(table_count) else { return Ok(None) };
        let b_slice = plan.bound_args(b);
        let grounded_args = if b_slice.is_empty() {
            List::EMPTY
        } else {
            let mut copied = with alloc = fn_alloc {
                Covariant::new(CapVec::with_capacity(b_slice.len()), fn_alloc)
            };
            for &arg_ty in b_slice {
                match core.work.ground.copy_from(checked_tys, arg_ty, None) {
                    Ok(g) => with alloc = fn_alloc { copied.push(g); },
                    Err(_) => return Ok(None),
                }
            }
            match core.work.ground.intern_list(copied.as_slice()) {
                Ok(l) => l,
                Err(_) => return Ok(None),
            }
        };
        let bound = PolyWitnessBound {
            param_index: b.param_index,
            principal: b.trait_,
            args: grounded_args,
        };
        let Ok(vref) = blaze_build::vtable::PolyWitness::vtable_ref_for(bound, Some(b.slot_mask), raw_args.as_slice()) else {
            return Ok(None);
        };
        with alloc = fn_alloc { poly_bounds.push(bound); }
        *slot = vref;
        table_count += 1;
    }
    let Ok(table_count) = u8::try_from(table_count) else { return Ok(None) };
    if table_count == 0 {
        return Ok(None);
    }

    let Ok(witness_target) = blaze_build::witness_body_instance(
        tabled,
        erased_list,
        poly_bounds.as_slice(),
        &mut core.work.ground,
    ) else {
        return Ok(None);
    };
    let poly_digest = cached_poly_body_text_digest(program, &core.work.query_cache, tabled, i, fn_alloc)
        .map_err(|error| with_name(program, i, |function| RunError::Poly { function, error }))?;

    Ok(Some(WitnessTrampolinePlan {
        witness_target,
        tables: vtable_refs,
        table_count,
        poly_digest,
    }))
}

/// Sink classification for [`prepare_poly_instance_reuse`].
#[derive(Clone, Copy)]
enum PolySink {
    /// `BuildSink::Entry` cache variant (`0` = no LIR capture, `1` = `EmitMode::Full`,
    /// `2` = `EmitMode::LirOnly`), backed by [`Work::poly_entries`].
    Entry(u8, Option<blaze_tier::Machine>),
    /// `BuildSink::Lir` (Tier-1 opt `LowerAndOptimize` / whole-program LTO): applies the
    /// exact same LIR-signature-invariant `rep_instance` canonicalization as `Entry`,
    /// without reading or writing [`Work::poly_entries`].
    Lir,
}

/// Decision made by [`prepare_poly_instance_reuse`] before lowering one generic instance.
enum PolyReusePlan<'f> {
    /// Not eligible or stayed concrete: lower & emit the original `instance` directly.
    Direct { count_unique: bool },
    /// Canonical layout-erased entry already cached: serve without
    /// re-lowering MIR -> LIR -> machine code, merging this instance's own `extra_reads`.
    Hit {
        entry: PolyCodeHit,
        extra_reads: crate::code_records::reads::ReadList<'f>,
    },
    /// First build for this canonical layout-erased key: build `rep_instance` once, cache its
    /// entry under `cache_key`, and merge `extra_reads` into its trailing read list.
    MissAndCache {
        cache_key: PolyEntryKey,
        shape: blaze_build::shape_mono::CanonicalShapeId,
        shared_keys: Option<(SharedPolyCodeKey, CodeKey)>,
        rep_instance: Instance,
        extra_reads: crate::code_records::reads::ReadList<'f>,
    },
    /// `BuildSink::Lir` build for a canonicalizable instance: lower `rep_instance` directly so
    /// the emitted LIR declares the exact same canonical callee symbols as `BuildSink::Entry`.
    CanonicalLir {
        rep_instance: Instance,
        shape: usize,
    },
}

enum PolyCodeHit {
    Local(PolyEntryKey),
    Shared(std::sync::Arc<SharedPolyCodeEntry, blaze_own::SharedAlloc<'static>>),
}

/// Apply the same signature exclusions before rewriting a call and before
/// building a representative for the requested nominal entry.
fn quotient_signature<P: FrontEnd>(program: &P, row: usize) -> bool {
    let Some(f) = program.function(row) else { return false };
    let Some(sig) = program.sig(row) else { return false };
    f.abi == blaze_build::Abi::Rust && f.export.is_none() && !sig.c_variadic
        && !sig.tracks_caller() && program.track_caller(f.key) != Some(true)
        && sig.using_params.is_empty() && sig.legacy_const_generics.is_empty()
}

/// Checks the canonical layout-erased code record cache ([`Work::poly_entries`]) for `(tabled,
/// instance)` BEFORE lowering/building/emitting an identical-layout generic instantiation.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "Reuse planning needs the worker context and the exact instance and sink")]
fn prepare_poly_instance_reuse<'f, P: FrontEnd, T: Typing<P>>(
    program: &mut P,
    typing: &mut T,
    core: &mut MakerCore,
    checks: &mut CheckCount,
    i: usize,
    tabled: ItemKey,
    instance: Instance,
    (poly_sink, opt_tier): (PolySink, OptTier),
    fn_alloc: Alloc<'f>,
) -> Result<PolyReusePlan<'f>, RunError> {
    if !opt_tier.allows_layout_dedup() {
        return Ok(PolyReusePlan::Direct { count_unique: true });
    }
    if instance.item != tabled || instance.args == List::EMPTY {
        return Ok(PolyReusePlan::Direct { count_unique: false });
    }
    if core.work.read_plant != ReadPlant::None {
        return Ok(PolyReusePlan::Direct { count_unique: true });
    }
    {
        let f = program.function(i).ok_or_else(|| missing_row(i))?;
        if f.body.is_none()
            || program.item_text(i).is_none()
            // Trait method bodies may dispatch another trait method on `Self` (for example
            // `ExactSizeIterator::len` calls `Iterator::size_hint(self)`).  A layout-erased
            // instance would make that receiver non-ground and leave impl selection undecided.
            || program.trait_of_method(tabled).is_some()
            || !matches!(f.kind, FnKind::Free | FnKind::Impl(_))
            || !quotient_signature(program, i)
            || program.has_inline_for(i)
            || Some(tabled) == program.fn_lang(FnLang::DropInPlace)
            || program.ctor_of(tabled).is_some()
            || program.intrinsic(tabled).is_some()
        {
            return Ok(PolyReusePlan::Direct { count_unique: true });
        }
    }

    compute_poly_summary_checked_local(program, core, tabled, i, fn_alloc)?;

    let (usage, deps, adt_deps) = {
        let Some(cached) = core.work.poly_cache.get().0.get(&tabled) else {
            return Ok(PolyReusePlan::Direct { count_unique: true });
        };
        if !cached.analyzed || !cached.can_canon {
            return Ok(PolyReusePlan::Direct { count_unique: true });
        }
        // Both sinks must pass the same substitution and calling convention checks.
        with alloc = fn_alloc {
            (
                Covariant::new(CapVec::from_slice(cached.usage.as_slice()), fn_alloc),
                Covariant::new(CapVec::from_slice(cached.deps.as_slice()), fn_alloc),
                Covariant::new(CapVec::from_slice(cached.adt_deps.as_slice()), fn_alloc),
            )
        }
    };

    let args = core.work.ground.view().list(instance.args).map_err(|_| with_name(program, i, |function| RunError::Poly {
        function,
        error: crate::front2::poly_canon::PolyError::TyList(instance.args),
    }))?;
    let raw_args = with alloc = fn_alloc { Covariant::new(CapVec::from_slice(args), fn_alloc) };
    if raw_args.len() != usage.len() {
        return Ok(PolyReusePlan::Direct { count_unique: true });
    }

    for &dep in deps.iter() {
        if program.fn_index(dep).is_none() && program.head_row(dep)?.is_none() {
            // A missing dependency cannot contribute its body digest to the read list.
            return Ok(PolyReusePlan::Direct { count_unique: true });
        }
    }

    let mut ask_progress = AskProgress::new_in(fn_alloc);
    let (canon_inst, extra_reads) = loop {
        core.work.ref_reads.clear();
        let mut layouts: Layouts<Alloc<'f>> = super::native_layouts(core.work.isa, fn_alloc);
        let round: Result<_, RunError> = core.with_bodies(tabled, fn_alloc, |bodies, work| {
            let asking = Asking::new(&*program, i, &work.langs, bodies, &work.query_cache, &work.ref_reads);
            let world = asking.world();
            let facts = program.function(i).ok_or_else(|| missing_row(i))?;
            let fn_name = || facts.named();
            let (infos, aggregate) = poly_arg_infos(
                (raw_args.as_slice(), usage.as_slice()), &*program, &world, &mut work.ground, &mut layouts, fn_alloc, &fn_name,
            )?;

            // Only pay for dependencies after the LIR signature invariant holds.
            let decision = checked_quotient(tabled, (infos.as_slice(), aggregate), usage.as_slice(), &mut work.ground, fn_alloc, opt_tier)
                .map_err(|error| RunError::Poly { function: fn_name(), error })?;
            let Some(canonical) = decision else { return Ok(None) };
            let body_reads = record_poly_bodies(&asking, deps.as_slice(), fn_alloc, &fn_name);
            // Probe the ADTs even when a body is missing. A missing ADT takes retry priority.
            record_poly_adts(&*program, &world, &mut work.ground, adt_deps.as_slice(), PolyRead::Checked, &fn_name)?;
            Ok(body_reads?.then_some(canonical))
        })?;

        let canon_inst = match round {
            Ok(Some(canonical)) => canonical,
            Ok(None) => return Ok(PolyReusePlan::Direct { count_unique: true }),
            Err(err @ RunError::Poly { .. }) | Err(err @ RunError::Build { error: BuildError::Malformed { .. }, .. }) => {
                return Err(err);
            }
            Err(err) => {
                let pending = unchecked_owner_of(&err)
                    .filter(|&(opaque, owner)| owner_needs_check(&*program, core, opaque, owner));
                if let Some((opaque, owner)) = pending {
                    if let Some(o) = opaque {
                        if program.opaque_head(o)? {
                            if let Some(Ok(definer)) = program.opaque_definer(o) {
                                core.ensure(program, typing, definer, checks, fn_alloc)?;
                                continue;
                            }
                        }
                    }
                    if opaque != Some(owner) {
                        core.ensure(program, typing, owner, checks, fn_alloc)?;
                        continue;
                    }
                }
                if asks_again(&err) && ask_progress.allow(&err) && program.make_asked(i)? {
                    continue;
                }
                return Ok(PolyReusePlan::Direct { count_unique: true });
            }
        };
        let extra_reads = core.work.ref_reads.seal(&mut core.work.ground, fn_alloc)
            .map_err(|error| with_name(program, i, |function| RunError::CodeRecord { function, error: CodeRecordError::Reads(error) }))?;
        break (canon_inst, extra_reads);
    };

    let (args, shape_key) = canon_inst;
    let rep_instance = Instance { item: tabled, args };
    let Some(key) = session::CompileSession::quotient(tabled, core.work.isa, args, shape_key) else {
        return Ok(PolyReusePlan::Direct { count_unique: true });
    };
    match poly_sink {
        PolySink::Lir => {
            let shape = core.work.shapes.get_mut(3).ok_or(RunError::OneBody {
                key: tabled, why: "missing LIR shape table",
            })?.push(Ok(key)).0;
            Ok(PolyReusePlan::CanonicalLir { rep_instance, shape })
        }
        PolySink::Entry(variant, capture) => {
            let cache_key = PolyEntryKey { variant, capture, item: tabled, shape_key, opt_tier };
            let shape = core.work.shapes.get_mut(usize::from(variant)).ok_or(RunError::OneBody {
                key: tabled, why: "entry variant past the shape tables",
            })?.push(Ok(key));
            if core.work.poly_entries.get().0.get(&cache_key).is_some_and(|entry| entry.shape == shape) {
                return Ok(PolyReusePlan::Hit { entry: PolyCodeHit::Local(cache_key), extra_reads });
            }
            let inputs = program.shared_front().zip(core.work.builder_meta).and_then(|(shared, builder)| {
                let check_digest = core.work.checked_body_digest.or_else(|| {
                    core.checked.as_slice().get(i).and_then(Option::as_ref)
                        .and_then(|checked| program.body_reads(i, checked)).map(|reads| reads.0)
                })?;
                Some((shared, builder, check_digest))
            });
            let shared_keys = if let Some((shared, builder, check_digest)) = inputs {
                let Some(text) = cached_poly_body_text_digest(
                    program, &core.work.query_cache, tabled, i, fn_alloc,
                ).map_err(|error| with_name(program, i, |function| RunError::Poly { function, error }))? else {
                    return Ok(PolyReusePlan::MissAndCache { cache_key, shape, shared_keys: None, rep_instance, extra_reads });
                };
                // Older entries could name an address-taken callee by its erased instance.
                let mut body = blaze_ids::Hasher::new("blaze-ladder poly body 3");
                body.id(&text).id(&check_digest);
                if let Some(machine) = capture {
                    session::hash_machine(&mut body, machine, Some(variant));
                }
                // Naming a callee can add a witness context. It depends on the selected
                // BPG3 contexts and profiling mode, which are outside the front-end reads.
                body.update(&[u8::from(shared.profiles_witness_calls())]);
                if !shared.witness_specializations().is_empty() {
                    body.id(&shared.witness_specializations_digest());
                }
                let body_digest = body.finish();
                let code_key = poly_code_key(&PolyKeyParts {
                    item: tabled, shape_key: cache_key.shape_key, opt_tier, body: body_digest, sink_variant: variant,
                }, &builder);
                let shared_key = SharedPolyCodeKey {
                    sink_variant: variant, item: tabled, shape_key: cache_key.shape_key, opt_tier,
                    body_digest, config_digest: code_key.0,
                };
                if let Some(entry) = shared.get_poly_code_entry(&shared_key) {
                    return Ok(PolyReusePlan::Hit { entry: PolyCodeHit::Shared(entry), extra_reads });
                }
                let backing = if variant == 0 {
                    let loaded = shared.load_backing_poly_code(code_key);
                    if let Some(error) = shared.backing_poly_fault() {
                        return Err(with_name(program, i, |function| RunError::CodeRecord { function, error: CodeRecordError::Store(error) }));
                    }
                    loaded
                } else {
                    None
                };
                if let Some(loaded) = backing {
                    let bytes = loaded.bytes;
                    let view = EntryView::read(bytes.as_slice()).map_err(|error| with_name(program, i, |function| RunError::CodeRecord {
                        function, error: CodeRecordError::Entry(error),
                    }))?;
                    let verdict = verify_instance_in(program, typing, core, checks, tabled, Ok(view.reads()), fn_alloc)?;
                    if matches!(verdict, Verdict::Holds) {
                        let invalid_entry = |error| with_name(program, i, |function| RunError::CodeRecord {
                            function, error: CodeRecordError::Entry(error),
                        });
                        let prefix = bytes.len().checked_sub(view.read_trailer_len())
                            .and_then(|end| bytes.as_slice().get(..end))
                            .ok_or_else(|| invalid_entry(EntryError::Truncated { what: "poly read trailer" }))?;
                        let artifact = PolyCanonicalArtifact::Retain {
                            key: code_key,
                            target: loaded.target,
                            bytes: bytes.clone(),
                        };
                        let entry = build_shared_poly_entry(prefix, view.reads(), None, Some(artifact), shared.alloc())
                            .map_err(invalid_entry)?;
                        let entry = std::sync::Arc::new_in(entry, shared.alloc());
                        shared.put_poly_code_handle(shared_key, entry.clone());
                        return Ok(PolyReusePlan::Hit { entry: PolyCodeHit::Shared(entry), extra_reads });
                    }
                }
                Some((shared_key, code_key))
            } else {
                None
            };
            Ok(PolyReusePlan::MissAndCache { cache_key, shape, shared_keys, rep_instance, extra_reads })
        }
    }
}

/// Computes the exact trailing byte length of an encoded `ReadList` trailer (`count: u32` +
/// each `(q_len: u32, q_bytes, answer: [u8; 32])`).
fn read_list_tail_bytes(reads: &crate::code_records::reads::ReadList<'_>) -> Option<usize> {
    let mut total: usize = 4;
    for (q, _) in reads.rows() {
        total = total.checked_add(4)?.checked_add(q.len())?.checked_add(32)?;
    }
    Some(total)
}

type ReadRow<'a> = (Covariant<'a, CapVec<u8>>, ContentId);

fn poly_read_rows<'a>(rows: &'a [ReadRow<'_>]) -> impl ExactSizeIterator<Item = (&'a [u8], ContentId)> {
    rows.iter().map(|(question, answer)| (question.as_slice(), *answer))
}

fn copy_poly_lir(capture: Option<&mut EntryLirCapture<'_>>, lir: Option<&[u8]>) {
    if let (Some(capture), Some(lir)) = (capture, lir) {
        *capture.out = Some(blaze_own::Vec::from_slice_in(lir, capture.shared));
    }
}

fn build_shared_poly_entry<'a>(
    prefix: &[u8],
    rows: impl Iterator<Item = Result<(&'a [u8], ContentId), EntryError>>,
    lir: Option<&[u8]>,
    artifact: Option<PolyCanonicalArtifact>,
    alloc: blaze_own::SharedAlloc<'static>,
) -> Result<SharedPolyCodeEntry, EntryError> {
    let copy = |bytes: &[u8]| -> SharedBytes {
        crate::front2::program::lazy::shared::shared_bytes(bytes, alloc)
    };
    let mut reads = SharedVec::with_capacity_in(rows.size_hint().0.min(reads::READS_CAP), alloc);
    for row in rows {
        let (q, answer) = row?;
        reads.push_in((copy(q), answer));
    }
    Ok(SharedPolyCodeEntry { prefix: copy(prefix), reads, lir: lir.map(copy), artifact })
}

/// Decodes an encoded trailing read-list section into `(question, answer)` rows in `alloc`.
fn decode_read_rows_in<'a>(
    tail: &[u8],
    alloc: Alloc<'a>,
) -> Option<Covariant<'a, CapVec<ReadRow<'a>>>> {
    let count_arr: [u8; 4] = tail.get(0..4)?.try_into().ok()?;
    let count = usize::try_from(u32::from_le_bytes(count_arr)).ok()?;
    let mut at: usize = 4;
    // Each row contains at least the question length and a 32-byte answer.
    if count > reads::READS_CAP || count > tail.len().checked_sub(at)? / 36 {
        return None;
    }
    let mut out = with alloc = alloc { Covariant::new(CapVec::with_capacity(count), alloc) };
    for _ in 0..count {
        let len_end = at.checked_add(4)?;
        let len_arr: [u8; 4] = tail.get(at..len_end)?.try_into().ok()?;
        let q_len = usize::try_from(u32::from_le_bytes(len_arr)).ok()?;
        at = len_end;
        let q_end = at.checked_add(q_len)?;
        let q_bytes = tail.get(at..q_end)?;
        at = q_end;
        let ans_end = at.checked_add(32)?;
        let ans_arr: [u8; 32] = tail.get(at..ans_end)?.try_into().ok()?;
        at = ans_end;
        with alloc = alloc {
            let question = Covariant::new(CapVec::from_slice(q_bytes), alloc);
            out.push((question, ContentId(ans_arr)));
        }
    }
    if at != tail.len() {
        return None;
    }
    Some(out)
}

/// Appends the strictly ascending, deduplicated O(M + N) merge of `canon_reads` and `extra_reads`
/// as an encoded `CodeStore` entry read-list trailer onto `out`.
#[inline(never)]
fn write_merged_read_trailer<'a>(
    canon_reads: impl ExactSizeIterator<Item = (&'a [u8], ContentId)>,
    extra_reads: &'a crate::code_records::reads::ReadList<'_>,
    out: &mut EntryBuffer<'_>,
) -> Result<(), CodeRecordError> using alloc: Alloc<'_> {
    let canon_count = canon_reads.len();
    let mut canon = canon_reads.peekable();
    let mut extra = extra_reads.rows().peekable();
    let capacity = canon_count.saturating_add(extra_reads.len()).min(reads::READS_CAP);
    let mut merged = guard(CapVec::with_capacity(capacity), alloc);
    while let (Some(&(qa, aa)), Some(&(qb, ab))) = (canon.peek(), extra.peek()) {
        match qa.cmp(qb) {
            core::cmp::Ordering::Less => {
                merged.0.push((qa, aa));
                let _ = canon.next();
            }
            core::cmp::Ordering::Greater => {
                merged.0.push((qb, ab));
                let _ = extra.next();
            }
            core::cmp::Ordering::Equal => {
                if aa != ab {
                    let mut ground = PortableTys::new_in(alloc);
                    let (kind, _, item, _) = reads::question(qa, &mut ground, alloc)
                        .map_err(CodeRecordError::Reads)?;
                    return Err(CodeRecordError::Reads(ReadsError::TwoAnswers { kind, item }));
                }
                merged.0.push((qa, aa));
                let _ = canon.next();
                let _ = extra.next();
            }
        }
    }
    merged.0.extend_from_iter(canon.chain(extra));
    if merged.0.len() > reads::READS_CAP {
        return Err(CodeRecordError::Reads(ReadsError::TooMany));
    }
    let count_u32 = u32::try_from(merged.0.len()).map_err(|_| {
        CodeRecordError::Seal(blaze_tier::record::FormError::TooLarge { what: "merged entry read list" })
    })?;
    with alloc = out.get().1 {
        out.extend_from_slice(&count_u32.to_le_bytes());
        for (q, ans) in merged.0.iter() {
            let q_len = u32::try_from(q.len()).map_err(|_| {
                CodeRecordError::Seal(blaze_tier::record::FormError::TooLarge { what: "merged read-list question" })
            })?;
            out.extend_from_slice(&q_len.to_le_bytes());
            out.extend_from_slice(q);
            out.extend_from_slice(&ans.0);
        }
    }
    Ok(())
}

fn record_poly_bodies<P: FrontEnd>(
    asking: &Asking<'_, P>,
    deps: &[ItemKey],
    alloc: Alloc<'_>,
    name: &dyn Fn() -> Named,
) -> Result<bool, RunError> {
    let program = asking.front.front.0;
    for &dep in deps {
        let Some(row) = program.fn_index(dep) else { return Ok(false) };
        let Some(digest) = cached_poly_body_text_digest(program, asking.front.cache, dep, row, alloc)
            .map_err(|error| RunError::Poly { function: name(), error })? else { return Ok(false) };
        asking.log.ask_poly_body_text(dep, Some(digest));
    }
    Ok(true)
}

enum PolyRead {
    WitnessFree,
    Checked,
}

fn record_poly_adts<P: FrontEnd>(
    program: &P,
    world: &Recorded<'_, '_>,
    ground: &mut PortableTys<'static>,
    deps: &[ItemKey],
    purpose: PolyRead,
    name: &dyn Fn() -> Named,
) -> Result<(), RunError> {
    let has_drop_trait = !matches!(purpose, PolyRead::WitnessFree) && program.drop_trait().is_some();
    for &key in deps {
        let Some(adt) = LayoutFacts::adt(world, key) else {
            return Err(RunError::NoAdt { function: name(), adt: key, path: program.item_named(key) });
        };
        // Generic ADTs need concrete arguments. Their well-typed reads come from
        // poly_arg_info. An empty list would record an unstable DropImpl answer.
        if !has_drop_trait || adt.generics != 0 {
            continue;
        }
        let result = ground.intern(PNode::Adt(key, List::EMPTY))
            .map_err(|_| BuildError::Malformed { what: "the ground table is full" })
            .and_then(|ty| world.drop_impl(ty, ground));
        if let Err(error) = result {
            return Err(RunError::Build { function: name(), error, range: None });
        }
    }
    Ok(())
}

/// The usage lattice proves which substitutions are unobservable. A register
/// class alone does not prove that the chosen ground type is such a substitution.
/// Require this check at *both* the call edge and the entry, before either can
/// discard the original type. Concrete positions include typed const values.
fn checked_quotient(
    item: ItemKey, (infos, aggregate): (&[ArgInfo], Option<List>), usage: &[ParamUse], ground: &mut PortableTys<'_>,
    alloc: Alloc<'_>, tier: OptTier,
) -> Result<Option<(List, PolyShapeKey)>, crate::front2::poly_canon::PolyError> {
    use crate::front2::poly_canon::{CanonTy, PolyError};
    if infos.len() != usage.len() {
        return Err(PolyError::ArgCountMismatch { expected: usage.len(), got: infos.len() });
    }
    if infos.len() > 64 || !tier.allows_layout_dedup() {
        return Ok(None);
    }
    // The front-end materializer always keeps ParamKind::Const concrete,
    // even at Unused. Discharge only the const-use bit, and only for a
    // resolved, typed value. Reflection and dispatch vetoes remain intact.
    let mut adjusted = None;
    for (index, (info, u)) in infos.iter().zip(usage).enumerate() {
        let node = ground.view().node(info.ty).map_err(|_| PolyError::Ty(info.ty))?;
        if matches!(node, PNode::Opaque(..) | PNode::Alias { .. } | PNode::Infer | PNode::Error
            | PNode::ConstParam(_) | PNode::Param(_) | PNode::Future(..) | PNode::Coroutine { .. })
        {
            return Ok(None);
        }
        if (info.kind == ParamKind::Const) != matches!(node, PNode::ConstValue { .. }) {
            return Ok(None);
        }
        if u.contains(ParamUse::CONST_PARAM) {
            if info.kind != ParamKind::Const {
                return Ok(None);
            }
            let flags = adjusted.get_or_insert_with(|| OwnedVec::from_slice_in(usage, alloc));
            *flags.get_mut(index).ok_or(PolyError::ArgCountMismatch { expected: usage.len(), got: index })? =
                ParamUse::from_bits(u.bits() & !ParamUse::CONST_PARAM.bits());
        }
    }
    let usage = adjusted.as_ref().map(|flags| flags.as_slice()).unwrap_or(usage);
    if let Some(list) = aggregate {
        let types = ground.view();
        let reps = types.list(list).map_err(|_| PolyError::TyList(list))?;
        if reps.len() != infos.len() || usage.iter().any(|u| {
            u.intersects(ParamUse::CONCRETE_MASK | ParamUse::WITNESS_REF)
        }) {
            return Ok(None);
        }
        let mut classes = OwnedVec::with_capacity_in(reps.len(), alloc);
        for ((info, u), &rep) in infos.iter().zip(usage).zip(reps) {
            if rep != info.ty && (info.kind != ParamKind::Type || !u.is_layout_only()
                || u.contains(ParamUse::COMPOUND_EMBED) || info.needs_drop)
            {
                return Ok(None);
            }
            classes.push_in(CanonTy::Concrete(rep));
        }
        let key = PolyShapeKey::from_canon(&classes, types, alloc)?;
        return Ok(Some((list, key)));
    }
    let PolyDedupDecision::Deduplicate { canonical, .. } =
        evaluate_poly_dedup(item, infos, usage, ground, alloc, tier)?
    else {
        return Ok(None);
    };
    let types = ground.view();
    let reps = types.list(canonical.rep_list).map_err(|_| PolyError::TyList(canonical.rep_list))?;
    for ((info, class), &rep) in infos.iter().zip(canonical.canon.iter()).zip(reps) {
        if rep == info.ty {
            continue;
        }
        match class {
            CanonTy::Unused | CanonTy::OpaqueThin => {}
            CanonTy::Concrete(_) => return Ok(None),
            CanonTy::Layout(layout) => {
                // No byte-array substitution for aggregates. It loses field
                // offsets, tag encoding and the actual Rust return pass. A
                // transparent data pointer has a separate proof in poly_arg_infos.
                let node = types.node(info.ty).map_err(|_| PolyError::Ty(info.ty))?;
                let unsigned_word = matches!(node, PNode::Uint(blaze_typeck::UintTy::Usize))
                    && matches!(types.node(rep), Ok(PNode::Uint(blaze_typeck::UintTy::U64)));
                if unsigned_word {
                    continue;
                }
                // A layout-class representative must preserve the pointer kind
                // and mutability. Never discard nested consts or signatures.
                let repr = types.node(rep).map_err(|_| PolyError::Ty(rep))?;
                let inner = if let (PNode::Ptr(m, t), PNode::Ptr(n, _))
                    | (PNode::Ref(m, t), PNode::Ref(n, _)) = (node, repr)
                {
                    if m != n {
                        return Ok(None);
                    }
                    types.node(t).map_err(|_| PolyError::Ty(t))?
                } else {
                    return Ok(None);
                };
                if !layout.is_thin_pointer() || !blaze_build::shape_mono::erasable_pointee(inner) {
                    return Ok(None);
                }
            }
        }
    }
    Ok(Some((canonical.rep_list, canonical.shape_key)))
}

fn poly_arg_infos<'f, P: FrontEnd>(
    (args, usage): (&[PTy], &[ParamUse]),
    program: &P,
    world: &Recorded<'_, '_>,
    ground: &mut PortableTys<'static>,
    layouts: &mut Layouts<Alloc<'f>>,
    alloc: Alloc<'f>,
    name: &dyn Fn() -> Named,
) -> Result<(Covariant<'f, CapVec<ArgInfo>>, Option<List>), RunError> {
    let mut infos = with alloc = alloc { Covariant::new(CapVec::with_capacity(args.len()), alloc) };
    for (&ty, &u) in args.iter().zip(usage) {
        let wrapper = u.is_layout_only() && matches!(ground.view().node(ty), Ok(PNode::Adt(..) | PNode::Tuple(_)));
        let need = (u.level(), wrapper || u.contains(ParamUse::DROP_GLUE));
        let info = poly_arg_info(ty, need, program, world, ground, layouts, alloc, name)?;
        with alloc = alloc { infos.push(info); }
    }
    // A by-value aggregate with no scalar representative may still have
    // an exact structural one. Refuse unknown usage bits and require the
    // same no-drop proof on both sides of the substitution.
    let allowed = ParamUse::LAYOUT_MASK | ParamUse::COMPOUND_EMBED | ParamUse::OPAQUE_PTR
        | ParamUse::PHANTOM | ParamUse::CONST_PARAM;
    if args.len() > 64 || usage.iter().any(|u| u.bits() & !allowed.bits() != 0) {
        return Ok((infos, None));
    }
    let mut replacements = None;
    for (index, (info, u)) in infos.iter().zip(usage).enumerate() {
        if !u.is_layout_only() || info.needs_drop || u.contains(ParamUse::COMPOUND_EMBED)
            || !matches!(ground.view().node(info.ty), Ok(PNode::Adt(..) | PNode::Tuple(_)))
        {
            continue;
        }
        let mut cx = LayoutCx { ground: &mut *ground, facts: world, scratch: alloc };
        let rep = match blaze_build::shape_mono::AbiClass::aggregate_representative(info.ty, layouts, &mut cx) {
            Ok(Some(rep)) => rep,
            Ok(None) | Err(BuildError::UnsupportedSig { .. }) => continue,
            Err(error) => return Err(RunError::Build { function: name(), error, range: None }),
        };
        if recorded_needs_drop(rep, program, world, ground, alloc, name, DropQuery::GenericArgument)? {
            continue;
        }
        // Keep all other positions exact, including const values and
        // parameters with nontrivial drop glue.
        let reps = replacements.get_or_insert_with(|| OwnedVec::from_slice_in(args, alloc));
        *reps.get_mut(index).ok_or_else(|| RunError::Poly {
            function: name(),
            error: crate::front2::poly_canon::PolyError::ArgCountMismatch { expected: args.len(), got: index },
        })? = rep;
    }
    let aggregate = replacements.map(|reps| ground.intern_list(&reps)).transpose()
        .map_err(|_| RunError::Poly { function: name(), error: crate::front2::poly_canon::PolyError::TableFull })?;
    Ok((infos, aggregate))
}

/// Secondary partition for exact post-lowering comparisons. This alone never authorizes
/// reuse. Only erase a pointer's element after proving its metadata kind syntactically.
/// Keep ADT identity, every const bit, pointer mutability and function signatures.
fn quotient_arguments(name: &[u8], owner: ItemKey, scratch: Alloc<'_>) -> Option<ContentId> {
    if is_synthetic_item_key(owner) || crate::symbols::witness_call_context(name).is_some() {
        return None;
    }
    let mut ground = PortableTys::new_in(scratch);
    let (item, list) = decode_instance(name, &mut ground, scratch).ok()?;
    if item != owner || list == List::EMPTY || list.len > 64 {
        return None;
    }
    // This scratch table contains only the decoded forest. Check nested
    // types before erasing an outer pointer that could hide one.
    if ground.view().nodes().any(|node| matches!(node, PNode::Opaque(..) | PNode::Alias { .. }
        | PNode::Error | PNode::Infer | PNode::Param(_) | PNode::ConstParam(_)
        | PNode::Closure { .. } | PNode::Coroutine { .. } | PNode::Future(..) | PNode::FnDef(..)))
    {
        return None;
    }
    let mut args = OwnedVec::from_slice_in(ground.view().list(list).ok()?, scratch);
    let byte = ground.intern(PNode::Uint(blaze_typeck::UintTy::U8)).ok()?;
    for ty in args.iter_mut() {
        let node = ground.view().node(*ty).ok()?;
        if matches!(node, PNode::Dynamic(_)) {
            return None;
        }
        let (PNode::Ref(m, inner) | PNode::Ptr(m, inner)) = node else { continue };
        let base = ground.view().node(inner).ok()?;
        let thin_leaf = |ty| trivial_thin_pointee(ty) && blaze_build::shape_mono::erasable_pointee(ty);
        let erased = if thin_leaf(base) {
            byte
        } else if let PNode::Slice(elem) = base {
            if !thin_leaf(ground.view().node(elem).ok()?) {
                continue;
            }
            ground.intern(PNode::Slice(byte)).ok()?
        } else {
            continue;
        };
        *ty = ground.intern(if matches!(node, PNode::Ref(..)) {
            PNode::Ref(m, erased)
        } else {
            PNode::Ptr(m, erased)
        }).ok()?;
    }
    let normalized = ground.intern_list(&args).ok()?;
    let mut h = blaze_ids::Hasher::new("blaze-ladder post-lower quotient 1");
    h.update(&owner.0.to_le_bytes());
    Some(blaze_build::instance_key(h.finish(), normalized, ground.view(), scratch).ok()?.0)
}

/// Always thin and destructor-free without a layout or drop-fact query.
fn trivial_thin_pointee(node: PNode) -> bool {
    matches!(
        node,
        PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Never | PNode::Ref(..) | PNode::Ptr(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Foreign(_)
    ) || matches!(node, PNode::Tuple(l) if l == List::EMPTY)
}

/// Computes concrete [`ArgInfo`] through `world`, propagating lazy-load gaps as
/// `asks_again` errors so Phase 2 loads missing facts deterministically before retrying.
fn poly_arg_info<'f, P: FrontEnd>(
    ty: PTy,
    (need_level, observes_drop): (CanonLevel, bool),
    program: &P,
    world: &Recorded<'_, '_>,
    ground: &mut PortableTys<'static>,
    layouts: &mut Layouts<Alloc<'f>>,
    alloc: Alloc<'f>,
    name: &dyn Fn() -> Named,
) -> Result<crate::front2::poly_canon::ArgInfo, RunError> {
    use blaze_build::layout::Refusal;

    let malformed = |what| RunError::Build { function: name(), error: BuildError::Malformed { what }, range: None };
    let refused_sig = |what| RunError::Build { function: name(), error: BuildError::UnsupportedSig { what }, range: None };
    let node = ground.view().node(ty).map_err(|_| malformed("a generic argument past its ground table (make_one.rs `poly_arg_info`)"))?;
    if matches!(node, PNode::ConstValue { .. } | PNode::ConstParam(_)) {
        return Ok(ArgInfo::const_arg(ty));
    }
    // Keep coroutines concrete so canonicalization never depends on ambient coroutine-lay state.
    if matches!(need_level, CanonLevel::Unused | CanonLevel::Concrete) || matches!(node, PNode::Coroutine { .. }) {
        return Ok(ArgInfo { ty, kind: ParamKind::Type, thin_pointee: false, needs_drop: true, layout: None, lir_ptr_scalar: false });
    }
    if matches!(node, PNode::Foreign(_)) {
        return Ok(ArgInfo::foreign(ty));
    }
    if matches!(node, PNode::Str | PNode::Slice(_) | PNode::Dynamic(_)) {
        return Ok(ArgInfo::unsized_ty(ty, !matches!(node, PNode::Str)));
    }
    // `OpaquePtr` only needs `thin_pointee` (`Tail::Sized`). Primitives, references, raw pointers,
    // fn items/pointers, arrays, and `()` are unconditionally `Sized`, so return in O(1) without
    // laying out nested pointee ADTs (e.g. `&BigStruct` in `NonNull::<&BigStruct>::cast`).
    if need_level == CanonLevel::OpaquePtr && (trivial_thin_pointee(node) || matches!(node, PNode::Array(..))) {
        return Ok(ArgInfo { ty, kind: ParamKind::Type, thin_pointee: true, needs_drop: true, layout: None, lir_ptr_scalar: false });
    }

    let layout_id = {
        let mut cx = LayoutCx { ground: &mut *ground, facts: world as &dyn LayoutFacts, scratch: alloc };
        match layouts.of(ty, &mut cx) {
            Ok(id) => id,
            Err(err) => match err.why {
                Refusal::NoAdt(adt) => {
                    return Err(RunError::NoAdt { function: name(), adt, path: program.item_named(adt) });
                }
                Refusal::Missing(m) => {
                    return Err(RunError::Build { function: name(), error: BuildError::MissingRecord { item: m.item }, range: None });
                }
                Refusal::Ground(e) | Refusal::FieldGround { error: e, .. } if build_error_ask_key(&e).is_some() || build_error_unchecked_owner(&e).is_some() => {
                    return Err(RunError::Build { function: name(), error: e, range: None });
                }
                // A closure's or a coroutine's facts not made yet (its owner unchecked): a NEED,
                // the make checks the owner and asks again (`unchecked_owner_of`).
                Refusal::NoClosure { owner, ordinal } => {
                    return Err(RunError::Build { function: name(), error: BuildError::ClosureOwnerUnchecked { owner, ordinal }, range: None });
                }
                Refusal::NoCoroutine { owner, ordinal } => {
                    return Err(RunError::Build { function: name(), error: BuildError::CoroutineOwnerUnchecked { owner, ordinal }, range: None });
                }
                // The documented refusals that are a fact of the type itself, the same on every
                // worker and in every order: an extern-type tail (no size), a form not laid out
                // yet, a grounding the solver refuses (an opaque type). This argument is kept
                // concrete, an analysis RESULT; the callee's own build lays it out if it must. An
                // unsize-tail walk past its fixed budget is the same on every worker too.
                Refusal::NoSize(_)
                | Refusal::Unsupported(_)
                | Refusal::Ground(_)
                | Refusal::FieldGround { .. }
                | Refusal::UnsizeTailsPast { .. } => {
                    return Ok(ArgInfo { ty, kind: ParamKind::Type, thin_pointee: false, needs_drop: true, layout: None, lir_ptr_scalar: false });
                }
                Refusal::Malformed(what) => return Err(malformed(what)),
                Refusal::Recursive => return Err(refused_sig("a generic argument whose type holds itself by value (an infinite size)")),
                Refusal::TooLarge => return Err(refused_sig("a generic argument whose type is past `isize::MAX` bytes")),
            },
        }
    };
    let layout = *layouts.get(layout_id);
    if need_level == CanonLevel::OpaquePtr {
        // `OpaquePtr` only inspects `thin_pointee` (`layout.tail == Tail::Sized`).
        return Ok(ArgInfo::from_layout(ty, &layout, true, ground.view()));
    }
    if !observes_drop {
        return Ok(ArgInfo::from_layout(ty, &layout, false, ground.view()));
    }
    let needs_drop = recorded_needs_drop(ty, program, world, ground, alloc, name, DropQuery::GenericArgument)?;
    Ok(ArgInfo::from_layout(ty, &layout, needs_drop, ground.view()))
}

/// Returns `true` iff ground type `ty` is statically known to satisfy `!needs_drop::<ty>()`,
/// recording every queried `Adt` / `DropImpl` fact in `world`'s `ReadLog` (Rule 21).
///
/// One canonical home (Rule 30) shared by [`vtable_rows`] (mapping all `!needs_drop` vtable
/// drop slots to ONE canonical `drop_glue::<()>` symbol) and [`canonicalize_callee`] (collapsing
/// `drop_glue` / `drop_in_place` calls).
fn is_noop_drop_ty<'f, P: FrontEnd>(
    ty: PTy,
    program: &P,
    world: &Recorded<'_, '_>,
    ground: &mut PortableTys<'static>,
    alloc: Alloc<'f>,
    name: &dyn Fn() -> Named,
) -> Result<bool, RunError> {
    let malformed = |what| RunError::Build { function: name(), error: BuildError::Malformed { what }, range: None };
    let node = ground.view().node(ty).map_err(|_| malformed("a type past its ground table (make_one.rs `is_noop_drop_ty`)"))?;
    if matches!(node, PNode::Str | PNode::OutRef(_)) || trivial_thin_pointee(node) {
        return Ok(true);
    }
    if matches!(node, PNode::Dynamic(_) | PNode::Coroutine { .. }) {
        return Ok(false);
    }
    Ok(!recorded_needs_drop(ty, program, world, ground, alloc, name, DropQuery::Glue)?)
}

enum DropQuery {
    GenericArgument,
    Glue,
}

/// A missing fact must go through the maker's retry path. Treating it as "needs drop"
/// would make the representative depend on which records this worker already loaded.
fn recorded_needs_drop<P: FrontEnd>(
    ty: PTy,
    program: &P,
    world: &Recorded<'_, '_>,
    ground: &mut PortableTys<'static>,
    alloc: Alloc<'_>,
    name: &dyn Fn() -> Named,
    query: DropQuery,
) -> Result<bool, RunError> {
    use blaze_build::drop_facts::NeedsDropError;

    let malformed = |what| RunError::Build { function: name(), error: BuildError::Malformed { what }, range: None };
    let manually_drop = program.lang_item(LangItem::ManuallyDrop).map_err(RunError::Lang)?;
    match blaze_build::drop_facts::needs_drop(
        ty,
        ground,
        world as &dyn LayoutFacts,
        manually_drop,
        &mut |adt_ty, g| world.drop_impl(adt_ty, g),
        alloc,
    ) {
        Ok(needs) => Ok(needs),
        Err(NeedsDropError::NoAdt { adt }) => {
            Err(RunError::NoAdt { function: name(), adt, path: program.item_named(adt) })
        }
        Err(NeedsDropError::Ask(e)) | Err(NeedsDropError::Ground(e)) => {
            Err(RunError::Build { function: name(), error: e, range: None })
        }
        Err(NeedsDropError::NoClosure { owner, ordinal }) => Err(RunError::Build {
            function: name(),
            error: BuildError::ClosureOwnerUnchecked { owner, ordinal },
            range: None,
        }),
        Err(NeedsDropError::NotGround { what, .. } | NeedsDropError::Malformed { what }) => Err(malformed(what)),
        Err(NeedsDropError::ArrayLength { .. }) => Err(malformed(match query {
            DropQuery::GenericArgument => "an array length in a generic argument that is no ground `usize` value",
            DropQuery::Glue => "an array length in a drop check that is no ground `usize` value",
        })),
        Err(NeedsDropError::TooManyTypes { .. }) => Err(RunError::Build {
            function: name(),
            error: BuildError::UnsupportedSig { what: match query {
                DropQuery::GenericArgument => "a generic argument whose drop facts walk more distinct types than the bound (drop_facts `SEEN_CAP`)",
                DropQuery::Glue => "a type whose drop facts walk more distinct types than the bound (drop_facts `SEEN_CAP`)",
            } },
            range: None,
        }),
    }
}

enum PointeeUse {
    DropGlue,
    Metadata,
}

/// Thin pointees share `()`, slices and `str` share `[u8]`. Other DSTs stay concrete.
/// Only drop glue observes the destructor. Check the ABI first to avoid speculative reads.
fn canonical_pointee<'f, P: FrontEnd>(
    (ty, usage): (PTy, PointeeUse),
    program: &P,
    world: &Recorded<'_, '_>,
    ground: &mut PortableTys<'static>,
    layouts: &mut Layouts<Alloc<'f>>,
    alloc: Alloc<'f>,
    name: &dyn Fn() -> Named,
) -> Result<Option<PTy>, RunError> {
    let malformed = |what| RunError::Build { function: name(), error: BuildError::Malformed { what }, range: None };
    let node = ground.view().node(ty).map_err(|_| malformed(match usage {
        PointeeUse::DropGlue => "a drop type past its ground table",
        PointeeUse::Metadata => "a pointee type past its ground table",
    }))?;
    let slice = matches!(node, PNode::Slice(_) | PNode::Str);
    let trivial = trivial_thin_pointee(node);
    if matches!(node, PNode::Dynamic(_) | PNode::Coroutine { .. }) {
        return Ok(None);
    }
    if !slice && !trivial {
        let arg = poly_arg_info(ty, (CanonLevel::OpaquePtr, false), program, world, ground, layouts, alloc, name)?;
        if arg.kind != ParamKind::Type || !arg.thin_pointee {
            return Ok(None);
        }
    }
    if !trivial && matches!(usage, PointeeUse::DropGlue) && !is_noop_drop_ty(ty, program, world, ground, alloc, name)? {
        return Ok(None);
    }
    let rep = if slice {
        let byte = ground.intern(PNode::Uint(blaze_typeck::UintTy::U8)).map_err(|_| malformed("the ground table is full"))?;
        PNode::Slice(byte)
    } else {
        PNode::Tuple(List::EMPTY)
    };
    ground.intern(rep).map(Some).map_err(|_| malformed("the ground table is full"))
}

/// Canonical `(size, align)` carrier type for `core::slice::from_raw_parts(_mut)` when
/// `UbChecks::On` (`size_of::<T>()` and `align_of::<T>()` are checked at runtime).
fn canonical_size_align_carrier_ty(
    size: u64,
    align: u64,
    ground: &mut PortableTys<'static>,
    name: &dyn Fn() -> Named,
) -> Result<Option<PTy>, RunError> {
    let malformed = |what| RunError::Build { function: name(), error: BuildError::Malformed { what }, range: None };
    if size == 0 && align == 1 {
        let unit = ground.intern(PNode::Tuple(List::EMPTY)).map_err(|_| malformed("the ground table is full"))?;
        return Ok(Some(unit));
    }
    if !matches!(align, 1 | 2 | 4 | 8 | 16) || size % align != 0 {
        return Ok(None);
    }
    let elem_node = match align {
        1 => PNode::Uint(blaze_typeck::UintTy::U8),
        2 => PNode::Uint(blaze_typeck::UintTy::U16),
        4 => PNode::Uint(blaze_typeck::UintTy::U32),
        8 => PNode::Uint(blaze_typeck::UintTy::U64),
        16 => PNode::Uint(blaze_typeck::UintTy::U128),
        _ => return Ok(None),
    };
    let elem = ground.intern(elem_node).map_err(|_| malformed("the ground table is full"))?;
    if size == align {
        return Ok(Some(elem));
    }
    let usize_ty = ground
        .intern(PNode::Uint(blaze_typeck::UintTy::Usize))
        .map_err(|_| malformed("the ground table is full"))?;
    let count = ground
        .intern(PNode::ConstValue { ty: usize_ty, bits: u128::from(size / align) })
        .map_err(|_| malformed("the ground table is full"))?;
    let arr = ground.intern(PNode::Array(elem, count)).map_err(|_| malformed("the ground table is full"))?;
    Ok(Some(arr))
}

/// Attempts to canonicalize a resolved direct generic call `callee` to its canonical ground
/// representative instance before symbol encoding and `Walk` declaration.
///
/// Soundness & Rule 21 invariants:
/// - Non-canonicalized callees (`!can_canon` or unchanged) emit ZERO `PolyBodyText` reads.
/// - Canonicalized callees emit `ReadKind::PolyBodyText(dep)` for every analyzed callee in the
///   transitive closure plus `Adt` / `DropImpl` reads for every ADT in `adt_deps` and every
///   canonicalized ground argument via `world` (`Recorded`).
#[expect(clippy::too_many_arguments, reason = "Callee resolution uses explicit front-end facts, layout state, and call identity")]
fn canonicalize_callee<'f, P: FrontEnd>(
    program: &P,
    asking: &Asking<'_, P>,
    world: &Recorded<'_, '_>,
    ground: &mut PortableTys<'static>,
    layouts: &mut Layouts<Alloc<'f>>,
    poly_cache: &CapMap<ItemKey, PolyCached>,
    poly_stats: &mut PolyCanonStats,
    interproc_poly: InterprocPolyMode,
    alloc: Alloc<'f>,
    name: &dyn Fn() -> Named,
    _at: List,
    callee: Instance,
    callee_row: usize,
    target_kind: FnKind,
    is_ctor: bool,
) -> Result<PolyCalleeStep, RunError> {
    if callee.args == List::EMPTY || is_ctor {
        return Ok(PolyCalleeStep::Use(callee));
    }

    // Special case: `core::ptr::drop_glue::<T>` (`FnLang::DropInPlace`) has no ordinary body
    // (`build_drop_glue`). Any thin `!needs_drop` type compiles to `ret` -> canonicalize to `()`;
    // any slice/`str` `!needs_drop` type compiles to `ret` -> canonicalize to `[u8]`.
    let malformed = |what| RunError::Build { function: name(), error: BuildError::Malformed { what }, range: None };
    if Some(callee.item) == program.fn_lang(FnLang::DropInPlace) {
        let &[ty] = ground.view().list(callee.args).map_err(|_| malformed("a callee's arguments past their ground table (make_one.rs `canonicalize_callee`)"))? else {
            return Err(malformed("a call of `drop_in_place` whose arguments are not one type (make_one.rs `canonicalize_callee`)"));
        };
        poly_stats.generic_calls += 1;
        if let Some(rep_ty) = canonical_pointee((ty, PointeeUse::DropGlue), program, world, ground, layouts, alloc, name)? {
            let rep_list = ground.intern_list(&[rep_ty]).map_err(|_| malformed("the ground table is full"))?;
            if rep_list != callee.args {
                poly_stats.canonicalized_calls += 1;
                return Ok(PolyCalleeStep::Use(Instance { item: callee.item, args: rep_list }));
            }
        }
        return Ok(PolyCalleeStep::Use(callee));
    }

    // A trait default body can call another trait method on `Self`.  Keeping the
    // declaration instance concrete is required for that nested impl selection.
    if program.trait_of_method(callee.item).is_some() || !matches!(target_kind, FnKind::Free | FnKind::Impl(_))
        || !quotient_signature(program, callee_row)
    {
        return Ok(PolyCalleeStep::Use(callee));
    }

    let plan = cached_witness_free_poly_plan(
        program,
        asking.front.cache,
        callee.item,
        callee_row,
        alloc,
        name,
    )?;

    // Helper to finalize a witness-free canonical rewrite with exact `ReadKind::PolyBodyText`
    // and `ReadKind::Adt` reads for every ADT that informed the plan (Rule 21).
    let record_wf_rewrite =
        |rep_list: List, adt_deps: &[ItemKey], ground: &mut PortableTys<'static>, poly_stats: &mut PolyCanonStats| -> Result<PolyCalleeStep, RunError> {
            if rep_list == callee.args {
                return Ok(PolyCalleeStep::Use(callee));
            }
            record_poly_adts(program, world, ground, adt_deps, PolyRead::WitnessFree, name)?;
            if !record_poly_bodies(asking, &[callee.item], alloc, name)? {
                return Ok(PolyCalleeStep::Use(callee));
            }
            poly_stats.canonicalized_calls += 1;
            Ok(PolyCalleeStep::Use(Instance { item: callee.item, args: rep_list }))
        };

    // High-impact structural wrappers apply in BOTH `WitnessFree` AND `Full` modes (zero `NeedPoly`,
    // zero speculative `check_one`, 100% deterministic across workers, Rule 25).
    let (usage, adt_deps, deps, can_canon) = match &plan {
        WitnessFreePlan::DropInPlaceWrapper | WitnessFreePlan::PtrMetadata => {
            poly_stats.generic_calls += 1;
            let usage = if matches!(&plan, WitnessFreePlan::DropInPlaceWrapper) {
                PointeeUse::DropGlue
            } else {
                PointeeUse::Metadata
            };
            let list = ground.view().list(callee.args).map_err(|_| malformed("a callee's arguments past their ground table (make_one.rs `canonicalize_callee`)"))?;
            if let &[ty] = list {
                if let Some(rep_ty) = canonical_pointee((ty, usage), program, world, ground, layouts, alloc, name)? {
                    let rep_list = ground.intern_list(&[rep_ty]).map_err(|_| malformed("the ground table is full"))?;
                    return record_wf_rewrite(rep_list, &[], ground, poly_stats);
                }
            }
            return Ok(PolyCalleeStep::Use(callee));
        }
        WitnessFreePlan::PtrFromRawParts { t_param, u_param } => {
            poly_stats.generic_calls += 1;
            let list = ground.view().list(callee.args).map_err(|_| malformed("a callee's arguments past their ground table (make_one.rs `canonicalize_callee`)"))?;
            let mut raw_args = with alloc = alloc { Covariant::new(CapVec::from_slice(list), alloc) };
            if let Some(&t_ty) = raw_args.as_slice().get(*t_param) {
                let mut changed = false;
                if let Some(rep_t) = canonical_pointee((t_ty, PointeeUse::Metadata), program, world, ground, layouts, alloc, name)? {
                    if rep_t != t_ty {
                        if let Some(slot) = raw_args.as_mut_slice().get_mut(*t_param) {
                            *slot = rep_t;
                            changed = true;
                        }
                    }
                }
                if let Some(up) = *u_param {
                    if let Some(&u_ty) = raw_args.as_slice().get(up) {
                        let arg_u = poly_arg_info(u_ty, (CanonLevel::OpaquePtr, false), program, world, ground, layouts, alloc, name)?;
                        if arg_u.kind == ParamKind::Type && arg_u.thin_pointee {
                            let opaque = ground
                                .intern(PNode::Foreign(OPAQUE_THIN_FOREIGN_KEY))
                                .map_err(|_| malformed("the ground table is full"))?;
                            if opaque != u_ty {
                                if let Some(slot) = raw_args.as_mut_slice().get_mut(up) {
                                    *slot = opaque;
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                if changed {
                    let rep_list = ground.intern_list(raw_args.as_slice()).map_err(|_| malformed("the ground table is full"))?;
                    return record_wf_rewrite(rep_list, &[], ground, poly_stats);
                }
            }
            return Ok(PolyCalleeStep::Use(callee));
        }
        WitnessFreePlan::PtrSliceFromRawParts | WitnessFreePlan::SliceFromRawParts | WitnessFreePlan::SliceThinElem => {
            poly_stats.generic_calls += 1;
            let list = ground.view().list(callee.args).map_err(|_| malformed("a callee's arguments past their ground table (make_one.rs `canonicalize_callee`)"))?;
            let &[ty] = list else { return Ok(PolyCalleeStep::Use(callee)) };
            let needs_layout = matches!(&plan, WitnessFreePlan::SliceFromRawParts)
                && blaze_build::Adts::ub_checks(world) != blaze_build::UbChecks::Off;
            let level = if needs_layout { CanonLevel::LayoutOnly } else { CanonLevel::OpaquePtr };
            let arg = poly_arg_info(ty, (level, false), program, world, ground, layouts, alloc, name)?;
            if arg.kind != ParamKind::Type {
                return Ok(PolyCalleeStep::Use(callee));
            }
            let rep = if needs_layout {
                let Some(shape) = arg.layout else { return Ok(PolyCalleeStep::Use(callee)) };
                let Some(carrier) = canonical_size_align_carrier_ty(shape.size, shape.align, ground, name)? else {
                    return Ok(PolyCalleeStep::Use(callee));
                };
                carrier
            } else if arg.thin_pointee {
                // Thin-elem methods use `&[()]` so `ptr_facts_for_rust_ty` never asserts
                // NOALIAS|READONLY on `&mut`/`UnsafeCell`. Raw-parts wrappers use `u8`.
                let node = if matches!(&plan, WitnessFreePlan::SliceThinElem) {
                    PNode::Tuple(List::EMPTY)
                } else {
                    PNode::Uint(blaze_typeck::UintTy::U8)
                };
                ground.intern(node).map_err(|_| malformed("the ground table is full"))?
            } else {
                return Ok(PolyCalleeStep::Use(callee));
            };
            let rep_list = ground.intern_list(&[rep]).map_err(|_| malformed("the ground table is full"))?;
            return record_wf_rewrite(rep_list, &[], ground, poly_stats);
        }
        WitnessFreePlan::Usage { usage, adt_deps, can_canon, .. } if interproc_poly == InterprocPolyMode::WitnessFree => {
            (usage.as_slice(), adt_deps.as_slice(), None, *can_canon)
        }
        WitnessFreePlan::Usage { .. } => {
            let Some(cached) = poly_cache.get(&callee.item) else {
                return Ok(PolyCalleeStep::NeedPoly(callee.item));
            };
            (cached.usage.as_slice(), cached.adt_deps.as_slice(), Some(cached.deps.as_slice()), cached.can_canon)
        }
    };
    poly_stats.generic_calls += 1;
    if !can_canon {
        return Ok(PolyCalleeStep::Use(callee));
    }

    let list = ground.view().list(callee.args).map_err(|_| malformed("a callee's arguments past their ground table (make_one.rs `canonicalize_callee`)"))?;
    let raw_args = with alloc = alloc { Covariant::new(CapVec::from_slice(list), alloc) };
    if raw_args.len() != usage.len() {
        return Err(RunError::Poly {
            function: name(),
            error: crate::front2::poly_canon::PolyError::ArgCountMismatch { expected: usage.len(), got: raw_args.len() },
        });
    }
    let (infos, aggregate) = poly_arg_infos((raw_args.as_slice(), usage), program, world, ground, layouts, alloc, name)?;
    match checked_quotient(callee.item, (infos.as_slice(), aggregate), usage, ground, alloc, OptTier::Baseline) {
        Ok(Some((rep_list, _))) if rep_list != callee.args => {
            let Some(deps) = deps else {
                return record_wf_rewrite(rep_list, adt_deps, ground, poly_stats);
            };
            // Ensure every transitive analyzed callee has a head row in this worker's `FrontEnd`
            // before recording `ReadKind::PolyBodyText`.
            for &dep in deps {
                if program.fn_index(dep).is_none() {
                    return Ok(PolyCalleeStep::Untabled(dep));
                }
            }
            if !record_poly_bodies(asking, deps, alloc, name)? {
                return Ok(PolyCalleeStep::Use(callee));
            }
            record_poly_adts(program, world, ground, adt_deps, PolyRead::Checked, name)?;
            poly_stats.canonicalized_calls += 1;
            Ok(PolyCalleeStep::Use(Instance { item: callee.item, args: rep_list }))
        }
        // No argument moved to a representative: the call as written.
        Ok(_) => Ok(PolyCalleeStep::Use(callee)),
        Err(error) => Err(RunError::Poly { function: name(), error }),
    }
}

/// Whether fn row `c` is made as an instance of its own: its body is held now, or this run
/// checked it (a made body `done` dropped), or it is owed one: a row no `check_one` of this
/// run was asked of yet, neither an outside fn nor an intrinsic. A front end that tables every
/// body up front holds each now; the lazy program (front2/program/lazy) tables a callee's row
/// from its head and makes the body when the walk reaches the callee's own instance, whose
/// make checks it ([`MakerCore::ensure`]) and refuses by name a fn with no body to check.
fn bodied<P: FrontEnd>(program: &P, checked: &[Option<Checked<'static>>], c: usize) -> bool {
    let Some(f) = program.function(c) else { return false };
    if f.body.is_some() || checked.get(c).is_some_and(Option::is_some) {
        return true;
    }
    f.kind != FnKind::Foreign && program.intrinsic(f.key).is_none()
}

/// build_from's vtable loop for one vtable the body names, by name: the method words and the
/// drop glue of it and of each table above it (by a work list, no recursion) declared as the
/// instances they reach. The tables' bytes are data, made by their own record (D106 item 6).
/// A word whose fn no row tables yet (the drop glue `drop_in_place`, an impl's method no body
/// called: a lazy front end tables a body's CALLEES, and a vtable's words are no body's) goes
/// to `untabled`, as an untabled callee of a call does ([`Named1::Untabled`]): checked, then
/// the instance made again. Each table's DATUM goes onto `data` by its symbol, each once (the
/// entry carries it: code_records.rs `VtableDatum`), when every word of it is named.
fn vtable_rows<'f, P: FrontEnd>(
    program: &P,
    asking: &Asking<'_, P>,
    ground: &mut PortableTys<'static>,
    layouts: &mut Layouts<Alloc<'f>>,
    alloc: Alloc<'f>,
    reach: &mut Reach<'_>,
    i: usize,
    at: List,
    want: VtableRef,
    gaps: &mut RefGaps<'f>,
    data: &mut CapVec<(blaze_code::record::Symbol, OwnedVec<'f, u8>)>,
) -> Result<(), RunError> {
    let world = asking.world();
    let adts = &world;
    let function = program.function(i).ok_or_else(|| missing_row(i))?;
    let name = || function.named();
    let fail = |why| RunError::Vtable { function: name(), principal: want.principal, why };
    let full = || fail(VtableFail::Build(BuildError::Malformed { what: "the ground table is full" }));
    let sym = |e| RunError::CodeRecord { function: name(), error: CodeRecordError::Symbol(e) };
    // A method word's instance whose name passes its cap: this instance's refusal, as a
    // call's is (`name_ref`).
    let named = |e: crate::symbols::SymbolError, callee: Instance, ground: &PortableTys<'static>| match e {
        crate::symbols::SymbolError::TooLarge { nodes, bytes } => {
            callee_refusal(program, name(), at, callee, crate::callee_shown::CalleeGap::NameTooLarge { nodes, bytes }, ground.view())
        }
        e => sym(e),
    };
    let mut todo = guard(CapVec::new(), alloc);
    with alloc = alloc {
        todo.0.push(want);
    }
    while let Some(t) = todo.0.pop() {
        let Some(shape) = reach.visit_table(t, |k| adts.object_trait(k)).map_err(|e| fail(VtableFail::Shape(e)))? else {
            continue;
        };
        let id = {
            let mut cx = LayoutCx { ground: &mut *ground, facts: adts, scratch: alloc };
            layouts.of(t.concrete, &mut cx).map_err(|e| fail(VtableFail::Layout(e)))?
        };
        let layout = *layouts.get(id);
        let (size, align) = (layout.size, layout.align_bytes());
        let is_thin = layout.tail == blaze_build::layout::Tail::Sized;
        let glue = match program.fn_lang(FnLang::DropInPlace) {
            Some(item) => {
                // Every sized `!needs_drop` vtable drop slot points to ONE shared canonical
                // `drop_glue::<()>` (`ret`) instead of instantiating per-type `drop_glue::<T>`.
                let glue_ty = if is_thin
                    && is_noop_drop_ty(t.concrete, program, &world, &mut *ground, alloc, &name)?
                {
                    ground.intern(PNode::Tuple(List::EMPTY)).map_err(|_| full())?
                } else {
                    t.concrete
                };
                Some(Instance { item, args: ground.intern_list(&[glue_ty]).map_err(|_| full())? })
            }
            None => match program.lang_item(LangItem::Drop).map_err(RunError::Lang)? {
                None => None,
                Some(_) => return Err(fail(VtableFail::NoDropGlue)),
            },
        };
        let glue_item = glue.map(|g| g.item);
        let args = ground.view().list(t.args).map_err(|_| full())?;
        let targs = with alloc = alloc { guard(CapVec::from_slice(args), alloc) };
        let witness = t.slot_mask.map(|mask| (mask, layout));
        let table = Vtable::build(shape, t.concrete, targs.0.as_slice(), size, align, glue, witness, &mut *ground, adts, alloc, alloc).map_err(|e| fail(VtableFail::Build(e)))?;
        // The table's datum (code_records.rs `VtableDatum`): its bytes as built (the header's
        // size and alignment, every address word 0), each address word a target by symbol.
        let mut datum = blaze_code::datum::Datum::new_in(blaze_code::datum::Place::ReadOnly, 3, alloc);
        with alloc = alloc { datum.bytes.extend_from_slice(&table.bytes); }
        // False once a word's fn is untabled: the instance is made again ([`run_resolve_and_emit_phase2`]), and
        // this table's datum with it.
        let mut whole = true;
        for &(off, to) in table.relocs.iter() {
            let (f, by_value_shim) = match to {
                VtableTarget::Fn(f) => (f, false),
                VtableTarget::ByValueShim(f) => (f, true),
                VtableTarget::Super(sup) => {
                    with alloc = alloc {
                        todo.0.push(sup);
                    }
                    let symbol = asking.front.cache.borrow_mut().table_symbol(sup, ground.view(), alloc).map_err(sym)?;
                    let target = datum.target(blaze_code::record::Target { space: blaze_code::record::Space::Vtable, symbol });
                    with alloc = alloc { datum.words.push(blaze_code::record::Word { at: off, target, addend: 0 }); }
                    continue;
                }
            };
            let mut word = |symbol: blaze_code::record::Symbol| {
                let target = datum.target(blaze_code::record::Target { space: blaze_code::record::Space::Func, symbol });
                with alloc = alloc { datum.words.push(blaze_code::record::Word { at: off, target, addend: 0 }); }
            };
            let original = (f, by_value_shim);
            if let Some(&symbol) = reach.words.get().0.get(&original) {
                word(symbol);
                continue;
            }
            // Only successful declarations can be shared. A missing head
            // must still mark every table naming it as incomplete.
            let mut declare_word = |reach: &mut Reach<'_>, row: ItemKey, inst: Instance, ground: &PortableTys<'static>| {
                let symbol = reach.declare(asking.front.cache, row, inst, ground).map_err(|e| named(e, inst, ground))?;
                with alloc = reach.words.get().1 { let _prior = reach.words.insert(original, symbol); }
                word(symbol);
                Ok::<(), RunError>(())
            };
            if f.item == blaze_build::vtable::VWT_ENUM_TAG_ITEM {
                declare_word(reach, f.item, f, ground)?;
                continue;
            }
            // As a call's callee (`name_ref` above): a fn item of a trait's method resolved
            // to the body that runs, then what the language gives (`language_owner`).
            let f = match asking.shim_self(f, ground, alloc) {
                Ok(f) => f,
                Err(error) => return Err(note_refusal(program, ground, name(), f, error)),
            };
            // A shim reader's `Err` (the word's arguments past the ground table) is this
            // instance's refusal, never "not this shim".
            let shim_refused = |error| RunError::Build { function: name(), error, range: None };
            if let Some(c) = language_owner(program, adts, f, ground).map_err(shim_refused)? {
                let inst = match by_value_shim {
                    true => blaze_build::vtable_shim_instance(f, ground).map_err(|e| fail(VtableFail::Build(e)))?,
                    false => f,
                };
                declare_word(reach, program.function(c).ok_or_else(|| missing_row(c))?.key, inst, ground)?;
                continue;
            }
            // A `dyn Fn*` made from a fn item (or a closure) whose item no row tables yet: as
            // `name_ref`'s, checked and the instance made again (fn_shim.rs `untabled_owner`).
            if let Some(owner) = crate::fn_shim::untabled_owner(program, adts, f, ground).map_err(shim_refused)? {
                gaps.record_untabled(owner.item, owner, crate::callee_shown::CalleeGap::VtableWord);
                whole = false;
                continue;
            }
            let (item, args) = match Some(f.item) == glue_item {
                true => (f.item, f.args),
                false => match asking.resolve(f, &mut *ground, alloc) {
                    Ok(r) => r,
                    Err(error) => return Err(resolve_refusal(program, adts, ground, name(), f, error)),
                },
            };
            let target = Instance { item, args };
            let Some(c) = program.fn_index(item) else {
                gaps.record_untabled(item, target, crate::callee_shown::CalleeGap::VtableWord);
                whole = false;
                continue;
            };
            // A vtable's word is never an `extern` fn's C symbol: a foreign fn has no `Self` to
            // be a method of. Logged with the calls' (`ForeignFn`) all the same.
            asking.foreign_fn(c);
            if !bodied(program, asking.checked(), c) {
                return Err(callee_refusal(program, name(), at, target, crate::callee_shown::CalleeGap::VtableWord, ground.view()));
            }
            let inst = match by_value_shim {
                true => blaze_build::vtable_shim_instance(target, ground).map_err(|e| fail(VtableFail::Build(e)))?,
                false => target,
            };
            declare_word(reach, program.function(c).ok_or_else(|| missing_row(c))?.key, inst, ground)?;
        }
        if whole {
            let symbol = asking.front.cache.borrow_mut().table_symbol(t, ground.view(), alloc).map_err(sym)?;
            let sealed = datum.seal().map_err(|why| RunError::CodeRecord { function: name(), error: CodeRecordError::VtableDatum(why) })?;
            // Still check the datum for errors, but no failed attempt emits bytes.
            if gaps.is_empty() && (with alloc = alloc { reach.carried_symbols.insert(symbol.0) }) {
                let mut bytes = OwnedVec::new_in(alloc);
                sealed.encode(&mut (&mut *bytes, alloc));
                with alloc = alloc { data.push((symbol, bytes)) };
            }
        }
    }
    Ok(())
}

/// What the command hands the [`Maker`]: every crate's names READ FROM RECORDS, nothing solved
/// in this command. The same four things `blaze check` hands its world (blaze-cli
/// body_types.rs `checker`: a `StoreLoad` over each crate's `CrateScope` record, a `Log` over
/// the crates' names, `Records::new(load.keys(g), load, log, frame, g)`, and
/// `ProjectWorld::from_records(records, frame, owner.lang, g)` with `set_body_sources`), so the
/// command makes them ONE way for both. All borrowed for `'n`, the command's life: the maker
/// holds no input of its own, so nothing in it borrows itself.
#[derive(Clone, Copy)]
pub struct NamesRecords<'n> {
    /// Each crate's names and items records, the program's own at index 0, opened on the first
    /// question about each (`Records::new`: nothing is read when it is made).
    pub records: &'n crate::front2::source::Records<'n>,
    /// The command's frame: what a body's lowering keeps for the command (`Front2::frame`).
    pub frame: &'n blaze_mem::Frame,
    /// The crates that can declare a lang item, by index among `records`' crates: the
    /// program's own (0), core, alloc, std, and bstd under a blaze edition
    /// (`Front2::from_records` reads only their lang rows).
    pub lang_crates: &'n [usize],
    /// The sources a body's macro calls expand with (environment, texts, proc-macro runner:
    /// front2 body_host.rs); `None`: every body `env!`, include and proc macro is refused by
    /// name.
    pub body_sources: Option<&'n dyn crate::front2::body_host::BodySources>,
    /// Pre-built impl tables paged on demand from check's stored `CrateImpls` rows (front2
    /// buckets/records.rs `ShelfSource`). When `Some`, [`program_of`] attaches a
    /// [`crate::front2::buckets::TableSet::paged`] directly to `records` before building the
    /// lazy program so `Buckets::admit_shared` reads pre-filed impl buckets instead of
    /// scanning and parsing whole-crate impl headers.
    pub impl_shelf: Option<&'n dyn crate::front2::buckets::ShelfSource>,
}

/// The one lazy program the maker makes: over the names records.
pub type RecordsProgram<'n> = crate::front2::program::lazy::LazyProgram<'n, &'n crate::front2::source::Records<'n>>;

/// An instance for a person ([`Maker::instance_shown`]): its item by the one printer, and its
/// ground arguments as Rust spells them (`None`: it has none).
pub struct InstanceShown {
    pub item: crate::front2::item_shown::ItemShown,
    pub args: Option<Box<str>>,
}

/// THE RECORD WALK'S MAKER, held by the parent for the whole program (D124): one owned session
/// over the names READ FROM RECORDS. Construction resolves, reads and checks nothing; the
/// first [`Make::make`] constructs the lazy program over the records (no `resolve_crates`
/// anywhere under it), and every make after it types only the bodies its instance needs
/// (`check_one`). A run that finds every record constructs no program and reads no record.
///
/// What the records could not answer is in their log (front2 source.rs): after each make the
/// log is read, and a make over a log that is not empty is refused
/// ([`LazyRefusal::RecordsVoid`]), as is every make after it (the session is void).
///
/// Two type parameters, each a seam chosen by type (rule 78): `G`, the proof a make is handed
/// (body_ids.rs `Grant`: blaze-cli's run gate's `Runnable` in production, `Fixture` in
/// test/testing builds), and `T`, where a body's checked columns come from ([`Typing`]).
pub struct Maker<'n, G: Grant, T: Typing<RecordsProgram<'n>> = SecondCheck> {
    /// Where each body's checked columns come from.
    typing: T,
    /// The proof the maker's makes are handed: a type only.
    grant: core::marker::PhantomData<fn(&G)>,
    names: NamesRecords<'n>,
    entry: Option<ItemKey>,
    /// Where its program starts: the front's roots' say (run/special.rs `MakerStart`).
    start: crate::run::special::MakerStart,
    made: Option<(RecordsProgram<'n>, MakerState)>,
    /// Moved into the program when the first miss constructs it.
    pending_world: Option<WorldBridge<'n>>,
    alloc: Alloc<'static>,
    checks: CheckCount,
    /// Where a large or slow make is reported (passed at construction); `None`: nowhere, untimed.
    watch: Option<MakeWatch<'n>>,
    builder_meta: Builder,
    checked_body_digest: Option<ContentId>,
    /// How its builds record their read lists ([`Maker::plant_reads`]): `ReadPlant::None` but
    /// in the planted control.
    plant: ReadPlant,
    /// Optional side-car `BLZLIR03` capture target for cold `--release` export walks.
    lto_lir_capture: Option<(blaze_tier::Machine, blaze_own::SharedAlloc<'static>)>,
    /// Whether `Order::make` emits full machine-code entries or lightweight `BLZLRS01` stubs.
    emit_mode: EmitMode,
    /// Whether slow/large function reports are emitted directly via `(watch.report)(sizes)`.
    report_slow_makes: bool,
    /// Most recently captured encoded `BLZLIR03` payload from [`Self::make_over`].
    captured_lir: Option<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>>,
    wave: Option<WaveCapture>,
    /// Cached `compiler_builtins` soft-float routine bindings usable even before `self.made` is
    /// constructed (e.g. warm export LTO runs with 100% `HomeCodeStore` hits).
    routines: core::cell::OnceCell<crate::front2::builtins_shim::Bound>,
    /// The command's shared lazy front ([`Maker::share_front`]), attached to the program in the
    /// make that makes it ([`Maker::construct`]), so that FIRST make reads and fills it too.
    /// `None`: the program's heads and constants are its own.
    shared: Option<crate::front2::program::lazy::SharedLazyFrontHandle>,
    /// Explicitly injected host runtime shim crate indices (empty by default; `[shim_idx]` for
    /// self-compiled proc-macros) whose strong `#[no_mangle]` / `#[export_name]` exports
    /// override sysroot defaults in [`RecordsProgram`].
    export_override_crates: Covariant<'static, CapVec<usize>>,
    /// Whether full depth-4 BFS callee-side interprocedural polymorphization (`compute_poly_summary`)
    /// is permitted for this maker (disabled by default on production `of_roots`/`of_start` makers,
    /// which run zero-`try_ensure` `WitnessFree` by default; enabled on fixture `new`/`typed` makers).
    interproc_poly: bool,
}

#[cfg(any(test, feature = "testing"))]
impl<'n> Maker<'n, Fixture, SecondCheck> {
    /// The maker over `names`. `entry`: the checker key of the fn the process starts at, as
    /// `LazyProgram::from_records` takes it (nothing lowers it until a make asks). `builder`:
    /// the records' builder; its ISA, overflow setting and panic strategy are the makes' (rule
    /// 21: one source, nothing to compare). `alloc`: the `'static` heap the lazy program's
    /// tables live in (`Store::new`, `MakerState`). Cheap: reads, resolves and checks nothing.
    ///
    /// Its program starts by THE start rule (`MakerStart::ByRule`): a program's run, for this
    /// crate's walks (`Fixture`), each body checked in the make, untimed. A parent whose roots
    /// name another start takes [`Maker::of_roots`]; a walk reading another typing,
    /// [`Maker::typed`].
    pub fn new(names: NamesRecords<'n>, entry: Option<ItemKey>, builder: &Builder, alloc: Alloc<'static>) -> Self {
        Maker::starting(names, entry, crate::run::special::MakerStart::ByRule, SecondCheck, builder, None, true, alloc)
    }
}

#[cfg(any(test, feature = "testing"))]
impl<'n, T: Typing<RecordsProgram<'n>>> Maker<'n, Fixture, T> {
    /// [`Maker::new`] with the body's checked columns from `typing`: the oracle's two sides.
    pub fn typed(names: NamesRecords<'n>, entry: Option<ItemKey>, typing: T, builder: &Builder, alloc: Alloc<'static>) -> Maker<'n, Fixture, T> {
        Maker::starting(names, entry, crate::run::special::MakerStart::ByRule, typing, builder, None, true, alloc)
    }
}

impl<'n, G: Grant, T: Typing<RecordsProgram<'n>>> Maker<'n, G, T> {
    /// The maker for the roots a front handed (run/special.rs `Roots`): `entry` as [`Maker::of_start`]
    /// takes it, and the program's start the roots' own (`Roots::maker_start`): `blaze run`'s
    /// roots start by the rule, a test's at its fn. The one way the lazy parent makes a maker.
    /// `typing`: where each body's checked columns come from (production: [`ByKind`]).
    /// `watch`: where large or slow makes are reported (`Some(MakeWatch)` in production so
    /// slow codegen is never silent, rule 16; `None` in untimed test fixtures).
    pub fn of_roots(
        names: NamesRecords<'n>,
        entry: Option<ItemKey>,
        roots: &crate::run::special::Roots<'_>,
        typing: T,
        builder: &Builder,
        watch: Option<MakeWatch<'n>>,
        alloc: Alloc<'static>,
    ) -> Maker<'n, G, T> {
        Self::of_start(names, entry, roots.maker_start, typing, builder, watch, alloc)
    }

    /// Like [`Self::of_roots`], with a live or framed compiled world.
    pub fn of_roots_with_world(
        names: NamesRecords<'n>,
        entry: Option<ItemKey>,
        roots: &crate::run::special::Roots<'_>,
        typing: T,
        builder: &Builder,
        watch: Option<MakeWatch<'n>>,
        alloc: Alloc<'static>,
        world: impl IntoWorldBridge<'n>,
    ) -> Self {
        Self::of_start_with_world(names, entry, roots.maker_start, typing, builder, watch, alloc, world)
    }

    /// [`Maker::of_roots`] for the `entry` and `start` read off those roots beforehand
    /// (`Roots::maker_start`): what a maker made away from the roots needs (blaze-cli
    /// test_drive.rs `CodePool`, D194: a code worker's maker over its own names records, for the
    /// start the asking test's roots said), so its roots are not made again. Equal to `of_roots`
    /// over roots whose `maker_start` is `start`: that one reads nothing else of them.
    pub fn of_start(
        names: NamesRecords<'n>,
        entry: Option<ItemKey>,
        start: crate::run::special::MakerStart,
        typing: T,
        builder: &Builder,
        watch: Option<MakeWatch<'n>>,
        alloc: Alloc<'static>,
    ) -> Maker<'n, G, T> {
        Self::starting(names, entry, start, typing, builder, watch, false, alloc)
    }

    /// Like [`Self::of_start`], indexing the world without constructing a program.
    pub fn of_start_with_world(
        names: NamesRecords<'n>,
        entry: Option<ItemKey>,
        start: crate::run::special::MakerStart,
        typing: T,
        builder: &Builder,
        watch: Option<MakeWatch<'n>>,
        alloc: Alloc<'static>,
        world: impl IntoWorldBridge<'n>,
    ) -> Self {
        let mut maker = Self::of_start(names, entry, start, typing, builder, watch, alloc);
        maker.attach_world(world.into_world_bridge(alloc));
        maker
    }

    /// Supply the world for subsequent body requests, including the first miss.
    pub fn attach_world(&mut self, world: WorldBridge<'n>) {
        if let Some((program, _)) = &mut self.made {
            program.attach_world(world);
        } else {
            self.pending_world = Some(world);
        }
    }

    /// Borrow the same image before and after the first miss constructs the program.
    pub fn world_bridge(&self) -> Option<&WorldBridge<'n>> {
        match self.program() {
            Some(program) => program.world(),
            None => self.pending_world.as_ref(),
        }
    }

    /// Borrow emission data even on walks with no misses.
    pub fn world_fn_emit_view(&self, key: ItemKey) -> Option<FnEmitView<'n>> {
        self.world_bridge()?.fn_emit_view(key)
    }

    /// Which start class this maker was made for (`MakerKind::ByRule(entry)` or
    /// `MakerKind::Direct`), so a keeper of makers can verify that a make is handed to a maker
    /// of its own start class without splitting `Direct(_)` tests in one suite into separate
    /// makers (blaze-cli test_drive.rs `SuiteMakers`).
    pub fn made_for(&self) -> crate::run::special::MakerKind {
        crate::run::special::MakerKind::of(self.entry, self.start)
    }

    /// Retargets a `MakerStart::Direct(_)` maker to another direct test entry in the same
    /// suite without reconstructing its `RecordsProgram` or `MakerState`. Returns `false` if
    /// either this maker or `start` is `MakerStart::ByRule`.
    pub fn set_direct_entry(&mut self, entry: Option<ItemKey>, start: crate::run::special::MakerStart) -> bool {
        let (crate::run::special::MakerStart::Direct(_), crate::run::special::MakerStart::Direct(lib)) = (self.start, start) else {
            return false;
        };
        if let Some((program, _)) = self.made.as_mut() {
            if !program.set_direct_entry(entry, lib) {
                return false;
            }
        }
        self.entry = entry;
        self.start = start;
        true
    }

    /// Hints the cold lookup of body-local items in `locals` (`LibKey::INNER` set — either the
    /// tabled item itself or a local fn/closure owner referenced inside its generic arguments) by
    /// lowering their declarer chain `enclosers` (outermost first) in this maker's lazy program so
    /// macro-generated local fns (e.g. `const_eval_select!` -> `runtime`, or `thread_local!`) are
    /// filed in O(1) on any worker without scanning the crate.
    pub fn prepare_local(&mut self, locals: &[ItemKey], enclosers: &[ItemKey]) {
        if locals.is_empty() || enclosers.is_empty() {
            return;
        }
        let Some(&first) = locals.first() else { return };
        if self.construct(first).is_err() {
            return;
        }
        if let Some((program, _)) = self.made.as_mut() {
            for &key in locals {
                program.prepare_local(key, enclosers);
            }
        }
    }

    fn starting(
        names: NamesRecords<'n>,
        entry: Option<ItemKey>,
        start: crate::run::special::MakerStart,
        typing: T,
        builder: &Builder,
        watch: Option<MakeWatch<'n>>,
        interproc_poly: bool,
        alloc: Alloc<'static>,
    ) -> Maker<'n, G, T> {
        Maker {
            typing,
            grant: core::marker::PhantomData,
            names,
            entry,
            start,
            made: None,
            pending_world: None,
            alloc,
            checks: CheckCount::default(),
            watch,
            builder_meta: *builder,
            checked_body_digest: None,
            plant: ReadPlant::None,
            lto_lir_capture: None,
            emit_mode: EmitMode::Full,
            report_slow_makes: false,
            captured_lir: None,
            wave: None,
            routines: core::cell::OnceCell::new(),
            shared: None,
            export_override_crates: Covariant::new(CapVec::new(), alloc),
            interproc_poly,
        }
    }

    /// Enables or disables Phase 2 callee-side interprocedural polymorphization (`compute_poly_summary`
    /// depth-4 BFS) for this maker.
    pub fn set_interproc_poly(&mut self, enabled: bool) {
        self.interproc_poly = enabled;
        if let Some((_, state)) = self.made.as_mut() {
            state.set_interproc_poly(enabled);
        }
    }

    /// The maker's program reads and fills `shared` (`LazyProgram::attach_shared`) from the make
    /// that makes it on: what one front over many workers' makers needs (blaze-cli
    /// test_drive.rs `SuiteFront`). Before, the caller attached the handle after the make that
    /// made the program, so each maker's first make lowered its heads and evaluated its
    /// constants privately. A program made already is attached now. The first handle a maker is
    /// given is its program's for life (`attach_shared` keeps the first).
    pub fn share_front(&mut self, shared: crate::front2::program::lazy::SharedLazyFrontHandle) {
        if let Some((program, _)) = self.made.as_ref() {
            program.attach_shared(&shared);
        }
        if self.shared.is_none() {
            self.shared = Some(shared);
        }
    }

    /// Locate a block-local function or static that mentions both `linkage` and an export
    /// attribute. Returns the crate index and text on a match, or `None` for other items.
    /// Only inner items require the lazy program. Construction errors propagate to the caller.
    pub fn local_weak_export_text(&mut self, key: ItemKey) -> Result<Option<(usize, &str)>, RunError> {
        if key.0.to_be_bytes().get(8).map_or(true, |&b| b & blaze_id::ItemKey::INNER == 0) {
            return Ok(None);
        }
        self.construct(key)?;
        let (program, _) = self.made.as_mut().ok_or(RunError::OneBody {
            key, why: "the maker's program was not made (make_one.rs `Maker::local_weak_export_text`)",
        })?;
        Ok(program.local_weak_export_text(key))
    }

    /// Registers host runtime shim crate indices whose strong `#[no_mangle]` / `#[export_name]`
    /// exports take precedence over non-override crates (e.g. a native proc-macro shim overriding
    /// `getenv` in self-compiled proc-macros).
    pub fn set_export_override_crates(&mut self, crates: &[usize]) {
        self.export_override_crates.clear();
        with alloc = self.alloc {
            self.export_override_crates.extend_from_slice(crates);
        }
        if let Some((program, _)) = self.made.as_mut() {
            program.set_export_override_crates(crates);
        }
    }

    /// Enables side-car `BLZLIR03` capture during `Order::make` for cold `--release` export walks
    /// so subsequent whole-program export LTO avoids re-lowering MIR -> LIR. Keeps [`EmitMode::Full`].
    pub fn enable_lto_lir_capture(&mut self, machine: blaze_tier::Machine, shared: blaze_own::SharedAlloc<'static>) {
        self.lto_lir_capture = Some((machine, shared));
        self.emit_mode = EmitMode::Full;
    }

    /// Enables side-car `BLZLIR03` capture with [`EmitMode::LirOnly`]: all instances
    /// encode a lightweight `BLZLRS01` stub and skip throwaway `TierName::Reference` AArch64
    /// emission completely (Rule 51: isolate `BLZLRS01` stubs under `lir_stub_ptr_key`).
    pub fn enable_lto_lir_only(&mut self, machine: blaze_tier::Machine, shared: blaze_own::SharedAlloc<'static>) {
        self.lto_lir_capture = Some((machine, shared));
        self.emit_mode = EmitMode::LirOnly;
    }

    /// Enables or disables direct `(watch.report)(sizes)` callbacks on slow/large functions
    /// (gated behind `--stats` / `BLAZE_STATS` so raw stderr writes never clobber the live TUI).
    pub fn set_report_slow_makes(&mut self, enabled: bool) {
        self.report_slow_makes = enabled;
    }

    /// Updates [`EmitMode`] on this maker (e.g. switching back to [`EmitMode::Full`] when walking
    /// post-LTO `extra_roots`).
    pub fn set_emit_mode(&mut self, mode: EmitMode) {
        self.emit_mode = mode;
    }

    /// Tier-0 workers can retain normal-block call targets without encoding a whole LIR body.
    pub fn enable_wave_calls(&mut self, shared: blaze_own::SharedAlloc<'static>) {
        self.wave = Some(WaveCapture { shared, calls: None });
    }

    /// No evidence for a make that reused an existing entry.
    pub fn take_wave_calls(&mut self) -> Option<blaze_own::Vec<[u8; 32], blaze_own::SharedAlloc<'static>>> {
        self.wave.as_mut()?.calls.take()
    }

    /// Takes the most recently captured `BLZLIR03` bytes produced during `Order::make`, if any.
    pub fn take_captured_lir(&mut self) -> Option<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>> {
        self.captured_lir.take()
    }

    /// The read-list tests' planted bug (code_reads.rs `ReadPlant`, rule 23): every later build
    /// records with `plant`.
    pub fn plant_reads(&mut self, plant: ReadPlant) {
        if let Some((_, state)) = self.made.as_mut() {
            state.plant_reads(plant);
        }
        self.plant = plant;
    }

    /// Whether an instance made in this session touched a thread-local. A FOUND record's use of
    /// one is said by bzcode03's declared rows (kinds 4 and 5); until that form lands the
    /// caller makes the getter's and ender's records when this is true or its own records say so.
    pub fn made_thread_locals(&self) -> bool {
        self.made.as_ref().is_some_and(|(_, s)| s.core.work.thread_locals)
    }

    /// The checks the makes cost so far.
    pub fn checks(&self) -> CheckCount {
        self.checks
    }

    /// Polymorphization layout-canonicalization counters recorded during this maker session.
    pub fn poly_stats(&self) -> PolyCanonStats {
        self.made.as_ref().map_or_else(PolyCanonStats::default, |(_, state)| state.poly_stats())
    }

    /// Cold AArch64 [`blaze_emit::opt::direct_isel::DirectFastIselSink`] hit/unsupported counters
    /// recorded during this maker session (Rule 23).
    pub fn direct_isel_stats(&self) -> DirectIselCounters {
        self.made.as_ref().map_or_else(DirectIselCounters::default, |(_, state)| state.direct_isel_stats())
    }

    /// The lazy program's lowering counts, with the typing's counts of where each body's
    /// columns came from (the run's closing line).
    pub fn lowering_counts(&self) -> LoweringCounts {
        let lowered = self.program().map_or_else(LoweringCounts::default, |program| program.lowering_counts());
        LoweringCounts { typing: self.typing.counts(), ..lowered }
    }

    /// Where this maker's bodies' checked columns come from.
    pub fn typing(&self) -> &T {
        &self.typing
    }

    /// The lazy program, once a miss made it.
    pub fn program(&self) -> Option<&RecordsProgram<'n>> {
        self.made.as_ref().map(|(p, _)| p)
    }

    /// Borrowed names/items records backing this maker.
    #[inline]
    pub fn records(&self) -> &'n crate::front2::source::Records<'n> {
        self.names.records
    }

    /// Encode the checked body as a portable Stage A BZAIR01 record.
    pub fn encode_air_in<A: core::alloc::Allocator + Copy>(
        &mut self,
        tabled: ItemKey,
        out_alloc: A,
    ) -> Option<blaze_own::Vec<u8, A>> {
        if self.void(tabled).is_some() {
            return None;
        }
        let (program, MakerState { core, fn_frame }) = self.made.as_mut()?;
        let i = program.fn_index(tabled)?;
        let function = program.function(i)?;
        let (body, _) = function.body?;
        if program.ctor_of(tabled).is_some()
            || Some(tabled) == program.fn_lang(FnLang::DropInPlace)
            || matches!(function.kind, FnKind::Foreign)
        {
            return None;
        }
        let done = core.checked.as_slice().get(i)?.as_ref()?;
        let exec = CheckedExecBody::from_published(&body.view(program.body_types(i)), done)?;
        let done = exec.checked();
        let fn_guard = ResetOnDrop(fn_frame);
        let fn_erased = blaze_own::Erased::new(&*fn_guard.0);
        let alloc = fn_erased.handle();
        let sig = program.sig(i)?;
        let mut ground = PortableTys::new_in(alloc);
        let count = sig.parent_count.checked_add(sig.own_count)?;
        if count > crate::front2::poly_canon::MAX_GENERIC_PARAMS {
            return None;
        }
        let Ok(capacity) = usize::try_from(count) else { return None };
        let mut args = with alloc = alloc { Covariant::new(CapVec::with_capacity(capacity), alloc) };
        if count != 0 {
            let mut params = with alloc = alloc { Covariant::new(CapVec::with_capacity(capacity), alloc) };
            with alloc = alloc { params.extend_from_iter((0..count).map(PNode::Param)) };
            for &node in sig.types.nodes().chain(done.types.view().nodes()) {
                if let PNode::ConstParam(index) = node {
                    let Ok(index) = usize::try_from(index) else { return None };
                    if let Some(param) = params.get_mut(index) {
                        *param = node;
                    }
                }
            }
            for &param in params.iter() {
                with alloc = alloc { args.push(ground.intern(param).ok()?) };
            }
        }
        let mut subst = Subst { args: &args, ground: &mut ground, scratch: alloc };
        let bytes = Tables::with_bodies(&mut core.tables, core.checked.as_slice(), &mut core.work, alloc, |bodies, work| {
            let adts = FrontAdts(&*program, i, &[], &work.langs, bodies);
            crate::front2::tables::task::keep_frontend_body(&*program, i, done, &mut subst, &adts, alloc)
        })?;
        let bytes = bytes.ok()?;
        Some(blaze_own::Vec::from_slice_in(&bytes, out_alloc))
    }

    /// Instance `name` (symbols.rs `encode_instance_into` bytes) of fn `tabled`, for a person
    /// (rule 19: a crash names the fn and, since generics matter for a miscompile, its ground
    /// arguments): the item its name holds by the one printer (front2 item_shown.rs
    /// `ItemShown`: a path, or where a path-less item is written) and its arguments as Rust
    /// spells them (callee_shown.rs `args_shown`: a closure as `<closure N of owner>`). `None`
    /// before a make built the program (a run whose every record was found): the caller then
    /// names the item from the records alone. Read only on a crash's path.
    pub fn instance_shown(&self, tabled: ItemKey, name: &[u8]) -> Option<InstanceShown> {
        let program = self.program()?;
        let mut ground = PortableTys::new_in(self.alloc);
        let (item, args) = match decode_instance(name, &mut ground, self.alloc) {
            Ok((item, args)) => {
                let view = ground.view();
                if let Some(test) = blaze_build::test_report_shim_of(Instance { item, args }, view) {
                    return Some(InstanceShown { item: program.item_shown(test), args: None });
                }
                let args = match view.list(args) {
                    Ok([]) => None,
                    Ok([_, ..]) | Err(_) => Some(crate::callee_shown::args_shown(view, args, &|k| program.item_named(k))),
                };
                (item, args)
            }
            Err(_) => (tabled, None),
        };
        Some(InstanceShown { item: program.item_shown(item), args })
    }

    /// Fast, zero-leak instance symbol formatter for `blaze build`: decodes `name` into the
    /// caller's resettable `scratch` allocator (never growing `self.alloc`), caches `ItemKey ->
    /// path` across monomorphizations in `item_paths`, and returns the formatted symbol name
    /// allocated in `bump` (or `None` when the maker's program was never constructed or the item
    /// has no path).
    pub fn format_instance_symbol<'a>(
        &self,
        tabled: ItemKey,
        name: &[u8],
        item_paths: &mut blaze_hash::Map<ItemKey, Option<&'a str>, blaze_hash::FixedState, Alloc<'_>>,
        buf: &mut blaze_own::String<Alloc<'_>>,
        scratch: Alloc<'_>,
        bump: blaze_own::Bump<'a>,
    ) -> Option<&'a str> {
        let program = self.program()?;
        let mut ground = PortableTys::new_in(scratch);
        let (item, args_str) = match decode_instance(name, &mut ground, scratch) {
            Ok((item, args)) => {
                let view = ground.view();
                if let Some(test) = blaze_build::test_report_shim_of(Instance { item, args }, view) {
                    let path = *item_paths.entry(test).or_insert_with(|| {
                        program.item_shown(test).path().map(|p| &*bump.alloc_str(p))
                    });
                    return path;
                }
                let args_str = match view.list(args) {
                    Ok([]) => None,
                    Ok([_, ..]) | Err(_) => Some(crate::callee_shown::args_shown(view, args, &|k| program.item_named(k))),
                };
                (item, args_str)
            }
            Err(_) => (tabled, None),
        };
        let path = (*item_paths.entry(item).or_insert_with(|| {
            program.item_shown(item).path().map(|p| &*bump.alloc_str(p))
        }))?;
        let Some(args) = args_str.as_deref().filter(|s| !s.is_empty()) else {
            return Some(path);
        };
        buf.clear();
        buf.push_str(path);
        if let Some(inner) = args.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            buf.push('<');
            buf.push_str(inner);
            buf.push('>');
        } else {
            buf.push_str(args);
        }
        Some(bump.alloc_str(buf.as_str()))
    }

    /// Byte `site` of item `item`'s text (a code record's trap row, item-relative) for a
    /// person: its file, line and column today (lazy fill.rs `site_shown`). `None` before a
    /// make built the program, or when the item's text is in no file. Read only on a crash's
    /// path.
    pub fn site_shown(&self, item: ItemKey, site: u32) -> Option<(&'n str, u32, u32)> {
        self.program()?.site_shown(item, site)
    }

    /// The refusal of a make over records whose log is not empty, naming its first error.
    fn void(&self, tabled: ItemKey) -> Option<RunError> {
        let log = self.names.records.log();
        let errors = log.errors();
        let first = errors.first()?;
        let first = std::format!("{first}").into_boxed_str();
        Some(RunError::Front2(Front2Refusal::Lazy(LazyRefusal::RecordsVoid { tabled, first, kept: errors.len(), dropped: log.dropped() })))
    }

    /// Takes the last compiled function's [`MakeSizes`] (populated whenever `watch` is `Some`),
    /// for profiling summaries without changing threshold reporting.
    pub fn take_last_make(&mut self) -> Option<MakeSizes> {
        self.made.as_mut().and_then(|(_, state)| state.take_last_make())
    }

    /// [`Make::make`] using caller-owned per-function scratch. The entry and
    /// captured LIR use their own allocators and survive the tile reset.
    pub fn make_instance_in(
        &mut self, grant: &G, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>, fn_alloc: Alloc<'_>,
    ) -> Result<(), RunError> {
        self.make_checked(grant, tabled, name, entry, Some(fn_alloc))
    }

    fn make_checked(
        &mut self, _grant: &G, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>, tile: Option<Alloc<'_>>,
    ) -> Result<(), RunError> {
        let checked_body_digest = self.checked_body_digest.take();
        let _ = self.take_poly_artifact();
        if let Some(void) = self.void(tabled) {
            return Err(void);
        }
        let made = self.make_over(tabled, name, entry, checked_body_digest, tile);
        // The log first: a refusal or an entry made over an unanswered question is void, and
        // the records' error is its cause.
        if let Some(void) = self.void(tabled) {
            let _ = self.take_poly_artifact();
            return Err(void);
        }
        made
    }

    /// The program made on the first call, then the one instance.
    fn make_over(
        &mut self, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>,
        checked_body_digest: Option<ContentId>, tile: Option<Alloc<'_>>,
    ) -> Result<(), RunError> {
        self.captured_lir = None;
        let _ = self.take_wave_calls();
        self.construct(tabled)?;
        let Some((program, state)) = self.made.as_mut() else {
            return Err(RunError::OneBody { key: tabled, why: "the maker's program was not made (make_one.rs `Maker::make`)" });
        };
        let lir_capture = self.lto_lir_capture.map(|(machine, shared)| EntryLirCapture {
            machine,
            shared,
            mode: self.emit_mode,
            out: &mut self.captured_lir,
        });
        state.core.work.checked_body_digest = checked_body_digest;
        let sink = BuildSink::<Alloc<'_>>::Entry { entry, lir_capture, wave: self.wave.as_mut() };
        let made = make_instance_timed(program, &mut self.typing, state, &mut self.checks, tabled, name, sink, tile);
        state.core.work.checked_body_digest = None;
        made?;
        state.report_if_large_or_slow(self.report_slow_makes, self.watch);
        Ok(())
    }

    /// Builds verified LIR and resolved outside references for one instance without emitting
    /// machine code yet (used by [`export_lto`] for whole-program cross-function inlining).
    pub fn build_lir<'a>(&mut self, grant: &G, tabled: ItemKey, name: &[u8], alloc: Alloc<'a>) -> Result<BuiltLir<Alloc<'a>>, RunError> {
        self.build_lir_in(grant, tabled, name, alloc)
    }

    /// Allocator-generic variant of [`Self::build_lir`] so parallel export LTO can store
    /// [`BuiltLir`] in a `Send + Sync` [`blaze_own::SharedAlloc`].
    pub fn build_lir_in<A: core::alloc::Allocator + Copy>(&mut self, grant: &G, tabled: ItemKey, name: &[u8], alloc: A) -> Result<BuiltLir<A>, RunError> {
        self.build_lir_with_reach_in(grant, tabled, name, None, alloc)
    }

    /// Lowers one instance to verified [`BuiltLir`] and optionally appends every reached callee
    /// instance `(tabled, name_bytes)` to `declared` (enabling single-pass whole-program LIR
    /// walks such as export LTO without native machine-code emission).
    pub fn build_lir_with_reach_in<'r, A: core::alloc::Allocator + Copy>(
        &mut self,
        grant: &G,
        tabled: ItemKey,
        name: &[u8],
        declared: Option<&mut crate::body_ids::DeclaredList<'r>>,
        alloc: A,
    ) -> Result<BuiltLir<A>, RunError> {
        self.build_lir_with_scratch(grant, tabled, name, declared, alloc, None)
    }

    /// Tier-1 capture can lend its tile for temporary lowering allocations
    /// too. The declared names and returned LIR still use their own lifetimes.
    pub fn build_lir_with_scratch<'r, A: core::alloc::Allocator + Copy>(
        &mut self,
        _grant: &G,
        tabled: ItemKey,
        name: &[u8],
        declared: Option<&mut crate::body_ids::DeclaredList<'r>>,
        alloc: A,
        scratch: Option<Alloc<'_>>,
    ) -> Result<BuiltLir<A>, RunError> {
        if let Some(void) = self.void(tabled) {
            return Err(void);
        }
        let made = self.build_lir_over(tabled, name, declared, alloc, scratch);
        if let Some(void) = self.void(tabled) {
            return Err(void);
        }
        made
    }

    fn build_lir_over<'r, A: core::alloc::Allocator + Copy>(
        &mut self,
        tabled: ItemKey,
        name: &[u8],
        declared: Option<&mut crate::body_ids::DeclaredList<'r>>,
        alloc: A,
        scratch: Option<Alloc<'_>>,
    ) -> Result<BuiltLir<A>, RunError> {
        self.construct(tabled)?;
        let Some((program, state)) = self.made.as_mut() else {
            return Err(RunError::OneBody { key: tabled, why: "the maker's program was not made (make_one.rs `Maker::build_lir`)" });
        };
        let mut out: Option<BuiltLir<A>> = None;
        let sink = BuildSink::Lir { alloc, out: &mut out, declared };
        make_instance_timed(program, &mut self.typing, state, &mut self.checks, tabled, name, sink, scratch)?;
        state.report_if_large_or_slow(self.report_slow_makes, self.watch);
        out.ok_or(RunError::OneBody { key: tabled, why: "the LIR build completed without producing a body (make_one.rs `Maker::build_lir`)" })
    }

    /// Initializes the `compiler_builtins` soft-float routine table once on the calling thread and
    /// returns a `Copy + Send + Sync` [`BoundRef`](crate::front2::builtins_shim::BoundRef) for parallel export LTO workers.
    ///
    /// Resolves directly from `self.names.records` + `self.names.lang_crates` even when
    /// `self.made` is still `None` (warm builds with 100% `HomeCodeStore` hits) so `BLZOLT01`
    /// Merkle keys are identical across cold and warm runs and `f128` legalization works on
    /// partial rebuilds without constructing `RecordsProgram`.
    pub fn prepare_routines(&self) -> Result<Option<crate::front2::builtins_shim::BoundRef<'_>>, CodeRecordError> {
        session::CompileSession::routines(&self.routines, || {
            let found = match self.made.as_ref() {
                Some((program, _)) => program.soft_float_routines(self.alloc),
                None => crate::front2::builtins_shim::find(self.names.records, self.names.lang_crates, self.alloc),
            };
            let ground = PortableTys::new_in(self.alloc);
            crate::front2::builtins_shim::Bound::new(found, &ground, self.alloc)
        }).map(Some).map_err(CodeRecordError::Symbol)
    }

    /// Binds compiler_builtins soft-float routines onto `funcs` (after all original + LTO-imported
    /// function references) so host-machine emission can legalize `f128` operations if needed.
    pub fn bind_routines<'m>(&'m self, funcs: &mut CapVec<Callee<'_>>) -> Result<crate::front2::builtins_shim::Routines<'m>, CodeRecordError> using alloc: Alloc<'_> {
        match self.prepare_routines()? {
            Some(bound) => bound.bind(funcs),
            None => Ok(crate::front2::builtins_shim::Routines::NONE),
        }
    }

    fn make_static_entry(&mut self, item: ItemKey, template: bool, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        let _ = self.take_poly_artifact();
        if let Some(void) = self.void(item) {
            return Err(void);
        }
        let made = self.static_over(item, template, entry);
        // As `make`: an entry made over an unanswered question is void.
        if let Some(void) = self.void(item) {
            return Err(void);
        }
        made
    }

    /// The program made on the first call, then static `item`'s value made its entry
    /// (code_records.rs `statics`): a static's datum, or (`template`) a thread-local's template.
    fn static_over(&mut self, item: ItemKey, template: bool, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        self.construct(item)?;
        let Some((program, state)) = self.made.as_mut() else {
            return Err(RunError::OneBody { key: item, why: "the maker's program was not made (make_one.rs `Maker::make_static`)" });
        };
        let MakerState { core, fn_frame } = state;
        let fn_guard = ResetOnDrop(fn_frame);
        let fn_erased = blaze_own::Erased::new(&*fn_guard.0);
        let fn_alloc = fn_erased.handle();
        core.work.last_make = None;
        core.work.last_make_reportable = false;
        let StaticMade::Rust { kind, value } = program.make_static_value(item).map_err(|e| RunError::Front2(Front2Refusal::Lazy(e)))? else {
            let refusal = program.static_refusal(item, "a foreign static has no Rust datum or thread-local template");
            return Err(RunError::Front2(Front2Refusal::Lazy(refusal)));
        };
        let mut vtable_keys = guard(CapVec::new(), fn_alloc);
        let mut fn_keys = guard(CapVec::new(), fn_alloc);
        let mut static_keys = guard(CapVec::new(), fn_alloc);
        with alloc = fn_alloc {
            for a in value.allocs.iter() {
                for r in a.relocs.iter() {
                    match r.target {
                        blaze_build::data::DataTarget::Vtable(key) if !vtable_keys.0.contains(&key) => {
                            vtable_keys.0.push(key);
                        }
                        blaze_build::data::DataTarget::Fn(key) if !fn_keys.0.contains(&key) => {
                            fn_keys.0.push(key);
                        }
                        blaze_build::data::DataTarget::Static(key) if !static_keys.0.contains(&key) => {
                            static_keys.0.push(key);
                        }
                        blaze_build::data::DataTarget::Local(_) | blaze_build::data::DataTarget::Vtable(_)
                        | blaze_build::data::DataTarget::Fn(_) | blaze_build::data::DataTarget::Static(_) => {}
                    }
                }
            }
        }
        // Populate head rows for non-generic function targets in the static so foreign (`extern`)
        // functions are recognized as outside symbols rather than declared as internal Rust bodies.
        for &key in fn_keys.0.iter() {
            if let Some(instance) = program.const_fn_instance(key, &mut core.work.ground, fn_alloc) {
                if core.work.ground.view().list(instance.args).is_ok_and(|a| a.is_empty())
                    && program.fn_index(instance.item).is_none()
                {
                    program.head_row(instance.item)?;
                }
            }
        }
        // Ensure foreign (`extern`) static targets referenced by this static's initializer are
        // filed on fresh workers so they emit as outside symbols rather than missing Rust statics.
        for &key in static_keys.0.iter() {
            if program.static_item(key).is_none() {
                program.ensure_foreign_static(key).map_err(|e| RunError::Front2(Front2Refusal::Lazy(e)))?;
            }
        }
        if vtable_keys.0.is_empty() {
            let value = program.static_value(item).map_err(|e| RunError::Front2(Front2Refusal::Lazy(e)))?;
            let made = match core.static_entry_with_vtables(program, value, kind, template, &[], &[], &[], fn_alloc) {
                Ok(made) => made,
                Err(error) => return Err(RunError::StaticRecord { static_: program.static_shown(item), error }),
            };
            with alloc = entry.get().1 { entry.extend_from_slice(&made) };
            return Ok(());
        }
        // Resolve each vtable key the static names and build its datum(s) + declared method rows,
        // retrying missing object traits, lazy impl fills, and untabled method bodies as `make_instance` does.
        let resolved = with alloc = fn_alloc {
            let mut rows = Covariant::new(CapVec::with_capacity(vtable_keys.0.len()), fn_alloc);
            for &key in vtable_keys.0.iter() {
                if let Some(vtable) = program.const_vtable_ref(key, &mut core.work.ground, fn_alloc) {
                    program.object_table(vtable.principal)?;
                    rows.push((key, vtable));
                }
            }
            rows
        };
        let vtable_syms = with alloc = fn_alloc {
            let mut symbols = Covariant::new(CapVec::with_capacity(resolved.len()), fn_alloc);
            for &(key, vtable) in resolved.iter() {
                let sym = core.work.query_cache.borrow_mut().table_symbol(vtable, core.work.ground.view(), fn_alloc)
                    .map_err(|error| RunError::StaticRecord { static_: program.static_shown(item), error: crate::code_records::statics::StaticRecordError::VtableName { alloc: 0, at: 0, error } })?;
                symbols.push((key, sym));
            }
            symbols
        };
        let mut reach = Reach::new_in(fn_alloc);
        let mut vtable_data = Covariant::new(CapVec::new(), fn_alloc);
        if !resolved.is_empty() {
            // A fresh pooled worker whose first job is a static with vtables starts with
            // `program.fn_count() == 0` when `self.entry` is `None` (`MakerStart::Direct`).
            // Seed at least one checked fn row so `Asking::new(..., 0, ...)`, `vtable_rows`,
            // and `program.make_asked(0)` have a valid world row — never skip building the
            // carried vtable datums (which emits a static referencing an uncarried vtable,
            // poisoning CAS and failing all later runs with `StaticUnsent`).
            if program.fn_count() == 0 {
                let seed = self
                    .entry
                    .or_else(|| program.fn_lang(FnLang::DropInPlace))
                    .or_else(|| {
                        resolved.iter().find_map(|&(_, v)| {
                            program.object_trait(v.principal).and_then(|o| o.methods.first().map(|m| m.item))
                        })
                    });
                if let Some(seed_fn) = seed {
                    core.ensure(program, &mut self.typing, seed_fn, &mut self.checks, fn_alloc)?;
                }
            }
            if program.fn_count() == 0 {
                return Err(RunError::OneBody {
                    key: item,
                    why: "a static references a vtable, and no function row could be seeded to build its vtable datum (make_one.rs `static_over`)",
                });
            }
            let mut asked = AskProgress::new_in(fn_alloc);
            let mut owners = 0usize;
            loop {
                reach = Reach::new_in(fn_alloc);
                vtable_data.clear();
                let mut gaps = RefGaps::new_in(fn_alloc);
                let step = core.with_bodies(item, fn_alloc, |bodies, work| {
                    work.reads.clear();
                    let asking = Asking::new(&*program, 0, &work.langs, bodies, &work.query_cache, &work.reads);
                    let mut layouts: Layouts<Alloc<'_>> = super::native_layouts(work.isa, fn_alloc);
                    let mut res = Ok(());
                    for &(_, want) in resolved.iter() {
                        if let Err(e) = vtable_rows(
                            &*program,
                            &asking,
                            &mut work.ground,
                            &mut layouts,
                            fn_alloc,
                            &mut reach,
                            0,
                            List::EMPTY,
                            want,
                            &mut gaps,
                            &mut vtable_data,
                        ) {
                            res = Err(e);
                            break;
                        }
                    }
                    res
                })?;
                match step {
                    Err(e) if asks_again(&e) && asked.allow(&e) => {
                        if program.make_asked(0)? {
                            continue;
                        }
                        return Err(e);
                    }
                    Err(e) => {
                        if let Some(t) = object_missing(&e).filter(|_| asked.allow(&e)) {
                            if program.object_table(t)? {
                                continue;
                            }
                            return Err(e);
                        }
                        if owners >= MOST_HELD_COROUTINES {
                            return Err(e);
                        }
                        let Some((opaque, owner)) = unchecked_owner_of(&e)
                            .filter(|&(opaque, owner)| owner_needs_check(&*program, core, opaque, owner))
                        else {
                            return Err(e);
                        };
                        owners += 1;
                        ensure_unchecked_owner(program, &mut self.typing, core, &mut self.checks, 0, opaque, owner, fn_alloc)?;
                    }
                    Ok(()) if !gaps.untabled.is_empty() => {
                        gaps.untabled.reverse();
                        while let Some(missing) = gaps.untabled.pop() {
                            let key = missing.key;
                            owners += 1;
                            if owners > MOST_HELD_COROUTINES || core.asked.contains_key(&key) {
                                return Err(missing.refusal(program, 0, List::EMPTY, core.work.ground.view()));
                            }
                            core.ensure(program, &mut self.typing, key, &mut self.checks, fn_alloc)?;
                        }
                    }
                    Ok(()) => break,
                }
            }
            for &(_, sym) in vtable_syms.iter() {
                if !reach.carried_symbols.contains(&sym.0) {
                    return Err(RunError::OneBody {
                        key: item,
                        why: "a static's referenced vtable datum was not built (make_one.rs `static_over`)",
                    });
                }
            }
        }
        let (extra_declared, carried) = with alloc = fn_alloc {
            let mut extra_declared = guard(CapVec::with_capacity(reach.rows.len()), fn_alloc);
            for row in reach.declarations(item) {
                extra_declared.0.push(row?);
            }
            let mut carried = guard(CapVec::with_capacity(vtable_data.len()), fn_alloc);
            carried.0.extend_from_iter(vtable_data.iter().map(|(symbol, datum)| VtableDatum { symbol: *symbol, datum: datum.as_slice() }));
            (extra_declared, carried)
        };
        let value = program.static_value(item).map_err(|e| RunError::Front2(Front2Refusal::Lazy(e)))?;
        let made = match core.static_entry_with_vtables(program, value, kind, template, &vtable_syms, &extra_declared.0, &carried.0, fn_alloc) {
            Ok(made) => made,
            Err(error) => return Err(RunError::StaticRecord { static_: program.static_shown(item), error }),
        };
        with alloc = entry.get().1 { entry.extend_from_slice(&made) };
        Ok(())
    }

    /// The lazy program over the records, made on the first make of either kind (`first`: the
    /// item that make is of).
    fn construct(&mut self, tabled: ItemKey) -> Result<(), RunError> {
        if self.made.is_none() {
            let mut program = program_of(self.names, self.entry, self.start, self.shared.as_ref(), self.export_override_crates.as_slice(), self.alloc)?;
            self.checks.constructed += 1;
            // A lazy program holds no checked body when made: 0, counted as the claim reads it.
            for row in 0..program.fn_count() {
                let facts = program.function(row).ok_or_else(|| missing_row(row))?;
                self.checks.by_construction += usize::from(facts.body.is_some());
            }
            let settings = self.builder_meta.settings;
            let mut state = MakerState::new(
                &program, tabled, self.builder_meta.isa, settings.overflow_checks,
                blaze_build::UbChecks::of_debug_assertions(settings.debug_assertions),
                crate::panic_strategy::of_strategy(settings.panic), self.alloc,
            )?;
            // Start and state setup only read heads. Keep the world available on
            // failure, then transfer it before the first body request.
            if let Some(world) = self.pending_world.take() {
                program.attach_world(world);
            }
            state.set_builder_meta(self.builder_meta);
            if let Some(watch) = self.watch {
                state.time_on(watch.clock);
                program.set_clock(watch.clock);
            }
            state.set_interproc_poly(self.interproc_poly);
            state.plant_reads(self.plant);
            self.made = Some((program, state));
        }
        Ok(())
    }
}

/// The lazy program over `names`, its body sources set and its start decided: the one way a
/// maker's program is made ([`Maker`]'s first make, and the test double [`FromRecord::rechecked`]).
/// `shared`: the command's shared front ([`Maker::share_front`]), attached before the start is
/// decided, which may lower heads (`rust_start`), so nothing of the program is lowered privately.
/// `export_override_crates`: the host shim crates whose strong exports win
/// ([`Maker::set_export_override_crates`]).
fn program_of<'n>(
    names: NamesRecords<'n>,
    entry: Option<ItemKey>,
    start: crate::run::special::MakerStart,
    shared: Option<&crate::front2::program::lazy::SharedLazyFrontHandle>,
    export_override_crates: &[usize],
    alloc: Alloc<'static>,
) -> Result<RecordsProgram<'n>, RunError> {
    let NamesRecords { records, frame, lang_crates, body_sources, impl_shelf } = names;
    if let Some(source) = impl_shelf {
        if crate::front2::source::NamesSource::impl_tables(records).is_none() {
            let fb = frame.alloc(blaze_own::Erased::new(frame)).bump();
            let fa = fb.alloc();
            let empty_shelf: &'n crate::front2::buckets::ImplShelf = frame.alloc(crate::front2::buckets::ImplShelf::new(crate::front2::buckets::ImplShelfOpts {}));
            let tables: &'n crate::front2::buckets::TableSet<'n> = frame.alloc(crate::front2::buckets::TableSet::paged(empty_shelf, source, fa));
            records.set_impl_tables(tables);
        }
    }
    let mut program = RecordsProgram::from_records(records, frame, lang_crates, entry, alloc).map_err(RunError::Front2)?;
    if let Some(shared) = shared {
        program.attach_shared(shared);
    }
    if !export_override_crates.is_empty() {
        program.set_export_override_crates(export_override_crates);
    }
    if let Some(sources) = body_sources {
        program.set_body_sources(sources);
    }
    // The start the front's roots named (run/special.rs `MakerStart`): by the one rule
    // run/special.rs `roots` takes (the seam's `rust_start`), a refusal here the parent's own
    // roots refusal met again, never passed over; or a test fn, called directly.
    program.decide_start(start).map_err(RunError::Roots)?;
    Ok(program)
}

/// The typed records' test double over a maker's names (lazy typed.rs `Rechecked`).
pub type RecheckedRecords<'n> = crate::front2::program::lazy::typed::Rechecked<'n, &'n crate::front2::source::Records<'n>>;

impl<'n> FromRecord<RecheckedRecords<'n>> {
    /// THE TEST DOUBLE as a typing: each body's checked columns made by today's second check in
    /// a lazy program of its own over `names` (the same records, start and entry as the maker
    /// it serves; `MakerStart::ByRule`), handed over as a typed record would hand them.
    pub fn rechecked(names: NamesRecords<'n>, entry: Option<ItemKey>, alloc: Alloc<'static>) -> Result<FromRecord<RecheckedRecords<'n>>, RunError> {
        let program = program_of(names, entry, crate::run::special::MakerStart::ByRule, None, &[], alloc)?;
        Ok(FromRecord(crate::front2::program::lazy::typed::Rechecked::new(program, alloc)))
    }
}

/// THE ORACLE of the typing seam (D163 part 2): every make made twice, by `checking` (the body
/// checked in the make, [`SecondCheck`]) and by `reading` (its checked columns from the typed
/// record, [`FromRecord`]), and the two entries compared byte for byte: an entry is the
/// instance's code, its declared names and its vtables (code_records.rs `make_entry`), so equal
/// entries are equal LIR emitted the same way. The first difference refuses the make by its
/// fn's key; `compared` counts the entries held equal. The walk keeps `checking`'s entry.
pub struct Twin<A, B> {
    pub checking: A,
    pub reading: B,
    /// Entries compared and found equal.
    pub compared: usize,
    scratch: EntryBuffer<'static>,
}

impl<A, B> Twin<A, B> {
    pub fn new(checking: A, reading: B, alloc: Alloc<'static>) -> Twin<A, B> {
        Twin { checking, reading, compared: 0, scratch: EntryBuffer::new(CapVec::new(), alloc) }
    }

    /// `checking`'s entry is in `entry` from `at`; `reading`'s in the scratch.
    fn same(&mut self, key: ItemKey, entry: &[u8], at: usize) -> Result<(), RunError> {
        if entry.get(at..) != Some(self.scratch.as_slice()) {
            return Err(RunError::OneBody { key, why: "the typing oracle: the entry made from the typed record differs from the entry made by checking the body again (make_one.rs `Twin`)" });
        }
        self.compared += 1;
        Ok(())
    }
}

impl<G: Grant, A: Make<Error = RunError, Grant = G>, B: Make<Error = RunError, Grant = G>> Make for Twin<A, B> {
    type Error = RunError;
    type Grant = G;

    fn set_checked_body_digest(&mut self, digest: Option<ContentId>) {
        self.checking.set_checked_body_digest(digest);
        self.reading.set_checked_body_digest(digest);
    }

    fn take_poly_artifact(&mut self) -> Option<PolyCanonicalArtifact> {
        let _ = self.reading.take_poly_artifact();
        self.checking.take_poly_artifact()
    }

    fn make(&mut self, grant: &G, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        let at = entry.len();
        self.checking.make(grant, tabled, name, entry)?;
        self.scratch.clear();
        self.reading.make(grant, tabled, name, &mut self.scratch)?;
        self.same(tabled, entry, at)
    }

    fn make_static(&mut self, grant: &G, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        let at = entry.len();
        self.checking.make_static(grant, item, entry)?;
        self.scratch.clear();
        self.reading.make_static(grant, item, &mut self.scratch)?;
        self.same(item, entry, at)
    }

    fn make_thread_local(&mut self, grant: &G, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        let at = entry.len();
        self.checking.make_thread_local(grant, item, entry)?;
        self.scratch.clear();
        self.reading.make_thread_local(grant, item, &mut self.scratch)?;
        self.same(item, entry, at)
    }

    /// `checking`'s verdict: the walk keeps its entries, and an equal entry holds the same
    /// read list.
    fn verify(&mut self, tabled: ItemKey, name: &[u8], entry: &[u8]) -> Result<Option<Verdict>, RunError> {
        self.checking.verify(tabled, name, entry)
    }
}

/// A make is handed the proof `G` (body_ids.rs `Make`): the maker reads nothing of it, its
/// presence at the call is the obligation (rule 76).
impl<'n, G: Grant, T: Typing<RecordsProgram<'n>>> Make for Maker<'n, G, T> {
    type Error = RunError;
    type Grant = G;

    fn set_checked_body_digest(&mut self, digest: Option<ContentId>) {
        self.checked_body_digest = digest;
    }

    fn take_poly_artifact(&mut self) -> Option<PolyCanonicalArtifact> {
        self.made.as_mut().and_then(|(_, state)| state.core.work.last_poly_artifact.take())
    }

    fn make(&mut self, grant: &G, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        self.make_checked(grant, tabled, name, entry, None)
    }

    fn make_static(&mut self, _grant: &G, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        self.make_static_entry(item, false, entry)
    }

    fn make_thread_local(&mut self, _grant: &G, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), RunError> {
        self.make_static_entry(item, true, entry)
    }

    /// A found entry asked again ([`verify_instance`]) over the program, made here as on a
    /// first miss; as `make`, a verdict over an unanswered question is void.
    fn verify(&mut self, tabled: ItemKey, _name: &[u8], entry: &[u8]) -> Result<Option<Verdict>, RunError> {
        self.verify_entry(tabled, entry, None)
    }

    fn verify_pinned(
        &mut self, _key: CodeKey, _under: CodeKey, tabled: ItemKey, _name: &[u8], entry: &[u8],
        proof: Option<blaze_tier::record::VerifiedRecordBytes<'_>>,
    ) -> Result<Option<Verdict>, RunError> {
        self.verify_entry(tabled, entry, proof)
    }
}

impl<'n, G: Grant, T: Typing<RecordsProgram<'n>>> Maker<'n, G, T> {
    fn verify_entry(
        &mut self, tabled: ItemKey, entry: &[u8], proof: Option<blaze_tier::record::VerifiedRecordBytes<'_>>,
    ) -> Result<Option<Verdict>, RunError> {
        if let Some(void) = self.void(tabled) {
            return Err(void);
        }
        self.construct(tabled)?;
        let Some((program, state)) = self.made.as_mut() else {
            return Err(RunError::OneBody { key: tabled, why: "the maker's program was not made (make_one.rs `Maker::verify`)" });
        };
        let verdict = match proof {
            Some(proof) => {
                let rows = EntryView::read_pinned(entry, Some(proof)).map(|view| view.reads());
                verify_instance_rows(program, &mut self.typing, state, &mut self.checks, tabled, rows)
            }
            None => verify_instance(program, &mut self.typing, state, &mut self.checks, tabled, entry),
        };
        if let Some(void) = self.void(tabled) {
            return Err(void);
        }
        verdict.map(Some)
    }
}


/// Why the record walk over `blaze run`'s records stopped.
#[derive(Debug)]
pub enum RecordWalkError {
    /// The entry's name could not be made.
    Entry(crate::symbols::SymbolError),
    /// The walk, the store or one make refused.
    Walk(WalkError<RunError>),
}

impl core::fmt::Display for RecordWalkError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            RecordWalkError::Entry(e) => write!(f, "the record walk's entry: {e}"),
            RecordWalkError::Walk(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for RecordWalkError {}

/// The most instances one record walk reaches (rule 18).
pub const MOST_WALKED: usize = 1 << 22;

#[cfg(test)]
#[path = "../../tests/front_equal/lazy_lowering.rs"]
mod lazy_lowering;

/// `blaze run`'s code records by D106: from `entry` (the program's `main`, by its checker key:
/// the command reads it from crate 0's names record) every instance reached is FOUND in `store`
/// by its key from text (`ids`) or made by `maker` and put. Returns the walk (its rows: symbol,
/// key, tabled fn, name, how) for the launcher, and the counts line.
#[cfg(any(test, feature = "testing"))]
pub fn walk_records<M: Make<Error = RunError, Grant = Fixture>>(
    entry: ItemKey,
    ids: &dyn BodyIds,
    store: &mut dyn CodeStore,
    builder: &Builder,
    producer: &ProducerId<CodeBuilder>,
    maker: &mut M,
    alloc: Alloc<'static>,
) -> Result<(Walk<'static>, Counts), RecordWalkError> {
    let mut name = guard(CapVec::new(), alloc);
    let ground = PortableTys::new_in(alloc);
    with alloc = alloc {
        crate::symbols::encode_instance_into(entry, List::EMPTY, ground.view(), &mut name.0).map_err(RecordWalkError::Entry)?;
    }
    let mut walk = Walk::new_in(alloc);
    walk.run((entry, &name.0), ids, store, builder, producer, maker, &EntryForm, MOST_WALKED).map_err(RecordWalkError::Walk)?;
    let counts = walk.counts();
    Ok((walk, counts))
}

#[cfg(test)]
mod ask_progress_tests {
    use super::{AskKey, AskProgress, CapMap, CapVec, Covariant, ask_key, build_error_ask_key, guard};
    use crate::front2::check::{MOST_PROGRESS_ROUNDS, MOST_ROUNDS};
    use crate::run::{Named, RunError, asks_again, build_error_asks_again};
    use blaze_build::BuildError;
    use blaze_typeck::{ExprId, ItemKey, Question, Shape};
    use super::{
        CheckCount, MakerState, PolyCanonStats, PolyEntryKey, SecondCheck, Typing, TypingCounts,
        decode_read_rows_in, extract_lir_direct_calls, make_instance, read_list_tail_bytes,
        walk_ty_roots, write_merged_read_trailer,
    };
    use crate::body_ids::{LirStubView, Walk, make_lir_stub_entry};
    use crate::code_records::reads::{ReadLog, ReadPlant};
    use crate::code_records::{Callee, Declared, EntryError, EntryView};
    use crate::crates::{Inputs, Toolchain};
    use crate::front2::keys::checker_of;
    use crate::front2::program::lazy::{LazyProgram, SharedLazyFront, SharedLazyFrontHandle};
    use crate::refusal::SourceFile;
    use crate::run::{NewFront, OverflowChecks, run};
    use crate::seam::FrontEnd;
    use crate::symbols::encode_instance_into;
    use blaze_code::record::Symbol;
    use blaze_emit::{Isa, Os};
    use blaze_lir::builder::{Param, Variadic};
    use blaze_lir::func::{Conv, RefKind};
    use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};
    use blaze_own::Alloc;
    use blaze_scope::names::{self, Written};
    use blaze_scope::resolve::Names;
    use blaze_surface::{Namespace, PathKind};
    use blaze_typeck::{Checked, List, Mutbl, PNode, PTy, PTys, PortableTys};

    const TEST_ISA: Isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: Os::MacOs };

    #[test]
    fn table_facts_accumulate_without_double_counting_nested_opaque_work() {
        let mut times = super::LowerBreakdown::default();
        for owner in [ItemKey(1), ItemKey(2)] {
            times.add_check(owner, crate::seam::CheckTimings {
                table_facts_ns: 32,
                fact_adts_ns: 5,
                fact_heads_ns: 12,
                fact_opaque_ns: 8,
                fact_lang_ns: 3,
                fact_objects_ns: 7,
                ..crate::seam::CheckTimings::default()
            });
        }
        assert_eq!(times.table_facts.as_nanos(), 64);
        assert_eq!(times.fact_adts.as_nanos(), 10);
        assert_eq!(times.fact_heads.as_nanos(), 24);
        assert_eq!(times.fact_opaque.as_nanos(), 16);
        assert_eq!(times.fact_lang.as_nanos(), 6);
        assert_eq!(times.fact_objects.as_nanos(), 14);
    }

    #[test]
    fn type_record_peak_tracks_the_slowest_owner_and_excludes_declarations() {
        use crate::seam::{CheckTimings, TypeRecordSource};
        let mut times = super::LowerBreakdown::default();
        for (owner, source, ns) in [
            (1, TypeRecordSource::World, 3),
            (2, TypeRecordSource::Check, 12),
            (3, TypeRecordSource::Supplied, 4),
            (4, TypeRecordSource::InlineFor, 1),
        ] {
            times.add_check(ItemKey(owner), CheckTimings {
                type_record_source: Some(source),
                type_record_ns: ns,
                rounds: if source == TypeRecordSource::Check { 3 } else { 0 },
                rounds_ns: if source == TypeRecordSource::Check { 9 } else { 0 },
                ..CheckTimings::default()
            });
        }
        times.add_check(ItemKey(5), CheckTimings::default());
        assert_eq!(times.type_record.as_nanos(), 20);
        assert_eq!(times.type_record_count, 4);
        assert_eq!(times.type_record_peak, Some(super::TypeRecordPeak {
            owner: ItemKey(2), source: TypeRecordSource::Check, ns: 12, rounds: 3, rounds_ns: 9,
        }));
    }

    struct CountingTyping {
        check_one_calls: usize,
    }
    impl<P: FrontEnd> Typing<P> for CountingTyping {
        fn check_one(&mut self, program: &mut P, key: ItemKey) -> Result<Option<(usize, Checked<'static>)>, RunError> {
            self.check_one_calls += 1;
            program.check_one(key)
        }
        fn counts(&self) -> Option<TypingCounts> {
            None
        }
    }

    fn test_item_key<'n>(names: &Names<'n>, alloc: Alloc<'_>, name: &'n str, namespace: Namespace) -> ItemKey {
        let written = Written { kind: PathKind::Plain, segments: &[name] };
        let found = names::path(names, crate::must_some(names.try_root(0), "test crate root"), namespace, written, alloc)
            .unwrap_or_else(|e| panic!("`{name}`: {e:?}"));
        checker_of(found.whole(1).unwrap_or_else(|| panic!("`{name}` whole")).key)
    }

    fn test_maker<P: FrontEnd>(program: &P, main: ItemKey, panic: blaze_build::Panic, alloc: Alloc<'static>) -> Result<MakerState, RunError> {
        MakerState::new(program, main, TEST_ISA, OverflowChecks::Off, blaze_build::UbChecks::Off, panic, alloc)
    }

    fn instance_name<'a>(item: ItemKey, args: List, ground: PTys<'_>, alloc: Alloc<'a>) -> Covariant<'a, CapVec<u8>> {
        let mut name = Covariant::new(CapVec::new(), alloc);
        with alloc = alloc {
            crate::must_ok(encode_instance_into(item, args, ground, &mut name), "encode instance");
        }
        name
    }

    #[test]
    fn verification_only_types_do_not_reach_instance_roots() {
        const SRC: &str = r#"#![feature(no_core, lang_items, blaze_verify)]
#![no_core]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
fn main() -> i32 {
    ghost let hidden = 99u64;
    ghost { let copy = hidden; }
    proof { let snapshot = hidden; }
    17i32
}
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let main = test_item_key(&names, alloc, "main", Namespace::Values);
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut program = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main), alloc), "program");
        let mut state = crate::must_ok(test_maker(&program, main, blaze_build::Panic::Unwind, alloc), "state");
        let mut checks = CheckCount::default();
        let row = crate::must_some(crate::must_ok(state.ensure(&mut program, &mut SecondCheck, main, &mut checks), "check"), "main");
        {
            let done = crate::must_some(state.core.checked.as_slice()[row].as_ref(), "checked main");
            let exec = crate::must_ok(super::published_exec(&program, row, done), "projected main");
            let view = exec.body();
            assert!(view.pats.is_empty());
            assert!(done.local_ty.is_empty());
            let blaze_typeck::Expr::Block { tail: Some(tail), .. } = view.exprs[view.root.ix()] else {
                panic!("main lost its runtime tail");
            };
            assert_eq!(program.int_lit(main, view.source_expr(tail)), Some(17));
            let mut roots = guard(CapVec::<PTy>::new(), alloc);
            let mut lists = guard(CapVec::<List>::new(), alloc);
            with alloc = alloc { super::collect_checked_ty_roots(&exec, &mut roots.0, &mut lists.0); }
            let types = done.types.view();
            assert!(roots.0.iter().any(|&t| matches!(types.node(t), Ok(PNode::Int(blaze_typeck::IntTy::I32)))));
            assert!(roots.0.iter().all(|&t| !matches!(types.node(t), Ok(PNode::Uint(blaze_typeck::UintTy::U64)))));
        }
        let mut entry = Covariant::new(CapVec::<u8>::new(), alloc);
        let name = instance_name(main, List::EMPTY, PTys::EMPTY, alloc);
        make_instance(&mut program, &mut SecondCheck, &mut state, &mut checks, main, &name, &mut entry)
            .unwrap_or_else(|e| panic!("make projected main: {e}"));
        assert!(!entry.is_empty());
    }

    #[test]
    fn two_callers_reuse_generic_references_without_changing_entry_bytes() {
        const SRC: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
#[inline(never)] fn id<T>(value: T) -> T { value }
fn other() -> u64 { id(3u64) }
fn first() -> i32 { id(1i32) }
fn main() -> i32 { id(2i32) }
"#;
        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let main = test_item_key(&names, alloc, "main", Namespace::Values);
        let first = test_item_key(&names, alloc, "first", Namespace::Values);
        let other = test_item_key(&names, alloc, "other", Namespace::Values);
        let compile = |warm: bool| {
            let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
            let mut program = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main), alloc), "program");
            let mut state = crate::must_ok(test_maker(&program, main, blaze_build::Panic::Unwind, alloc), "state");
            let mut checks = CheckCount::default();
            let mut entry = Covariant::new(CapVec::new(), alloc);
            for key in [other, first, main] {
                if !warm && key != main {
                    continue;
                }
                entry.clear();
                let name = instance_name(key, List::EMPTY, PTys::EMPTY, alloc);
                make_instance(&mut program, &mut SecondCheck, &mut state, &mut checks, key, &name, &mut entry)
                    .unwrap_or_else(|e| panic!("make: {e}"));
                let cache = state.core.work.query_cache.borrow();
                let distinct = if warm && key != other { 2 } else { 1 };
                assert_eq!(cache.resolve_reads.len(), distinct, "one recorded generic answer per instantiation");
                assert_eq!(cache.refs.names.len(), distinct, "one encoded callee per instantiation");
            }
            entry
        };
        assert_eq!(compile(false).as_slice(), compile(true).as_slice());
    }

    fn walk_main<'a>(main: ItemKey, most: usize, alloc: Alloc<'a>) -> Walk<'a> {
        let mut walk = Walk::new_in(alloc);
        let main_name = instance_name(main, List::EMPTY, PTys::EMPTY, alloc);
        crate::must_ok(walk.root::<&str>((main, main_name.as_slice()), most), "root main");
        walk
    }

    fn declared_instances<'a, 'b>(view: &EntryView<'b>, alloc: Alloc<'a>) -> Result<Covariant<'a, CapVec<Declared<'b>>>, EntryError> {
        let mut declared = Covariant::new(CapVec::new(), alloc);
        view.each_declared(
            |d| {
                with alloc = alloc { declared.push(d); }
                Ok(())
            },
            |e| e,
        )?;
        Ok(declared)
    }

    #[test]
    fn lazy_static_outcome_distinguishes_rust_value_from_foreign_kind() {
        let files = [SourceFile {
            path: "src/main.rs",
            text: "#![feature(no_core, lang_items)]
#![no_core]
#[lang = \"sized\"]
trait Sized {}
#[lang = \"copy\"]
trait Copy {}
impl Copy for i32 {}
static LOCAL: i32 = 42;
unsafe extern \"C\" { static mut FOREIGN: i32; }
fn main() -> i32 { 0 }
",
        }];
        let alloc = blaze_own::testing::heap().alloc();
        let toolchain = Toolchain::none(alloc);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::On };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &toolchain, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &toolchain).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let value_key = |name| test_item_key(&names, alloc, name, Namespace::Values);
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut lazy = LazyProgram::new(&names, &frame, &files, Some(value_key("main")), alloc).unwrap_or_else(|e| panic!("lazy: {e}"));
        let local = value_key("LOCAL");
        let foreign = value_key("FOREIGN");

        // Verify the same contract during evaluation and when both kinds are already cached.
        for _ in 0..2 {
            let made = lazy.make_static_value(local).unwrap_or_else(|e| panic!("make LOCAL: {e}"));
            let super::StaticMade::Rust { kind, value } = made else {
                panic!("expected a Rust static with its evaluated datum");
            };
            assert!(!kind.mutable);
            assert_eq!(value.allocs[0].bytes.as_slice(), &42i32.to_le_bytes());

            let made = lazy.make_static_value(foreign).unwrap_or_else(|e| panic!("make FOREIGN: {e}"));
            let super::StaticMade::Foreign { kind } = made else {
                panic!("expected a foreign static with its declaration kind");
            };
            assert!(kind.mutable);
        }
    }

    #[test]
    fn ask_progress_allows_forward_progress_and_caps_stuck_loops() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut progressing = AskProgress::new_in(alloc);
        for r in 0..400u128 {
            let key = AskKey::Question(Question::ImplsOf(ItemKey(1), Shape::Adt(ItemKey(r + 1))));
            assert!(progressing.allow_key(Some(key)), "distinct ImplsOf round {r} must be allowed past MOST_ROUNDS");
        }
        assert!(400 > MOST_ROUNDS && 400 < MOST_PROGRESS_ROUNDS);

        let mut stuck = AskProgress::new_in(alloc);
        let repeated = AskKey::Question(Question::ImplsOf(ItemKey(1), Shape::Adt(ItemKey(42))));
        let mut allowed = 0u32;
        while stuck.allow_key(Some(repeated)) {
            allowed += 1;
        }
        assert_eq!(allowed, MOST_ROUNDS, "a stuck loop repeating one ImplsOf stops at MOST_ROUNDS");

        let mut ceiling = AskProgress::new_in(alloc);
        let mut total = 0u32;
        while ceiling.allow_key(Some(AskKey::Adt(ItemKey(u128::from(total) + 1)))) {
            total += 1;
        }
        assert_eq!(total, MOST_PROGRESS_ROUNDS, "even distinct keys stop at MOST_PROGRESS_ROUNDS");
    }

    #[test]
    fn missing_record_asks_again_and_tracks_adt_ask_key() {
        let item = ItemKey(0xDEAD_BEEF);
        let named = || Named { path: "test::f".into(), at: crate::front_words::At { file: 0, place: 0 } };
        let missing = BuildError::MissingRecord { item };
        assert!(build_error_asks_again(&missing));
        assert_eq!(build_error_ask_key(&missing), Some(AskKey::Adt(item)));

        let as_build = RunError::Build { function: named(), error: BuildError::MissingRecord { item }, range: None };
        assert!(asks_again(&as_build));
        assert_eq!(ask_key(&as_build), Some(AskKey::Adt(item)));

        let as_refused = RunError::ItemRefused { function: named(), error: BuildError::MissingRecord { item }, item, path: None };
        assert!(asks_again(&as_refused));
        assert_eq!(ask_key(&as_refused), Some(AskKey::Adt(item)));

        let non_retryable = RunError::ItemRefused {
            function: named(),
            error: BuildError::NoStatic { expr: ExprId(0), item },
            item,
            path: None,
        };
        assert!(!asks_again(&non_retryable));
        assert_eq!(ask_key(&non_retryable), None);
    }

    #[test]
    fn const_at_ask_key_tracks_adt_row_and_const_need() {
        use super::const_at_ask_key;
        use crate::front2::const_at::{ConstAtRefusal, ConstAtWhy, ConstNeed};
        use crate::front2::consts::ConstFail;

        let need = ConstNeed::Item(ItemKey(0x1234));
        let adt = ItemKey(0xABCD);
        let adt_refusal = ConstAtRefusal {
            need,
            why: ConstAtWhy::Eval(ConstFail::AdtRow { item: ItemKey(0x1234), adt, why: "unmade".into() }),
        };
        assert_eq!(const_at_ask_key(&adt_refusal), Some(AskKey::Adt(adt)));

        let other_refusal = ConstAtRefusal { need, why: ConstAtWhy::NoEvaluator };
        assert_eq!(const_at_ask_key(&other_refusal), Some(AskKey::ConstNeed(need)));
    }

    /// The verifier's re-checks (`verify_instance`, `verify_held`): only an item GONE today
    /// (`LazyRefusal::NotFound`) reads as "absent" (the entry stale); every other refusal is
    /// surfaced as the error it is, never read as Stale. The cause removed (NotFound in place of
    /// the refusal) brings the absence back.
    #[test]
    fn verify_recheck_surfaces_errors_and_reads_only_gone_as_absent() {
        use super::unless_gone;
        use crate::front2::program::Front2Refusal;
        use crate::front2::program::lazy::LazyRefusal;
        let key = ItemKey(0xF00D);
        let gone = RunError::Front2(Front2Refusal::Lazy(LazyRefusal::NotFound { key, krate: "c".into(), searched: "its items".into() }));
        assert!(matches!(unless_gone::<u8>(Err(gone)), Ok(None)), "an item gone today is absent: the entry is stale");
        let refused = RunError::Front2(Front2Refusal::Lazy(LazyRefusal::AskedTwice { key }));
        assert!(
            matches!(unless_gone::<u8>(Err(refused)), Err(RunError::Front2(Front2Refusal::Lazy(LazyRefusal::AskedTwice { .. })))),
            "a refusal that is not 'gone' must surface, not read as stale"
        );
        let unmade = RunError::Build { function: Named { path: "test::f".into(), at: crate::front_words::At { file: 0, place: 0 } }, error: BuildError::MissingRecord { item: key }, range: None };
        assert!(matches!(unless_gone::<u8>(Err(unmade)), Err(RunError::Build { .. })), "a need must surface as a need");
        assert!(matches!(unless_gone(Ok::<u8, RunError>(7)), Ok(Some(7))));
    }

    /// dedup-1127 (blaze-hash's `fnv::tests::parts_hash_as_the_whole_at_32_bits`, blaze-emit's
    /// variadic test): a found entry's read list, asked again, noted an impl question about a
    /// nominal type whose key today's names hold no item for, and the ask-again's refusal
    /// (`Asked { ImplQuestion { NoLibraryKey } }`) stopped the whole suite. That type is gone
    /// today: the entry is stale and made again. Another impl-question refusal (a shape no
    /// table row is written at) stays the instance's error. Removing the `NoLibraryKey` arm of
    /// `unless_gone` fails the first assert.
    #[test]
    fn verify_reads_an_impl_question_about_a_type_gone_today_as_stale() {
        use super::unless_gone;
        use crate::front2::buckets::ImplQuestionError;
        use crate::front2::check::CheckFail;
        use crate::front2::program::Front2Refusal;
        let owner = ItemKey(0x21EE);
        let asked = |error: ImplQuestionError| {
            RunError::Front2(Front2Refusal::Asked { function: "<impl<A: Step> Iterator for ops::RangeInclusive<A>>::next".into(), error: CheckFail::ImplQuestion { owner, error } })
        };
        let gone = asked(ImplQuestionError::NoLibraryKey { of: "the nominal type an impl question is about", key: ItemKey(0xEFC7) });
        assert!(matches!(unless_gone::<bool>(Err(gone)), Ok(None)), "a type no crate of today's program holds: the entry is stale");
        let shape = asked(ImplQuestionError::AskedShape { shape: blaze_typeck::Shape::Param });
        assert!(
            matches!(unless_gone::<bool>(Err(shape)), Err(RunError::Front2(Front2Refusal::Asked { error: CheckFail::ImplQuestion { error: ImplQuestionError::AskedShape { .. }, .. }, .. }))),
            "an impl question refused for another reason is the instance's error, never stale"
        );
    }

    #[test]
    fn func_needs_soft_float_skips_ordinary_lir_and_detects_f16_f128() {
        use super::func_needs_soft_float;
        use blaze_lir::builder::{Param, Variadic};
        use blaze_lir::func::Conv;
        use blaze_lir::{BlockKind, Builder, Flags, Full, Op, Ty};

        let alloc = blaze_own::testing::heap().alloc();
        let make_binary = |ty: Ty, op: Op| {
            let mut b = Builder::<blaze_own::Alloc<'static>, Full>::new_in(64, alloc);
            let p = Param::of(ty);
            let sig = b.sig(Conv::C, Variadic::No, &[p, p], &[p]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let (x, y) = (b.param(ty), b.param(ty));
            let res = b.binary(op, Flags::NONE, x, y);
            b.ret(&[res]);
            crate::must_ok(b.finish_checked(), "valid LIR")
        };

        let plain_i64 = make_binary(Ty::I64, Op::Add);
        assert!(!func_needs_soft_float(&plain_i64.view()), "i64 arithmetic must not trigger lazy compiler_builtins lookup");

        let plain_f64 = make_binary(Ty::F64, Op::Fadd);
        assert!(!func_needs_soft_float(&plain_f64.view()), "f64 arithmetic must not trigger lazy compiler_builtins lookup");

        let quad = make_binary(Ty::F128, Op::Fadd);
        assert!(func_needs_soft_float(&quad.view()), "f128 arithmetic must trigger lazy compiler_builtins lookup");

        let half = make_binary(Ty::F16, Op::Fadd);
        assert!(func_needs_soft_float(&half.view()), "f16 arithmetic must trigger lazy compiler_builtins lookup");
    }

    #[test]
    fn completed_scans_are_scoped_to_the_registered_body() {
        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile {
            path: "src/main.rs",
            text: "#![feature(no_core, lang_items)]\n#![no_core]\n#[lang = \"sized\"] trait Sized {}\n#[lang = \"copy\"] trait Copy {}\nfn middle() -> i32 { 1 }\nfn main() -> i32 { 0 }",
        }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let main = test_item_key(&names, alloc, "main", Namespace::Values);
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut program = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main), alloc), "program");
        let mut state = crate::must_ok(test_maker(&program, main, blaze_build::Panic::Unwind, alloc), "state");
        let mut checks = CheckCount::default();
        let mut typing = CountingTyping { check_one_calls: 0 };
        let row = crate::must_some(crate::must_ok(state.core.try_ensure(&mut program, &mut typing, main, &mut checks, alloc), "speculative ensure"), "main row");
        assert!(state.core.body_scans.as_slice()[row].owners_complete);
        let instance = blaze_build::Instance { item: main, args: List::EMPTY };
        for _ in 0..2 {
            assert!(matches!(super::pull_constants(&mut program, &mut state.core, row, instance, alloc), Ok(super::PullStep::Done)));
            assert!(state.core.body_scans.as_slice()[row].no_const_sites);
        }
        let malformed = blaze_build::Instance { args: List { start: u32::MAX, len: 1 }, ..instance };
        assert!(matches!(
            super::pull_constants(&mut program, &mut state.core, row, malformed, alloc),
            Err(RunError::Build { error: BuildError::Malformed { .. }, .. })
        ));
        assert_eq!(crate::must_ok(state.ensure(&mut program, &mut typing, main, &mut checks), "reuse"), Some(row));
        let body = crate::must_some(state.core.checked.as_mut_slice()[row].take(), "checked main");
        crate::must_ok(state.core.register_checked_row(&program, main, row, body, &mut checks), "replace body");
        assert!(!state.core.body_scans.as_slice()[row].owners_complete);
        assert!(!state.core.body_scans.as_slice()[row].no_const_sites);
        assert_eq!(crate::must_ok(state.ensure(&mut program, &mut typing, main, &mut checks), "fresh walk"), Some(row));
        assert!(state.core.body_scans.as_slice()[row].owners_complete);
        assert_eq!(typing.check_one_calls, 1);

        // Simulate a speculative walk that checked the intermediate owner
        // before the innermost owner refused. Neither walk may skip that edge.
        let middle = test_item_key(&names, alloc, "middle", Namespace::Values);
        let mid = crate::must_some(crate::must_ok(state.core.ensure_one(&mut program, &mut typing, middle, &mut checks), "check middle"), "middle row");
        let missing = ItemKey(7);
        for (key, index, owner) in [(main, row, middle), (middle, mid, missing)] {
            let mut body = crate::must_some(state.core.checked.as_mut_slice()[index].take(), "checked body");
            body.inferred_output = Some(crate::must_ok(body.types.intern(PNode::Closure { owner, ordinal: 0, args: List::EMPTY }), "closure"));
            crate::must_ok(state.core.register_checked_row(&program, key, index, body, &mut checks), "replace owner");
        }
        with alloc = alloc {
            let refusal = RunError::OneBody { key: missing, why: "nested owner" };
            assert!(state.core.failed.insert(missing, super::FailedEnsure::Pending(refusal)).is_none());
        }
        assert!(state.core.try_ensure(&mut program, &mut typing, main, &mut checks, alloc).is_err());
        assert!(!state.core.body_scans.as_slice()[row].owners_complete);
        assert!(matches!(state.ensure(&mut program, &mut typing, main, &mut checks),
            Err(RunError::OneBody { key, .. }) if key == missing));
        assert_eq!(typing.check_one_calls, 2);
    }

    #[test]
    fn speculative_ensure_records_and_replays_first_refusal_without_retry() {
        use crate::front2::program::Front2Refusal;
        use crate::front2::program::lazy::LazyRefusal;

        const SRC: &str = "#![feature(no_core, lang_items)]
#![no_core]

#[lang = \"sized\"]
trait Sized {}

#[lang = \"copy\"]
trait Copy {}

const BAD: i32 = 1 / 0;

fn bad_fn() -> i32 {
    BAD
}

fn main() -> i32 {
    0
}
";

        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = crate::run::NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::On };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let value_key = |name| test_item_key(&names, alloc, name, Namespace::Values);
        let main_key = value_key("main");
        let bad_key = value_key("bad_fn");

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut lazy = LazyProgram::new(&names, &frame, &files, Some(main_key), alloc).unwrap_or_else(|e| panic!("lazy: {e}"));
        let mut state = test_maker(&lazy, main_key, blaze_build::Panic::Unwind, alloc).unwrap_or_else(|e| panic!("maker state: {e}"));
        let mut typing = CountingTyping { check_one_calls: 0 };
        let mut checks = CheckCount::default();

        // 1. Speculative `try_ensure` invokes `check_one` once, records the refusal, and does not propagate it.
        assert!(state.core.try_ensure(&mut lazy, &mut typing, bad_key, &mut checks, alloc).is_err());
        assert_eq!(typing.check_one_calls, 1, "first speculative ensure calls check_one once");

        // 2. A second speculative `try_ensure` short-circuits with zero retry.
        assert!(state.core.try_ensure(&mut lazy, &mut typing, bad_key, &mut checks, alloc).is_err());
        assert_eq!(typing.check_one_calls, 1, "second speculative ensure must not retry check_one");

        // 3. First non-speculative `ensure` replays the exact original typed refusal with zero retry.
        let first_err = crate::must_err(state.ensure(&mut lazy, &mut typing, bad_key, &mut checks), "non-speculative ensure must replay recorded refusal");
        assert_eq!(typing.check_one_calls, 1, "non-speculative ensure must not call check_one a second time");
        assert!(
            matches!(first_err, RunError::Front2(Front2Refusal::Lazy(LazyRefusal::Const { .. }))),
            "expected original LazyRefusal::Const, got: {first_err}"
        );
        let first_shown = std::format!("{first_err}");

        // 4. Any further non-speculative `ensure` on a shared MakerState still replays the original refusal with zero retry.
        let second_err = crate::must_err(state.ensure(&mut lazy, &mut typing, bad_key, &mut checks), "repeated ensure must still fail");
        assert_eq!(typing.check_one_calls, 1, "repeated ensure must never retry check_one");
        assert!(
            matches!(second_err, RunError::PriorEnsureFailure { key, .. } if key == bad_key),
            "expected PriorEnsureFailure, got: {second_err}"
        );
        assert_eq!(std::format!("{second_err}"), first_shown, "replayed message must preserve the original refusal verbatim");
    }

    #[test]
    fn post_lir_identity_preserves_abi_frame_and_immediates() {
        let alloc = blaze_own::testing::heap().alloc();
        let names = super::InstanceNames { funcs: &[], statics: &[], c_statics: &[], vtables: &[], tls: &[] };
        let identity = |abi, ty, align, value| {
            let mut b = Builder::<Alloc<'_>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(ty)]);
            b.set_signature(sig);
            let _slot = b.slot(8, align, blaze_lir::func::SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let result = b.iconst(ty, value);
            b.ret(&[result]);
            let func = crate::must_ok(b.finish_verified(), "finish verified");
            crate::must_ok(super::post_lir_key(
                blaze_ids::ContentId([abi; 32]), func.verified(), &names, &[], &[], &[],
                || Named { path: "test::constant".into(), at: crate::front_words::At { file: 0, place: 0 } }, alloc,
            ), "post-LIR key")
        };
        let canonical = identity(1, Ty::I32, 2, 42);
        assert_eq!(canonical, identity(1, Ty::I32, 2, 42));
        assert_ne!(canonical, identity(2, Ty::I32, 2, 42));
        assert_ne!(canonical, identity(1, Ty::I64, 2, 42));
        assert_ne!(canonical, identity(1, Ty::I32, 3, 42));
        assert_ne!(canonical, identity(1, Ty::I32, 2, 43));
    }

    #[test]
    fn extract_lir_direct_calls_captures_call_invoke_tailcall_and_skips_func_addr_and_c() {
        let alloc = blaze_own::testing::heap().alloc();
        let sym_call = Symbol([0x33; 32]);
        let sym_invoke = Symbol([0x11; 32]);
        let sym_tail = Symbol([0x22; 32]);
        let sym_fnptr = Symbol([0x44; 32]);

        let mut b = Builder::<blaze_own::Alloc<'_>, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let r_call = b.reference(RefKind::Func, 0);
        let r_invoke = b.reference(RefKind::Func, 1);
        let r_tail = b.reference(RefKind::Func, 2);
        let r_fnptr = b.reference(RefKind::Func, 3);
        let r_c = b.reference(RefKind::Func, 4);

        let entry = b.create_block(BlockKind::Normal);
        let cont = b.create_block(BlockKind::Cold);
        let lpad = b.create_block(BlockKind::Cleanup);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let _fp = b.func_addr(r_fnptr);
        let _also_called = b.func_addr(r_call);
        let y0 = b.call(Flags::NONE, r_c, sig, &[x]);
        let y1 = b.call(Flags::NONE, r_call, sig, &[y0]);
        let y2 = b.invoke(Flags::NONE, r_invoke, sig, &[y1], cont, lpad);
        b.begin(cont);
        b.tail_call(Flags::NONE, r_tail, sig, &[y2]);
        b.begin(lpad);
        let ex = b.param(Ty::PTR);
        b.resume(ex);
        let func = crate::must_ok(b.finish_verified(), "valid LIR");

        let funcs = [
            Callee::Symbol(sym_call),
            Callee::Symbol(sym_invoke),
            Callee::Symbol(sym_tail),
            Callee::Symbol(sym_fnptr),
            Callee::C("malloc"),
        ];
        let extracted = extract_lir_direct_calls(func.view(), &funcs, super::DirectCalls::All, alloc);
        let normal = extract_lir_direct_calls(func.view(), &funcs, super::DirectCalls::Normal, alloc);
        assert_eq!(normal.as_slice(), &[sym_invoke.0, sym_call.0]);
        let identity = |targets: &[Callee<'_>]| {
            let names = super::InstanceNames { funcs: targets, statics: &[], c_statics: &[], vtables: &[], tls: &[] };
            crate::must_ok(super::post_lir_key(
                blaze_ids::ContentId([7; 32]), func.verified(), &names, &[], &[], &[],
                || Named { path: "test::edges".into(), at: crate::front_words::At { file: 0, place: 0 } }, alloc,
            ), "post-LIR key")
        };
        let key = identity(&funcs);
        assert_eq!(key, identity(&funcs));
        for i in 0..funcs.len() {
            let mut other = funcs;
            other[i] = if i == 4 { Callee::C("calloc") } else { Callee::Symbol(Symbol([0xaa; 32])) };
            assert_ne!(key, identity(&other), "resolved relocation {i} is part of the emission input");
        }
        let taken = crate::must_ok(super::address_uses(func.view(), funcs.len(), alloc), "address uses");
        assert_eq!(taken.as_slice(), &[true, false, false, true, false]);
        assert!(matches!(
            super::address_uses(func.view(), 3, alloc),
            Err(BuildError::Malformed { what: "LIR function address outside the instance directory" })
        ));
        assert_eq!(
            extracted.as_slice(),
            &[sym_invoke.0, sym_tail.0, sym_call.0],
            "must capture sorted Call, Invoke, and TailCall symbols while excluding FuncAddr and C"
        );

        // The verifier reads the same questions and digests directly from the stub.
        let log = ReadLog::new(ReadPlant::None, alloc);
        log.ask_foreign_fn(ItemKey(0xAA), Some("puts"));
        let mut ground = blaze_typeck::PortableTys::new_in(alloc);
        let read_list = crate::must_ok(log.seal(&mut ground, alloc), "seal reads");
        let mut dc = extracted;
        let stub_bytes = crate::must_ok(make_lir_stub_entry(&mut [], &[], &[], &mut dc, &mut [], &read_list, alloc), "encode stub");
        let rows = crate::must_ok(super::entry_read_rows(stub_bytes.as_slice()), "read stub");
        assert!(rows.map(|row| crate::must_ok(row, "valid row")).eq(read_list.rows()));
    }

    #[test]
    fn walk_ty_roots_ignores_unrelated_adts_and_fndefs_in_shared_arena() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut store_tys = PortableTys::new_in(alloc);

        // Unrelated foreign-crate ADTs and FnDefs interned earlier into the shared `Store.tys`.
        let foreign_adt_a = ItemKey(0xDEAD_0001);
        let foreign_adt_b = ItemKey(0xDEAD_0002);
        let foreign_fn = ItemKey(0xDEAD_0003);
        let _foreign_a_ty = crate::must_ok(store_tys.intern(PNode::Adt(foreign_adt_a, List::EMPTY)), "intern foreign_a");
        let _foreign_b_ty = crate::must_ok(store_tys.intern(PNode::Adt(foreign_adt_b, List::EMPTY)), "intern foreign_b");
        let param0 = crate::must_ok(store_tys.intern(PNode::Param(0)), "intern param0");
        let param0_list = crate::must_ok(store_tys.intern_list(&[param0]), "intern param0 list");
        let _foreign_fn_ty = crate::must_ok(store_tys.intern(PNode::FnDef(foreign_fn, param0_list)), "intern foreign_fn");

        // Genuine `Option<T>::take` signature types: `(&mut Option<T>) -> Option<T>`.
        let option_adt = ItemKey(0xC0DE_0001);
        let inner_field_adt = ItemKey(0xC0DE_0002);
        let replace_fn = ItemKey(0xC0DE_0003);
        let option_t = crate::must_ok(store_tys.intern(PNode::Adt(option_adt, param0_list)), "intern Option<T>");
        let mut_ref_option = crate::must_ok(store_tys.intern(PNode::Ref(Mutbl::Mut, option_t)), "intern &mut Option<T>");
        let inner_field_ty = crate::must_ok(store_tys.intern(PNode::Adt(inner_field_adt, List::EMPTY)), "intern inner_field");
        let ptr_inner = crate::must_ok(store_tys.intern(PNode::Ptr(Mutbl::Not, inner_field_ty)), "intern *const Inner");
        let replace_fn_ty = crate::must_ok(store_tys.intern(PNode::FnDef(replace_fn, param0_list)), "intern replace");

        let view = store_tys.view();

        // 1. Signature walk (`sig.inputs`, `sig.output`) must find ONLY `option_adt`.
        let mut sig_adts = guard(CapVec::new(), alloc);
        walk_ty_roots(view, &[mut_ref_option, option_t], &[], alloc, |node| {
            if let PNode::Adt(k, _) = node {
                with alloc = alloc { sig_adts.0.push(k); }
            }
        });
        assert_eq!(sig_adts.0.as_slice(), &[option_adt], "sig walk must ignore unrelated ADTs in Store.tys");

        // 2. ADT field walk (`adt.fields`) must find ONLY `inner_field_adt`.
        let mut field_adts = guard(CapVec::new(), alloc);
        walk_ty_roots(view, &[ptr_inner], &[], alloc, |node| {
            if let PNode::Adt(k, _) = node {
                with alloc = alloc { field_adts.0.push(k); }
            }
        });
        assert_eq!(field_adts.0.as_slice(), &[inner_field_adt], "field walk must ignore unrelated ADTs in Store.tys");

        // 3. Body root walk must find ONLY `replace_fn` and `option_adt`, never `foreign_fn` / `foreign_adt_*`.
        let mut body_fns = guard(CapVec::new(), alloc);
        let mut body_adts = guard(CapVec::new(), alloc);
        let body_roots: [PTy; 2] = [replace_fn_ty, mut_ref_option];
        walk_ty_roots(view, &body_roots, &[], alloc, |node| {
            if let PNode::FnDef(k, _) = node {
                with alloc = alloc { body_fns.0.push(k); }
            } else if let PNode::Adt(k, _) = node {
                with alloc = alloc { body_adts.0.push(k); }
            }
        });
        assert_eq!(body_fns.0.as_slice(), &[replace_fn], "body walk must ignore unrelated FnDefs in Store.tys");
        assert_eq!(body_adts.0.as_slice(), &[option_adt], "body walk must ignore unrelated ADTs in Store.tys");
    }

    #[test]
    fn poly_entry_read_list_split_and_merge_round_trips() {
        let stats = PolyCanonStats::default();
        assert_eq!(stats.generic_calls, 0);
        assert_eq!(stats.canonicalized_calls, 0);
        assert_eq!(stats.shared_hits, 0);
        assert_eq!(stats.unique_instances, 0);

        let cold = PolyEntryKey {
            variant: 0, capture: None, item: ItemKey(1), shape_key: super::PolyShapeKey(blaze_ids::ContentId([0x11; 32])),
            opt_tier: super::OptTier::Cold,
        };
        assert_ne!(cold, PolyEntryKey { variant: 2, ..cold });

        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = blaze_typeck::PortableTys::new_in(alloc);

        let canon_log = ReadLog::new(ReadPlant::None, alloc);
        canon_log.ask_foreign_fn(ItemKey(0x10), Some("alpha"));
        canon_log.ask_foreign_fn(ItemKey(0x30), Some("gamma"));
        let canon_list = crate::must_ok(canon_log.seal(&mut ground, alloc), "seal canon reads");

        let extra_log = ReadLog::new(ReadPlant::None, alloc);
        extra_log.ask_foreign_fn(ItemKey(0x20), Some("beta"));
        extra_log.ask_foreign_fn(ItemKey(0x30), Some("gamma"));
        let extra_list = crate::must_ok(extra_log.seal(&mut ground, alloc), "seal extra reads");

        let stub_bytes = crate::must_ok(make_lir_stub_entry(&mut [], &[], &[], &mut [], &mut [], &canon_list, alloc), "encode stub");
        let tail_len = crate::must_some(read_list_tail_bytes(&canon_list), "tail len");
        let prefix_len = crate::must_some(stub_bytes.len().checked_sub(tail_len), "prefix len");
        let decoded = crate::must_some(decode_read_rows_in(&stub_bytes[prefix_len..], alloc), "decode read tail");
        assert_eq!(decoded.len(), 2);

        let mut merged_stub = with alloc = alloc {
            Covariant::new(CapVec::from_slice(&stub_bytes[..prefix_len]), alloc)
        };
        crate::must_ok(with alloc = alloc {
            write_merged_read_trailer(super::poly_read_rows(decoded.as_slice()), &extra_list, &mut merged_stub)
        }, "write merged reads");

        let stub_view = crate::must_ok(LirStubView::read(merged_stub.as_slice()), "merged stub valid");
        assert_eq!(stub_view.reads_count(), 3, "union of {{0x10, 0x30}} and {{0x20, 0x30}} has 3 rows");
        assert_eq!(crate::must_ok(super::entry_read_rows(merged_stub.as_slice()), "read merged stub").count(), 3);

        let conflicting = ReadLog::new(ReadPlant::None, alloc);
        conflicting.ask_foreign_fn(ItemKey(0x30), Some("different"));
        let other = crate::must_ok(conflicting.seal(&mut ground, alloc), "seal");
        let result = with alloc = alloc {
            write_merged_read_trailer(super::poly_read_rows(decoded.as_slice()), &other, &mut merged_stub)
        };
        assert!(matches!(result, Err(super::CodeRecordError::Reads(
            super::ReadsError::TwoAnswers { item: ItemKey(0x30), .. }
        ))));
    }

    #[test]
    fn fn_ptr_shim_tables_canonically_across_callers_without_two_tabled() {
        use blaze_typeck::LangItem;

        const SRC: &str = r#"#![feature(no_core, lang_items, unboxed_closures, rustc_attrs)]
#![no_core]
#![no_main]

#[lang = "pointee_sized"]
trait PointeeSized {}

#[lang = "meta_sized"]
trait MetaSized: PointeeSized {}

#[lang = "sized"]
trait Sized: MetaSized {}

#[lang = "copy"]
trait Copy {}

#[lang = "tuple_trait"]
trait Tuple {}

#[lang = "fn_once"]
#[rustc_paren_sugar]
trait FnOnce<Args: Tuple> {
    #[lang = "fn_once_output"]
    type Output;
    extern "rust-call" fn call_once(self, args: Args) -> Self::Output;
}

#[lang = "fn_mut"]
#[rustc_paren_sugar]
trait FnMut<Args: Tuple>: FnOnce<Args> {
    extern "rust-call" fn call_mut(&mut self, args: Args) -> Self::Output;
}

#[lang = "fn"]
#[rustc_paren_sugar]
trait Fn<Args: Tuple>: FnMut<Args> {
    extern "rust-call" fn call(&self, args: Args) -> Self::Output;
}

#[lang = "panic_cannot_unwind"]
fn panic_cannot_unwind() -> ! {
    loop {}
}

fn add_one(x: u32) -> u32 {
    x + 1
}

fn call_a<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 {
    FnOnce::call_once(f, (x,))
}

fn call_b<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 {
    FnOnce::call_once(f, (x,))
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let f1: fn(u32) -> u32 = add_one;
    let f2: fn(u32) -> u32 = add_one;
    (call_a(f1, 10) + call_b(f2, 20)) as i32
}
"#;

        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let value_key = |name| test_item_key(&names, alloc, name, Namespace::Values);
        let main_key = value_key("main");
        let call_a_key = value_key("call_a");
        let call_b_key = value_key("call_b");

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut lazy = LazyProgram::new(&names, &frame, &files, Some(main_key), alloc).unwrap_or_else(|e| panic!("lazy: {e}"));
        let call_once_key = crate::must_some(lazy.lang_trait_fn(LangItem::FnOnce, "call_once"), "FnOnce::call_once lang item");
        let mut state = test_maker(&lazy, main_key, blaze_build::Panic::Unwind, alloc).unwrap_or_else(|e| panic!("maker state: {e}"));
        let mut typing = SecondCheck;
        let mut checks = CheckCount::default();

        let mut walk = walk_main(main_key, 64, alloc);

        let mut shim_declarers = guard(CapVec::new(), alloc);
        let mut shim_row: Option<usize> = None;
        let mut built_shim = false;
        let mut row = 0usize;
        while row < walk.len() {
            let tabled = walk.tabled(row);
            let mut entry = Covariant::new(CapVec::new(), alloc);
            make_instance(&mut lazy, &mut typing, &mut state, &mut checks, tabled, walk.name(row), &mut entry)
                .unwrap_or_else(|e| panic!("make_instance row {row} (tabled {tabled:?}): {e}"));
            if tabled == call_once_key {
                built_shim = true;
            }
            let view = EntryView::read(entry.as_slice()).unwrap_or_else(|e| panic!("EntryView row {row}: {e:?}"));
            let declared = declared_instances(&view, alloc).unwrap_or_else(|e| panic!("each_declared row {row}: {e:?}"));
            for decl in declared.iter() {
                let target_row = walk
                    .root::<&str>((decl.tabled, decl.name), 64)
                    .unwrap_or_else(|e| panic!("walk.root must not fail with TwoTabled (declarer {tabled:?}): {e}"));
                let decl_item = ItemKey(u128::from_le_bytes(crate::must_ok(decl.name[..16].try_into(), "item key bytes")));
                if decl_item == call_once_key {
                    assert_eq!(
                        decl.tabled, call_once_key,
                        "fn-pointer FnOnce::call_once shim declared by {tabled:?} must table at FnOnce::call_once"
                    );
                    with alloc = alloc { shim_declarers.0.push(tabled); }
                    if let Some(prev) = shim_row {
                        assert_eq!(target_row, prev, "both callers must converge on one Walk row");
                    } else {
                        shim_row = Some(target_row);
                    }
                }
            }
            row += 1;
        }
        assert!(shim_declarers.0.contains(&call_a_key), "call_a must declare the fn-pointer shim");
        assert!(shim_declarers.0.contains(&call_b_key), "call_b must declare the fn-pointer shim");
        assert!(built_shim, "make_instance must build the canonically tabled FnOnce::call_once fn-pointer shim");

        let exit = run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared())
            .unwrap_or_else(|e| panic!("run: {e}"));
        assert_eq!(exit, 32);
    }

    #[test]
    fn allow_interproc_poly_gate_is_deterministic_by_sink_and_shared_front() {
        use super::{
            BuildSink, BuiltLir, EmitMode, EntryLirCapture, InterprocPolyMode, interproc_poly_mode_for,
        };

        let alloc = blaze_own::testing::heap().alloc();
        let shared = blaze_own::testing::heap().shared();
        let machine = blaze_tier::Machine {
            arch: blaze_tier::Arch::Arm64,
            os: blaze_tier::Os::MacOs,
            features: blaze_tier::Machine::LSE,
        };
        let mut entry = Covariant::new(CapVec::new(), alloc);
        let mut captured: Option<blaze_own::Vec<u8, blaze_own::SharedAlloc<'static>>> = None;
        let mut lir_out: Option<BuiltLir<blaze_own::Alloc<'_>>> = None;

        {
            let sink = BuildSink::<blaze_own::Alloc<'_>>::Entry { entry: &mut entry, lir_capture: None, wave: None };
            assert_eq!(
                interproc_poly_mode_for(&sink, false, true),
                InterprocPolyMode::Full,
                "single-worker non-LIR-capture Entry with allow_full_bfs enables Full interprocedural poly"
            );
            assert_eq!(
                interproc_poly_mode_for(&sink, false, false),
                InterprocPolyMode::WitnessFree,
                "production single-worker Entry (allow_full_bfs=false) enables WitnessFree by default"
            );
            assert_eq!(
                interproc_poly_mode_for(&sink, true, true),
                InterprocPolyMode::WitnessFree,
                "parallel SharedLazyFront Entry enables WitnessFree interprocedural poly (zero try_ensure)"
            );
            assert_eq!(
                interproc_poly_mode_for(&sink, true, false),
                InterprocPolyMode::WitnessFree,
                "production parallel SharedLazyFront Entry enables WitnessFree by default"
            );
        }
        {
            let sink = BuildSink::<blaze_own::Alloc<'_>>::Entry {
                entry: &mut entry,
                wave: None,
                lir_capture: Some(EntryLirCapture {
                    machine,
                    shared,
                    mode: EmitMode::Full,
                    out: &mut captured,
                }),
            };
            assert_eq!(
                interproc_poly_mode_for(&sink, false, false),
                InterprocPolyMode::WitnessFree,
                "EmitMode::Full with LIR capture (--standalone / --aot-experimental) uses WitnessFree by default"
            );
            assert_eq!(
                interproc_poly_mode_for(&sink, true, false),
                InterprocPolyMode::WitnessFree,
                "parallel EmitMode::Full with LIR capture uses WitnessFree by default"
            );
        }
        {
            let sink = BuildSink::<blaze_own::Alloc<'_>>::Entry {
                entry: &mut entry,
                wave: None,
                lir_capture: Some(EntryLirCapture {
                    machine,
                    shared,
                    mode: EmitMode::LirOnly,
                    out: &mut captured,
                }),
            };
            assert_eq!(
                interproc_poly_mode_for(&sink, false, false),
                InterprocPolyMode::WitnessFree,
                "EmitMode::LirOnly (--standalone / --release / --aot-experimental) uses WitnessFree by default"
            );
            assert_eq!(
                interproc_poly_mode_for(&sink, true, false),
                InterprocPolyMode::WitnessFree,
                "parallel EmitMode::LirOnly uses WitnessFree by default"
            );
        }
        {
            let sink = BuildSink::Lir { alloc, out: &mut lir_out, declared: None };
            assert_eq!(
                interproc_poly_mode_for(&sink, false, true),
                InterprocPolyMode::WitnessFree,
                "BuildSink::Lir matches BuildSink::Entry WitnessFree polymorphization"
            );
            assert_eq!(
                interproc_poly_mode_for(&sink, true, false),
                InterprocPolyMode::WitnessFree,
                "BuildSink::Lir matches BuildSink::Entry WitnessFree polymorphization"
            );
        }
    }

    #[test]
    fn shared_front_poly_is_order_independent_and_skips_speculative_ensure() {
        use crate::code_records::{Builder, CodeClass, CodeKey, CodeStore, MemoryStore, PolyCanonicalArtifact, Settings, TierName};
        use crate::front2::program::lazy::PolyCodeBacking;
        use crate::front2::program::lazy::shared::LoadedPolyCode;
        use blaze_typeck::UintTy;

        const SRC: &str = r#"#![feature(no_core, lang_items)]
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

#[inline(never)]
fn ptr_addr<T>(p: &T) -> usize {
    p as *const T as usize
}

#[inline(never)]
fn caller() -> usize {
    let a: u32 = 1;
    let b: u64 = 2;
    ptr_addr(&a) + ptr_addr(&b)
}

fn main() -> i32 {
    let _ = caller();
    0
}
"#;

        let alloc = blaze_own::testing::heap().alloc();
        let shared_alloc = blaze_own::testing::heap().shared();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let value_key = |name| test_item_key(&names, alloc, name, Namespace::Values);
        let main_key = value_key("main");
        let caller_key = value_key("caller");
        let ptr_addr_key = value_key("ptr_addr");

        let mut ground = PortableTys::new_in(alloc);
        let u32_ty = crate::must_ok(ground.intern(PNode::Uint(UintTy::U32)), "u32");
        let u64_ty = crate::must_ok(ground.intern(PNode::Uint(UintTy::U64)), "u64");
        let u32_args = crate::must_ok(ground.intern_list(&[u32_ty]), "u32 list");
        let u64_args = crate::must_ok(ground.intern_list(&[u64_ty]), "u64 list");
        let caller_name = instance_name(caller_key, List::EMPTY, ground.view(), alloc);
        let ptr_u32_name = instance_name(ptr_addr_key, u32_args, ground.view(), alloc);
        let ptr_u64_name = instance_name(ptr_addr_key, u64_args, ground.view(), alloc);

        let shared: SharedLazyFrontHandle =
            SharedLazyFrontHandle::new_in(SharedLazyFront::new_in(shared_alloc), shared_alloc);
        let isa = TEST_ISA;
        let builder = Builder {
            isa,
            tier: TierName::Fast,
            settings: Settings::baseline(OverflowChecks::Off, blaze_build::Panic::Unwind),
            toolchain: blaze_toolchain::ToolchainId([7; 32]),
            producer: blaze_ids::producer::Producers::for_tests(b"poly worker cache")
                .get::<blaze_ids::producer::CodeBuilder>(),
            edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "edition"),
        };

        // Worker A: compiles `caller` BEFORE `ptr_addr`. Must NOT trigger `NeedPoly`,
        // `SharedLazyFront::poly_usage` misses, or speculative `check_one` on `ptr_addr`,
        // YET witness-free interproc MUST canonicalize both `ptr_addr(&a)` and `ptr_addr(&b)`
        // via immutable item text + `SharedLazyFront::poly_witness_free`!
        let frame_a = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame_a");
        let mut lazy_a = crate::must_ok(LazyProgram::new(&names, &frame_a, &files, Some(main_key), alloc), "lazy_a");
        lazy_a.attach_shared(&shared);
        let mut state_a = crate::must_ok(test_maker(&lazy_a, main_key, blaze_build::Panic::Unwind, alloc), "state_a");
        let mut typing_a = CountingTyping { check_one_calls: 0 };
        let mut checks_a = CheckCount::default();
        let mut entry_a = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_a,
            &mut typing_a,
            &mut state_a,
            &mut checks_a,
            caller_key,
            caller_name.as_slice(),
            &mut entry_a,
        )
        .unwrap_or_else(|e| panic!("worker A caller: {e}"));
        assert_eq!(typing_a.check_one_calls, 1, "caller must check only itself with zero speculative callee ensures");
        assert!(
            !state_a.core.work.poly_cache.contains_key(&ptr_addr_key),
            "parallel build must not populate callee poly_cache via NeedPoly"
        );
        assert_eq!(
            shared.stats().poly_usage_misses,
            0,
            "Phase 2 with SharedLazyFront must not query SharedLazyFront::poly_usage"
        );
        assert_eq!(
            shared.stats().poly_witness_puts,
            1,
            "witness-free interproc must publish ptr_addr summary to SharedLazyFront::poly_witness_free"
        );
        assert_eq!(
            state_a.poly_stats().canonicalized_calls,
            2,
            "caller must canonicalize both ptr_addr(&a) and ptr_addr(&b) to ONE OpaqueThin callee"
        );
        assert_eq!(state_a.poly_stats().poly_dedup_hits, 0);
        assert_eq!(state_a.poly_stats().poly_dedup_saved_items, 0);
        assert_eq!(
            shared.stats().poly_canonicalized_calls,
            2,
            "shared front telemetry must record both witness-free canonicalized calls"
        );

        // Worker B: compiles `ptr_addr::<u32>` and `ptr_addr::<u64>` FIRST (populating local
        // `work.poly_cache`, `work.poly_entries`, `query_cache.poly_body_text`, and
        // `SharedLazyFront::poly_usage`), THEN compiles `caller` (hitting
        // `SharedLazyFront::poly_witness_free` in O(1)).
        let frame_b = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame_b");
        let mut lazy_b = crate::must_ok(LazyProgram::new(&names, &frame_b, &files, Some(main_key), alloc), "lazy_b");
        lazy_b.attach_shared(&shared);
        let mut state_b = crate::must_ok(test_maker(&lazy_b, main_key, blaze_build::Panic::Unwind, alloc), "state_b");
        state_b.set_builder_meta(builder);
        let mut typing_b = CountingTyping { check_one_calls: 0 };
        let mut checks_b = CheckCount::default();
        let mut ptr_entry_1 = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_b,
            &mut typing_b,
            &mut state_b,
            &mut checks_b,
            ptr_addr_key,
            ptr_u32_name.as_slice(),
            &mut ptr_entry_1,
        )
        .unwrap_or_else(|e| panic!("worker B ptr_addr<u32>: {e}"));
        let artifact = crate::must_some(state_b.core.work.last_poly_artifact.take(), "canonical artifact");
        let PolyCanonicalArtifact::Publish { key, .. } = &artifact else {
            panic!("the initial canonical build must publish its record");
        };
        let canonical_key = *key;
        let mut ptr_entry_2 = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_b,
            &mut typing_b,
            &mut state_b,
            &mut checks_b,
            ptr_addr_key,
            ptr_u64_name.as_slice(),
            &mut ptr_entry_2,
        )
        .unwrap_or_else(|e| panic!("worker B ptr_addr<u64>: {e}"));
        assert_eq!(
            state_b.poly_stats().shared_hits,
            1,
            "second ptr_addr<T> instantiation must hit worker-local poly_entries cache"
        );
        assert_eq!(state_b.poly_stats().poly_dedup_hits, 1);
        assert_eq!(state_b.poly_stats().poly_dedup_saved_items, 1);
        assert!(
            state_b.core.work.query_cache.borrow().poly_body_text.contains_key(&ptr_addr_key),
            "poly_body_text_digest must be memoized in QueryCache"
        );
        assert!(
            shared.stats().poly_usage_puts >= 1,
            "depth-0 local summary must publish to SharedLazyFront::poly_usage"
        );

        let mut entry_b = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_b,
            &mut typing_b,
            &mut state_b,
            &mut checks_b,
            caller_key,
            caller_name.as_slice(),
            &mut entry_b,
        )
        .unwrap_or_else(|e| panic!("worker B caller: {e}"));
        assert!(
            shared.stats().poly_witness_hits >= 1,
            "worker B caller must hit SharedLazyFront::poly_witness_free in O(1)"
        );
        assert_eq!(
            entry_a.as_slice(),
            entry_b.as_slice(),
            "caller entry must be byte-identical regardless of whether worker compiled callee first (Rule 25)"
        );

        // Reverse-order check on a fresh `SharedLazyFront`: compile `ptr_addr` first, then `caller`.
        let shared_rev: SharedLazyFrontHandle =
            std::sync::Arc::new_in(SharedLazyFront::new_in(shared_alloc), shared_alloc);
        let frame_rev = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame_rev");
        let mut lazy_rev = crate::must_ok(LazyProgram::new(&names, &frame_rev, &files, Some(main_key), alloc), "lazy_rev");
        lazy_rev.attach_shared(&shared_rev);
        let mut state_rev = crate::must_ok(test_maker(&lazy_rev, main_key, blaze_build::Panic::Unwind, alloc), "state_rev");
        let mut typing_rev = CountingTyping { check_one_calls: 0 };
        let mut checks_rev = CheckCount::default();
        let mut ptr_rev = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_rev,
            &mut typing_rev,
            &mut state_rev,
            &mut checks_rev,
            ptr_addr_key,
            ptr_u32_name.as_slice(),
            &mut ptr_rev,
        )
        .unwrap_or_else(|e| panic!("rev ptr_addr: {e}"));
        let mut entry_rev = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_rev,
            &mut typing_rev,
            &mut state_rev,
            &mut checks_rev,
            caller_key,
            caller_name.as_slice(),
            &mut entry_rev,
        )
        .unwrap_or_else(|e| panic!("rev caller: {e}"));
        assert_eq!(
            entry_a.as_slice(),
            entry_rev.as_slice(),
            "reverse-order worker must produce byte-identical caller entry (Rule 25)"
        );

        // Worker C (fresh worker epoch sharing `shared`): compiles `ptr_addr::<u32>` and hits
        // `SharedLazyFront::poly_usage` in O(1) without recomputing `finish_poly_summary`.
        let frame_c = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame_c");
        let mut lazy_c = crate::must_ok(LazyProgram::new(&names, &frame_c, &files, Some(main_key), alloc), "lazy_c");
        lazy_c.attach_shared(&shared);
        let mut state_c = crate::must_ok(test_maker(&lazy_c, main_key, blaze_build::Panic::Unwind, alloc), "state_c");
        state_c.set_builder_meta(builder);
        let mut typing_c = CountingTyping { check_one_calls: 0 };
        let mut checks_c = CheckCount::default();
        let mut ptr_entry_c = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_c,
            &mut typing_c,
            &mut state_c,
            &mut checks_c,
            ptr_addr_key,
            ptr_u32_name.as_slice(),
            &mut ptr_entry_c,
        )
        .unwrap_or_else(|e| panic!("worker C ptr_addr<u32>: {e}"));
        assert!(
            shared.stats().poly_usage_hits >= 1,
            "fresh worker epoch must hit SharedLazyFront::poly_usage in O(1)"
        );
        assert_eq!(
            ptr_entry_1.as_slice(),
            ptr_entry_c.as_slice(),
            "poly_usage cache hit must produce byte-identical entry to cache miss (Rule 25)"
        );
        assert_eq!(state_c.poly_stats().poly_dedup_hits, 1);
        assert_eq!(state_c.poly_stats().poly_dedup_saved_items, 1);
        assert_eq!(state_c.poly_stats().shared_hits, 1);
        assert_eq!(state_c.poly_stats().unique_instances, 0);

        struct Backing { key: CodeKey, loaded: LoadedPolyCode }
        impl PolyCodeBacking for Backing {
            fn load_poly_code(&self, key: CodeKey, _: blaze_own::SharedAlloc<'static>) -> Option<LoadedPolyCode> {
                (key == self.key).then(|| LoadedPolyCode { target: self.loaded.target, bytes: self.loaded.bytes.clone() })
            }
        }
        let mut store = MemoryStore::new_in(alloc);
        crate::must_ok(Walk::publish_poly_artifact(&mut store, CodeClass::Program, &artifact), "publish canonical artifact");
        let content = crate::must_some(crate::must_ok(store.pointed(canonical_key), "look up canonical pointer"), "canonical code pointer");
        let persisted_bytes = crate::must_some(crate::must_ok(store.get(content), "read canonical content"), "canonical code content");
        let backing: crate::front2::program::lazy::BackingPolyCodeHandle = std::sync::Arc::new_in(
            Backing {
                key: canonical_key,
                loaded: LoadedPolyCode {
                    target: content,
                    bytes: crate::front2::program::lazy::shared::shared_bytes(persisted_bytes, shared_alloc),
                },
            },
            shared_alloc,
        );
        let persisted = SharedLazyFrontHandle::new_in(
            SharedLazyFront::new_in(shared_alloc).with_backing_poly_code(backing),
            shared_alloc,
        );
        let frame_d = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame_d");
        let mut lazy_d = crate::must_ok(LazyProgram::new(&names, &frame_d, &files, Some(main_key), alloc), "lazy_d");
        lazy_d.attach_shared(&persisted);
        let mut state_d = crate::must_ok(test_maker(&lazy_d, main_key, blaze_build::Panic::Unwind, alloc), "state_d");
        state_d.set_builder_meta(builder);
        let mut ptr_entry_d = Covariant::new(CapVec::new(), alloc);
        make_instance(&mut lazy_d, &mut SecondCheck, &mut state_d, &mut CheckCount::default(),
            ptr_addr_key, ptr_u32_name.as_slice(), &mut ptr_entry_d)
            .unwrap_or_else(|e| panic!("persisted ptr_addr<u32>: {e}"));
        assert_eq!(ptr_entry_d.as_slice(), ptr_entry_1.as_slice());
        let retained = state_d.core.work.last_poly_artifact.take();
        assert!(matches!(
            retained.as_ref(),
            Some(PolyCanonicalArtifact::Retain { key, target, .. }) if *key == canonical_key && *target == content
        ));
        // Even if concurrent GC swept `target` from the live store after the snapshot was taken,
        // `publish_poly_artifact` cleanly re-materializes the verified bytes without failing.
        let mut swept_store = MemoryStore::new_in(alloc);
        crate::must_ok(Walk::publish_poly_artifact(&mut swept_store, CodeClass::Program, crate::must_some(retained.as_ref(), "retained artifact")), "retain must re-materialize swept canonical target");
        assert_eq!(crate::must_ok(swept_store.pointed(canonical_key), "look up canonical pointer"), Some(content));
        assert_eq!(crate::must_ok(swept_store.get(content), "read canonical content"), Some(persisted_bytes));
        assert_eq!(state_d.poly_stats().shared_hits, 1);
        assert_eq!(state_d.poly_stats().poly_dedup_hits, 1);
        assert_eq!(state_d.poly_stats().poly_dedup_saved_items, 1);
        assert_eq!(persisted.stats().poly_dedup_hits, 1);
        assert_eq!(persisted.stats().poly_dedup_saved_items, 1);

        let caller_row = crate::must_some(crate::must_ok(lazy_d.head_row(caller_key), "head row"), "published item row");
        let callee_row = crate::must_some(crate::must_ok(lazy_d.head_row(ptr_addr_key), "head row"), "published item row");
        let context = crate::symbols::CallContextKey {
            caller_body_digest: crate::code_records::body_digest(crate::must_some(lazy_d.item_text(caller_row), "item body"), None),
            callee_body_digest: crate::code_records::body_digest(crate::must_some(lazy_d.item_text(callee_row), "item body"), None),
            type_arg_shape_digest: crate::symbols::witness_type_arg_shape_digest(&ptr_u32_name[16..]),
        };
        let hot = SharedLazyFrontHandle::new_in(
            SharedLazyFront::new_in(shared_alloc).with_witness_specializations(&[context]),
            shared_alloc,
        );
        let frame_hot = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame_hot");
        let mut lazy_hot = crate::must_ok(LazyProgram::new(&names, &frame_hot, &files, Some(main_key), alloc), "lazy_hot");
        lazy_hot.attach_shared(&hot);
        let mut state_hot = crate::must_ok(test_maker(&lazy_hot, main_key, blaze_build::Panic::Unwind, alloc), "state_hot");
        state_hot.set_builder_meta(builder);
        let mut caller_hot = Covariant::new(CapVec::new(), alloc);
        let mut checks_hot = CheckCount::default();
        make_instance(&mut lazy_hot, &mut SecondCheck, &mut state_hot, &mut checks_hot,
            caller_key, caller_name.as_slice(), &mut caller_hot)
            .unwrap_or_else(|e| panic!("hot caller: {e}"));
        let mut hot_name = None;
        let hot_view = crate::must_ok(EntryView::read(caller_hot.as_slice()), "read caller entry");
        crate::must_ok(hot_view.each_declared(|decl| {
            if crate::symbols::witness_specialization_context(decl.name) == Some(context) {
                hot_name = Some(decl.name);
            }
            Ok(())
        }, |error| error), "walk declarations");
        let hot_name = crate::must_some(hot_name, "the caller declares the selected concrete instance");
        let before = state_hot.poly_stats();
        for _ in 0..2 {
            let mut entry = Covariant::new(CapVec::new(), alloc);
            make_instance(&mut lazy_hot, &mut SecondCheck, &mut state_hot, &mut checks_hot,
                ptr_addr_key, hot_name, &mut entry)
                .unwrap_or_else(|e| panic!("hot ptr_addr<u32>: {e}"));
            assert!(state_hot.core.work.last_poly_artifact.is_none());
        }
        assert_eq!(state_hot.poly_stats().poly_dedup_saved_items, before.poly_dedup_saved_items);
        assert_eq!(state_hot.poly_stats().unique_instances, before.unique_instances + 2);
    }

    #[test]
    fn quotient_keeps_typed_consts_and_refuses_lossy_register_substitutions() {
        use crate::front2::poly_canon::{AbiClass, ArgInfo, LayoutShape, OptTier, ParamUse};
        use blaze_typeck::{FloatTy, IntTy, UintTy};
        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = PortableTys::new_in(alloc);
        let u = crate::must_ok(ground.intern(PNode::Uint(UintTy::U32)), "intern");
        let p = crate::must_ok(ground.intern(PNode::Ptr(Mutbl::Not, u)), "intern");
        let mut key = |bits| {
            let n = crate::must_ok(ground.intern(PNode::ConstValue { ty: u, bits }), "intern");
            let ptr = ArgInfo::sized(p, LayoutShape::PTR64, false);
            crate::must_some(crate::must_ok(super::checked_quotient(ItemKey(9), (&[ptr, ArgInfo::const_arg(n)], None),
                &[ParamUse::BY_VALUE, ParamUse::CONST_PARAM], &mut ground, alloc, OptTier::Baseline), "checked quotient"), "canonical quotient").1
        };
        assert_eq!(key(1), key(1));
        assert_ne!(key(1), key(2));
        let mut nested = |bits| {
            let n = crate::must_ok(ground.intern(PNode::ConstValue { ty: u, bits }), "intern");
            let args = crate::must_ok(ground.intern_list(&[n]), "intern list");
            let adt = crate::must_ok(ground.intern(PNode::Adt(ItemKey(10), args)), "intern");
            let inner = crate::must_ok(ground.intern(PNode::Ptr(Mutbl::Not, adt)), "intern");
            let outer = crate::must_ok(ground.intern(PNode::Ref(Mutbl::Not, inner)), "intern");
            let info = ArgInfo::sized(outer, LayoutShape::NON_NULL_PTR, false);
            assert!(crate::must_ok(super::checked_quotient(ItemKey(9), (&[info], None),
                &[ParamUse::BY_VALUE], &mut ground, alloc, OptTier::Baseline), "checked quotient").is_none());
            let list = crate::must_ok(ground.intern_list(&[outer]), "intern list");
            let name = instance_name(ItemKey(9), list, ground.view(), alloc);
            crate::must_some(super::quotient_arguments(&name, ItemKey(9), alloc), "quotient arguments")
        };
        assert_ne!(nested(1), nested(2));
        for (ty, shape) in [
            (PNode::Int(IntTy::I32), LayoutShape::plain(4, 4, AbiClass::Int32)),
            (PNode::Int(IntTy::I64), LayoutShape::INT64),
        ] {
            let t = crate::must_ok(ground.intern(ty), "intern");
            let info = ArgInfo::sized(t, shape, false);
            assert!(crate::must_ok(super::checked_quotient(ItemKey(9), (&[info], None),
                &[ParamUse::BY_VALUE], &mut ground, alloc, OptTier::Baseline), "checked quotient").is_none());
        }
        let t = crate::must_ok(ground.intern(PNode::Float(FloatTy::F64)), "intern");
        let info = ArgInfo::sized(t, LayoutShape::FLOAT64, false);
        for usage in [ParamUse::REFLECTION, ParamUse::TRAIT_DISPATCH, ParamUse::UNANALYZED_CALLEE] {
            assert!(crate::must_ok(super::checked_quotient(ItemKey(9), (&[info], None),
                &[usage], &mut ground, alloc, OptTier::Baseline), "checked quotient").is_none());
        }
    }

    #[test]
    fn pointer_identity_reuses_record_and_lir_but_retains_nominal_symbols() {
        use blaze_typeck::UintTy;
        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: "src/main.rs", text: r#"#![feature(no_core, lang_items, intrinsics)]
#![no_core]
#[lang = "sized"] trait Sized {}
#[lang = "copy"] trait Copy {}
impl<T> Copy for *const T {}
fn id<T>(x: T) -> T { x }
struct TypeId(u64, u64);
impl Copy for TypeId {}
#[rustc_intrinsic]
const fn type_id<T: ?Sized>() -> TypeId;
fn reflect<T>(x: *const T) -> *const T {
    let _id = const { type_id::<T>() };
    x
}
trait Measure { fn measure(&self) -> u64; }
impl Measure for u8 { fn measure(&self) -> u64 { 1 } }
impl Measure for u32 { fn measure(&self) -> u64 { 2 } }
fn dispatch<T: Measure>(x: &T) -> u64 { x.measure() }
fn main() -> i32 { 0 }
"# }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "pointer_shapes", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::must_ok(crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind), "program texts");
        let user = texts.user();
        let inputs = crate::must_ok(Inputs::new(&user, &tc), "inputs");
        let names = crate::must_ok(inputs.resolve(&inputs.crates(), blaze_own::testing::bump()), "resolve");
        let main = test_item_key(&names, alloc, "main", Namespace::Values);
        let id = test_item_key(&names, alloc, "id", Namespace::Values);
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut program = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main), alloc), "program");
        let mut state = crate::must_ok(test_maker(&program, main, blaze_build::Panic::Unwind, alloc), "test maker");
        let mut checks = CheckCount::default();
        let mut ground = PortableTys::new_in(alloc);
        let [a, b, word] = [UintTy::U8, UintTy::U32, UintTy::U64].map(|t| crate::must_ok(ground.intern(PNode::Uint(t)), "intern"));
        let [pa, pb] = [a, b].map(|t| crate::must_ok(ground.intern(PNode::Ptr(Mutbl::Not, t)), "intern"));
        let [first, second, integer] = [pa, pb, word].map(|ty| {
            let args = crate::must_ok(ground.intern_list(&[ty]), "intern list");
            instance_name(id, args, ground.view(), alloc)
        });
        assert_ne!(super::fn_symbol_of_name(&first), super::fn_symbol_of_name(&second));
        let [one, two, _word] = [&first, &second, &integer].map(|name| {
            let mut entry = Covariant::new(CapVec::new(), alloc);
            crate::must_ok(make_instance(&mut program, &mut SecondCheck, &mut state, &mut checks, id, name, &mut entry), "make instance");
            let trailer = crate::must_ok(EntryView::read(&entry), "read").read_trailer_len();
            let prefix_len = entry.len() - trailer;
            entry.truncate(prefix_len);
            entry
        });
        assert_eq!(one.as_slice(), two.as_slice());
        let stats = state.poly_stats();
        assert_eq!((stats.nominal_instances, stats.canonical_shapes, stats.dedup_saved), (3, 2, 1));
        assert_eq!(state.core.work.shapes[0].stats().canonical_shapes, 2);
        assert_eq!((stats.quotient_hits, stats.quotient_misses, stats.quotient_ineligible), (1, 2, 0));
        for name in [&first, &second] {
            let mut out = None;
            crate::must_ok(super::make_instance_timed(&mut program, &mut SecondCheck, &mut state, &mut checks, id, name,
                super::BuildSink::Lir { alloc, out: &mut out, declared: None }, None), "make instance timed");
            assert!(crate::must_some(out, "built LIR").is_dependency_free());
        }
        let stats = state.poly_stats();
        assert_eq!((stats.nominal_instances, stats.canonical_shapes, stats.dedup_saved), (5, 3, 2));
        assert_eq!(state.core.work.shape_lir.len(), 1);
        for function in ["reflect", "dispatch"] {
            let item = test_item_key(&names, alloc, function, Namespace::Values);
            for ty in [a, b] {
                let args = crate::must_ok(ground.intern_list(&[ty]), "intern list");
                let name = instance_name(item, args, ground.view(), alloc);
                let mut entry = Covariant::new(CapVec::new(), alloc);
                crate::must_ok(make_instance(&mut program, &mut SecondCheck, &mut state, &mut checks, item, &name, &mut entry), "make instance");
                crate::must_ok(EntryView::read(&entry), "read");
            }
        }
        let stats = state.poly_stats();
        assert_eq!((stats.nominal_instances, stats.canonical_shapes, stats.dedup_saved), (9, 7, 2));
        assert_eq!(state.core.work.shapes[0].stats().nominal_instances, 3);
        assert_eq!((stats.quotient_hits, stats.quotient_misses, stats.quotient_ineligible), (2, 3, 4));

        // Force two independent materializations by evicting only the pre-lower
        // records. The second build must still skip machine emission, preserve
        // its own side-car and produce an independently readable entry.
        state.core.work.post_lir.clear();
        let before = state.poly_stats().post_lir_hits;
        let [left, right] = [&first, &second].map(|name| {
            state.core.work.poly_entries.clear();
            let mut entry = Covariant::new(CapVec::new(), alloc);
            let mut captured = None;
            let sink = super::BuildSink::<Alloc<'_>>::Entry {
                entry: &mut entry,
                wave: None,
                lir_capture: Some(super::EntryLirCapture {
                    machine: blaze_emit::opt::portable_machine(TEST_ISA),
                    shared: blaze_own::testing::heap().shared(),
                    mode: super::EmitMode::Full,
                    out: &mut captured,
                }),
            };
            crate::must_ok(super::make_instance_timed(&mut program, &mut SecondCheck, &mut state, &mut checks, id, name, sink, None), "make instance timed");
            assert!(captured.is_some());
            let trailer = crate::must_ok(EntryView::read(&entry), "read").read_trailer_len();
            let prefix = entry.len() - trailer;
            entry.truncate(prefix);
            entry
        });
        assert_eq!(left.as_slice(), right.as_slice());
        assert_eq!(state.core.work.post_lir.len(), 1);
        assert_eq!(state.poly_stats().post_lir_hits, before + 1);
    }

    #[test]
    fn real_container_layouts_share_code_until_drop_glue_is_observed() {
        use crate::code_records::{Builder, PolyCanonicalArtifact, Settings, TierName};
        use crate::front2::poly_canon::{OptTier, ParamUse, PolyDedupDecision, PolyOptOutReason, evaluate_poly_dedup};
        use super::{Asking, decode_instance, poly_arg_info};

        const SRC: &str = r#"#![feature(no_core, lang_items)]
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}
impl Copy for usize {}

#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_in_place"]
unsafe fn drop_in_place<T: ?Sized>(_to_drop: *mut T) {}

struct A(u8);
struct B(u32);
struct C(u64);

struct VecLike<T> {
    ptr: *const T,
    len: usize,
}

enum OptLike<T> {
    None,
    Some(T),
}

struct BoxLike<T>(*mut T);

impl<T> Drop for BoxLike<T> {
    fn drop(&mut self) {}
}

#[inline(never)]
fn vec_len<T>(value: &VecLike<T>) -> usize {
    value.len
}

#[inline(never)]
fn opt_is_some<T>(value: &OptLike<T>) -> bool {
    match value {
        OptLike::Some(_) => true,
        OptLike::None => false,
    }
}

#[inline(never)]
fn drop_val<T>(_value: T) {}

fn main() -> i32 { 0 }
"#;

        let alloc = blaze_own::testing::heap().alloc();
        let shared_alloc = blaze_own::testing::heap().shared();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let names = inputs.resolve(&inputs.crates(), blaze_own::testing::bump())
            .unwrap_or_else(|e| panic!("resolve: {e}"));
        let item_key = |name, namespace| test_item_key(&names, alloc, name, namespace);
        let main = item_key("main", Namespace::Values);
        let vec_len = item_key("vec_len", Namespace::Values);
        let opt_is_some = item_key("opt_is_some", Namespace::Values);
        let drop_val = item_key("drop_val", Namespace::Values);
        let box_like = item_key("BoxLike", Namespace::Types);
        let opt_like = item_key("OptLike", Namespace::Types);

        let mut ground = PortableTys::new_in(alloc);
        let [a, b, c] = ["A", "B", "C"].map(|name| {
            crate::must_ok(ground.intern(PNode::Adt(item_key(name, Namespace::Types), List::EMPTY)), "nominal type")
        });
        let [ref_a, ref_b] = [a, b].map(|ty| crate::must_ok(ground.intern(PNode::Ref(Mutbl::Not, ty)), "reference"));
        let [opt_a, opt_b] = [a, b].map(|ty| {
            let ptr = crate::must_ok(ground.intern(PNode::Ptr(Mutbl::Not, ty)), "intern");
            let args = crate::must_ok(ground.intern_list(&[ptr]), "intern list");
            crate::must_ok(ground.intern(PNode::Adt(opt_like, args)), "intern")
        });
        let [box_a, box_b, box_c] = [a, b, c].map(|ty| {
            let args = crate::must_ok(ground.intern_list(&[ty]), "BoxLike args");
            crate::must_ok(ground.intern(PNode::Adt(box_like, args)), "BoxLike")
        });

        let isa = TEST_ISA;
        let builder = Builder {
            isa,
            tier: TierName::Fast,
            settings: Settings::baseline(OverflowChecks::Off, blaze_build::Panic::Unwind),
            toolchain: blaze_toolchain::ToolchainId([7; 32]),
            producer: blaze_ids::producer::Producers::for_tests(b"poly real container layouts")
                .get::<blaze_ids::producer::CodeBuilder>(),
            edition: crate::must_ok(edition::PackageEdition::of_manifest("2024"), "edition"),
        };
        let shared = SharedLazyFrontHandle::new_in(SharedLazyFront::new_in(shared_alloc), shared_alloc);
        let mut make = |item, ty, label, check_drop| {
            let args = crate::must_ok(ground.intern_list(&[ty]), "function args");
            let symbol = instance_name(item, args, ground.view(), alloc);
            let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
            let mut program = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main), alloc), "program");
            program.attach_shared(&shared);
            let mut state = crate::must_ok(test_maker(&program, main, blaze_build::Panic::Unwind, alloc), "maker");
            state.set_builder_meta(builder);
            let mut entry = Covariant::new(CapVec::new(), alloc);
            make_instance(
                &mut program, &mut SecondCheck, &mut state, &mut CheckCount::default(), item, symbol.as_slice(), &mut entry,
            ).unwrap_or_else(|e| panic!("{label}: {e}"));
            if check_drop {
                let i = crate::must_some(program.fn_index(item), "checked function row");
                crate::must_ok(state.core.with_bodies(item, alloc, |bodies, work| {
                    let summary = crate::must_some(work.poly_cache.get().0.get(&item), "checked poly usage");
                    let usage = [summary.usage[0]];
                    assert!(usage[0].contains(ParamUse::DROP_GLUE), "{label}");
                    let (_, args) = crate::must_ok(decode_instance(symbol.as_slice(), &mut work.ground, alloc), "ground instance");
                    let ty = crate::must_ok(work.ground.view().list(args), "ground arguments")[0];
                    let asking = Asking::new(&program, i, &work.langs, bodies, &work.query_cache, &work.ref_reads);
                    let arg = crate::must_ok(poly_arg_info(
                        ty, (usage[0].level(), true), &program, &asking.world(),
                        &mut work.ground, &mut crate::run::native_layouts(TEST_ISA, alloc), alloc, &|| crate::must_some(program.function(i), "checked function facts").named(),
                    ), "concrete drop facts");
                    assert!(arg.needs_drop, "{label}");
                    let decision = crate::must_ok(evaluate_poly_dedup(item, &[arg], &usage, &mut work.ground, alloc, OptTier::Baseline), "drop dedup decision");
                    assert!(matches!(decision, PolyDedupDecision::OptOut { reason: PolyOptOutReason::DistinctDropGlue }), "{label}");
                }), "maker tables");
            }
            (state.poly_stats(), state.core.work.last_poly_artifact.take())
        };

        // Every instance gets a fresh maker. A hit therefore requires the same shared key,
        // including both the real layout shape and the persistent poly code key.
        for (item, first, siblings) in [
            (vec_len, "vec_len::<&A>", &[(ref_b, "vec_len::<&B>"), (box_c, "vec_len::<BoxLike<C>>")][..]),
            (opt_is_some, "opt_is_some::<&A>", &[(ref_b, "opt_is_some::<&B>")][..]),
            (drop_val, "drop_val::<&A>", &[(ref_b, "drop_val::<&B>")][..]),
        ] {
            let (stats, artifact) = make(item, ref_a, first, false);
            assert!(matches!(artifact, Some(PolyCanonicalArtifact::Publish { .. })), "{first}");
            assert_eq!(stats.unique_instances, 1, "{first}");
            assert_eq!(stats.poly_dedup_hits, 0, "{first}");
            assert_eq!(stats.poly_dedup_saved_items, 0, "{first}");
            for &(ty, label) in siblings {
                let (stats, _) = make(item, ty, label, false);
                assert_eq!(stats.shared_hits, 1, "{label}");
                assert_eq!(stats.poly_dedup_hits, 1, "{label}");
                assert_eq!(stats.poly_dedup_saved_items, 1, "{label}");
                assert_eq!(stats.unique_instances, 0, "{label}");
            }
        }

        for (ty, label) in [(box_a, "drop_val::<BoxLike<A>>"), (box_b, "drop_val::<BoxLike<B>>")] {
            let (stats, artifact) = make(drop_val, ty, label, true);
            assert!(artifact.is_none(), "{label} must keep concrete drop glue");
            assert_eq!((stats.nominal_instances, stats.canonical_shapes, stats.dedup_saved), (1, 1, 0));
            assert_eq!(stats.unique_instances, 1, "{label}");
            assert_eq!(stats.shared_hits, 0, "{label}");
            assert_eq!(stats.poly_dedup_hits, 0, "{label}");
            assert_eq!(stats.poly_dedup_saved_items, 0, "{label}");
        }
        let (first, _) = make(drop_val, opt_a, "OptLike<*const A>", false);
        let (second, _) = make(drop_val, opt_b, "OptLike<*const B>", false);
        assert_eq!((first.quotient_misses, second.quotient_hits), (1, 1));
        assert_eq!(shared.stats().poly_dedup_hits, 5);
        assert_eq!(shared.stats().poly_dedup_saved_items, 5);
    }

    #[test]
    fn make_one_routes_do_expr_body_through_split_do_machine_body_bounded() {
        const SRC: &str = r#"#![feature(no_core, lang_items)]
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for u64 {}

#[lang = "blaze_request"]
trait Request {
    type Answer;
}

struct Ping(u64);
impl Copy for Ping {}

impl Request for Ping {
    type Answer = u64;
}

fn workflow(req: Ping) -> u64 {
    let a = req.do;
    let b = req.do;
    a + b
}

#[blaze::max_state_bytes(1)]
fn over_budget(req: Ping) -> u64 {
    let a = req.do;
    let b = req.do;
    a + b
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    0
}
"#;

        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront {
            package: "do_make_one",
            edition: "blaze-2026.11",
            shelf: None,
            overflow: OverflowChecks::Off,
        };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Abort)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let value_key = |name| test_item_key(&names, alloc, name, Namespace::Values);
        let main_key = value_key("main");
        let wf_key = value_key("workflow");
        let over_key = value_key("over_budget");

        let ground = PortableTys::new_in(alloc);
        let wf_name = instance_name(wf_key, List::EMPTY, ground.view(), alloc);
        let over_name = instance_name(over_key, List::EMPTY, ground.view(), alloc);

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut lazy = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main_key), alloc), "lazy");
        let mut state = crate::must_ok(test_maker(&lazy, main_key, blaze_build::Panic::Abort, alloc), "state");
        let mut typing = SecondCheck;
        let mut checks = CheckCount::default();

        // 1. Unbounded `.do` workflow builds and emits a valid machine-code entry through `make_one`.
        let mut wf_entry = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy,
            &mut typing,
            &mut state,
            &mut checks,
            wf_key,
            wf_name.as_slice(),
            &mut wf_entry,
        )
        .unwrap_or_else(|e| panic!("workflow `.do` make_instance failed: {e}"));
        let view = crate::must_ok(EntryView::read(wf_entry.as_slice()), "emitted `.do` entry must decode");
        assert!(!view.record.code().is_empty(), "emitted `.do` machine entry must contain code bytes");

        // 2. `#[blaze::max_state_bytes(1)]` on `over_budget` is enforced via `split_do_machine_body_bounded`.
        let mut over_entry = Covariant::new(CapVec::new(), alloc);
        let err = crate::must_err(make_instance(
            &mut lazy,
            &mut typing,
            &mut state,
            &mut checks,
            over_key,
            over_name.as_slice(),
            &mut over_entry,
        ), "over_budget `.do` workflow must fail `#[blaze::max_state_bytes(1)]`");
        match err {
            RunError::Build { error: BuildError::Malformed { what }, .. } => {
                assert!(what.contains("max_state_bytes"), "expected max_state_bytes refusal, got: {what}");
            }
            other => panic!("expected max_state_bytes BuildError::Malformed, got: {other:?}"),
        }
    }

    #[test]
    fn shared_front_caches_fn_row_facts_and_canonical_queries_preserving_read_log() {
        const SRC: &str = r#"#![feature(no_core, lang_items, intrinsics, rustc_attrs)]
#![no_core]

#[lang = "sized"]
trait Sized {}

#[lang = "copy"]
trait Copy {}

impl Copy for u32 {}

#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_in_place"]
pub unsafe fn drop_in_place<T: ?Sized>(_: *mut T) {}

#[lang = "panic_cannot_unwind"]
fn panic_cannot_unwind() -> ! {
    loop {}
}

#[lang = "panic_location"]
struct Location<'a> {
    file: &'a str,
    line: u32,
    col: u32,
}

#[rustc_intrinsic]
const fn caller_location() -> &'static Location<'static>;

struct Token(u32);

impl Drop for Token {
    fn drop(&mut self) {}
}

trait Compute {
    #[track_caller]
    fn compute(&self) -> u32;
}

impl Compute for Token {
    #[inline(never)]
    fn compute(&self) -> u32 {
        self.0 + caller_location().line
    }
}

#[inline(never)]
fn helper<T: Compute>(x: &T) -> u32 {
    x.compute()
}

fn entry_work(v: u32) -> u32 {
    let tok = Token(v);
    let a = tok.compute();
    let b = helper(&tok);
    a + b
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    entry_work(7) as i32
}
"#;

        let alloc = blaze_own::testing::heap().alloc();
        let shared_alloc = blaze_own::testing::heap().shared();
        let shared: SharedLazyFrontHandle = std::sync::Arc::new_in(SharedLazyFront::new_in(shared_alloc), shared_alloc);

        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront {
            package: "shared_query_caches",
            edition: "blaze-2026.11",
            shelf: None,
            overflow: OverflowChecks::Off,
        };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let value_key = |name| test_item_key(&names, alloc, name, Namespace::Values);
        let main_key = value_key("main");
        let work_key = value_key("entry_work");

        let ground = PortableTys::new_in(alloc);
        let work_name = instance_name(work_key, List::EMPTY, ground.view(), alloc);

        // Worker A: populates `fn_row_facts`, `resolve_cache`, `drop_impl_cache`, and `track_caller_cache`.
        let frame_a = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame_a");
        let mut lazy_a = crate::must_ok(LazyProgram::new(&names, &frame_a, &files, Some(main_key), alloc), "lazy_a");
        lazy_a.attach_shared(&shared);
        let mut state_a = crate::must_ok(test_maker(&lazy_a, main_key, blaze_build::Panic::Unwind, alloc), "state_a");
        use crate::front2::program::lazy::typed::TileTyping;
        use crate::run::closure::AlwaysCheck;
        let mut typing_a = TileTyping::new(AlwaysCheck, &shared, alloc);
        let mut checks_a = CheckCount::default();
        let mut entry_a = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_a,
            &mut typing_a,
            &mut state_a,
            &mut checks_a,
            work_key,
            work_name.as_slice(),
            &mut entry_a,
        )
        .unwrap_or_else(|e| panic!("worker A entry_work failed: {e}"));

        let stats_after_a = shared.stats();
        assert!(stats_after_a.fn_row_facts_puts >= 1, "worker A must populate fn_row_facts");
        assert!(stats_after_a.resolve_puts >= 1, "worker A must populate resolve_cache");
        assert!(stats_after_a.drop_impl_puts >= 1, "worker A must populate drop_impl_cache");
        assert!(stats_after_a.track_caller_puts >= 1, "worker A must populate track_caller_cache");

        // Worker B: fresh `LazyProgram` and fresh `MakerState` sharing `shared` must hit every
        // shared cache AND emit a byte-for-byte identical entry (including exact `ReadLog` rows).
        let frame_b = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame_b");
        let mut lazy_b = crate::must_ok(LazyProgram::new(&names, &frame_b, &files, Some(main_key), alloc), "lazy_b");
        lazy_b.attach_shared(&shared);
        let mut state_b = crate::must_ok(test_maker(&lazy_b, main_key, blaze_build::Panic::Unwind, alloc), "state_b");
        let mut typing_b = TileTyping::new(AlwaysCheck, &shared, alloc);
        let mut checks_b = CheckCount::default();
        let mut entry_b = Covariant::new(CapVec::new(), alloc);
        make_instance(
            &mut lazy_b,
            &mut typing_b,
            &mut state_b,
            &mut checks_b,
            work_key,
            work_name.as_slice(),
            &mut entry_b,
        )
        .unwrap_or_else(|e| panic!("worker B entry_work failed: {e}"));

        let stats_after_b = shared.stats();
        assert!(stats_after_a.typed_puts > 0, "first worker must share live checked columns");
        assert!(stats_after_b.typed_hits > stats_after_a.typed_hits, "fresh epoch must reuse checked columns");
        assert!(stats_after_b.fn_row_facts_hits >= 1, "worker B must hit shared fn_row_facts");
        assert!(stats_after_b.resolve_hits >= 1, "worker B must hit shared resolve_cache");
        assert!(stats_after_b.drop_impl_hits >= 1, "worker B must hit shared drop_impl_cache");
        assert!(stats_after_b.track_caller_hits >= 1, "worker B must hit shared track_caller_cache");

        let view_a = crate::must_ok(EntryView::read(entry_a.as_slice()), "worker A entry view");
        let view_b = crate::must_ok(EntryView::read(entry_b.as_slice()), "worker B entry view");
        assert!(view_a.reads_count() > 0, "entry_work must record non-empty ReadLog");
        assert_eq!(
            view_a.reads_count(),
            view_b.reads_count(),
            "shared query cache hits must preserve exact ReadLog row count (Rules 21, 25)"
        );
        for (ra, rb) in view_a.reads().zip(view_b.reads()) {
            let (qa, aa) = crate::must_ok(ra, "worker A read row");
            let (qb, ab) = crate::must_ok(rb, "worker B read row");
            assert_eq!(qa, qb, "shared query cache hit must record identical ReadLog question");
            assert_eq!(aa, ab, "shared query cache hit must record identical ReadLog answer");
        }
        assert_eq!(
            entry_a.as_slice(),
            entry_b.as_slice(),
            "worker B hitting SharedLazyFront caches must produce byte-identical code entry (Rule 25)"
        );
    }

    #[test]
    fn vtable_fanout_shares_shapes_and_deduplicates_exact_tables_per_attempt() {
        use blaze_build::vtable::{ObjectTrait, VtableRef};

        let alloc = blaze_own::testing::heap().alloc();
        let queries = core::cell::Cell::new(0);
        let facts = |_: ItemKey| {
            queries.set(queries.get() + 1);
            Some(ObjectTrait {
                supers: &[], tys: PTys::EMPTY, methods: &[], shape: blaze_ids::ContentId([0; 32]),
            })
        };
        for attempt in 1..=2 {
            let mut reach = super::Reach::new_in(alloc);
            for concrete in 0..108 {
                let table = VtableRef {
                    concrete: PTy(concrete), principal: ItemKey(13), args: List::EMPTY, slot_mask: None,
                };
                assert!(crate::must_ok(reach.visit_table(table, &facts), "shape").is_some());
                assert!(crate::must_ok(reach.visit_table(table, &facts), "repeat").is_none());
                let witness = VtableRef { slot_mask: Some(1), ..table };
                assert!(crate::must_ok(reach.visit_table(witness, &facts), "witness").is_some());
                let other = VtableRef { args: List { start: 0, len: 1 }, ..table };
                assert!(crate::must_ok(reach.visit_table(other, &facts), "other args").is_some());
            }
            assert_eq!(queries.get(), attempt);
        }
    }

    #[test]
    fn failed_supertable_stays_visible_to_later_roots() {
        let mut reach = super::Reach::new_in(blaze_own::testing::heap().alloc());
        let table = blaze_build::vtable::VtableRef {
            concrete: PTy(0), principal: ItemKey(13), args: List::EMPTY, slot_mask: None,
        };
        let before = reach.tables.len();
        assert!(reach.visit_table(table, |_| None).is_err());
        reach.rewind_tables(before);
        assert!(reach.visit_table(table, |_| None).is_err());
    }

    #[test]
    fn table_symbols_share_only_successful_identical_ground_forests() {
        use blaze_build::vtable::VtableRef;

        let alloc = blaze_own::testing::heap().alloc();
        let mut ground = PortableTys::new_in(alloc);
        let mut cache = super::QueryCache::new_in(alloc);
        let table = VtableRef { concrete: PTy(0), principal: ItemKey(13), args: List::EMPTY, slot_mask: None };
        assert!(cache.table_symbol(table, ground.view(), alloc).is_err());
        assert!(cache.refs.vtables.is_empty());
        let concrete = crate::must_ok(ground.intern(PNode::Bool), "bool");
        let other = crate::must_ok(ground.intern(PNode::Char), "char");
        let args = crate::must_ok(ground.intern_list(&[other]), "args");
        let table = VtableRef { concrete, ..table };
        for want in [
            table,
            VtableRef { concrete: other, ..table },
            VtableRef { principal: ItemKey(14), ..table },
            VtableRef { args, ..table },
            VtableRef { slot_mask: Some(1), ..table },
        ] {
            let expected = crate::must_ok(crate::symbols::vtable_symbol(want, ground.view(), alloc), "symbol");
            for _ in 0..2 {
                assert_eq!(crate::must_ok(cache.table_symbol(want, ground.view(), alloc), "cache"), expected);
            }
        }
        assert_eq!(cache.refs.vtables.len(), 5);
    }

    #[test]
    fn missing_methods_keep_the_first_instance_per_row() {
        use crate::callee_shown::CalleeGap;

        let mut gaps = super::RefGaps::new_in(blaze_own::testing::heap().alloc());
        let row = ItemKey(5);
        let first = super::Instance { item: ItemKey(6), args: List { start: 1, len: 2 } };
        gaps.record_untabled(row, first, CalleeGap::VtableWord);
        gaps.record_untabled(row, super::Instance { item: row, args: List::EMPTY }, CalleeGap::NotTabled);
        let missing = crate::must_some(gaps.untabled.pop(), "missing row");
        assert_eq!(missing.key, row);
        assert_eq!(missing.callee, first);
        assert_eq!(missing.gap, CalleeGap::VtableWord);
        assert!(gaps.untabled.is_empty());
    }

    #[test]
    fn drop_glue_elided_and_vtables_share_one_canonical_noop_drop_glue() {
        use crate::front_words::FnLang;

        // Case A: Direct `drop_glue` calls on multiple `!needs_drop` types (NO vtables) ->
        // ZERO `drop_glue` Walk rows!
        const SRC_DIRECT: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "pointee_sized"]
trait PointeeSized {}

#[lang = "meta_sized"]
trait MetaSized: PointeeSized {}

#[lang = "sized"]
trait Sized: MetaSized {}

#[lang = "copy"]
trait Copy {}

impl Copy for u32 {}
impl Copy for u64 {}
impl Copy for bool {}
impl Copy for i32 {}

#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_glue"]
pub unsafe fn drop_glue<T: PointeeSized>(_: *mut T) {}

#[lang = "panic_cannot_unwind"]
fn panic_cannot_unwind() -> ! {
    loop {}
}

struct NoDropA(u32);
struct NoDropB(u64, u64);
struct NoDropC(bool);

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let mut a = NoDropA(1);
    let mut b = NoDropB(2, 3);
    let mut c = NoDropC(true);
    let mut n: u64 = 4;
    unsafe {
        drop_glue(&mut a as *mut NoDropA);
        drop_glue(&mut b as *mut NoDropB);
        drop_glue(&mut c as *mut NoDropC);
        drop_glue(&mut n as *mut u64);
    }
    (a.0 as i32) + (b.0 as i32) + (b.1 as i32) + (n as i32)
}
"#;

        // Case B: 4 distinct `!needs_drop` types + 1 `Drop` type ALL coerced to `&dyn Speak`
        // (creating 5 vtables) + direct `drop_glue` calls ->
        // ALL 4 `!needs_drop` vtables share ONE canonical `drop_glue::<()>` row (0 per-type
        // `drop_glue::<NoDrop*>` rows!), while `TrackedDrop` gets its own `drop_glue::<TrackedDrop>`.
        const SRC_VTABLE: &str = r#"#![feature(no_core, lang_items)]
#![no_core]
#![no_main]

#[lang = "pointee_sized"]
trait PointeeSized {}

#[lang = "meta_sized"]
trait MetaSized: PointeeSized {}

#[lang = "sized"]
trait Sized: MetaSized {}

#[lang = "copy"]
trait Copy {}

impl Copy for u32 {}
impl Copy for u64 {}
impl Copy for bool {}
impl Copy for i32 {}

#[lang = "unsize"]
trait Unsize<T: PointeeSized> {}

#[lang = "coerce_unsized"]
trait CoerceUnsized<T> {}

#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_glue"]
pub unsafe fn drop_glue<T: PointeeSized>(_: *mut T) {}

#[lang = "panic_cannot_unwind"]
fn panic_cannot_unwind() -> ! {
    loop {}
}

trait Speak {
    fn score(&self) -> i32;
}

struct NoDropA(i32);
struct NoDropB(i32, i32);
struct NoDropC(bool);
struct NoDropD(u64);

impl Speak for NoDropA { fn score(&self) -> i32 { self.0 } }
impl Speak for NoDropB { fn score(&self) -> i32 { self.0 + self.1 } }
impl Speak for NoDropC { fn score(&self) -> i32 { if self.0 { 3 } else { 0 } } }
impl Speak for NoDropD { fn score(&self) -> i32 { self.0 as i32 } }

static mut DROPPED: i32 = 0;

struct TrackedDrop(i32);

impl Drop for TrackedDrop {
    fn drop(&mut self) {
        unsafe { DROPPED = DROPPED + self.0; }
    }
}

impl Speak for TrackedDrop {
    fn score(&self) -> i32 { self.0 }
}

#[inline(never)]
fn call_dyn(x: &dyn Speak) -> i32 {
    x.score()
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let mut total = 0;
    {
        let mut a = NoDropA(1);
        let mut b = NoDropB(2, 4);
        let mut c = NoDropC(true);
        let mut d = NoDropD(5);
        let t = TrackedDrop(10);
        unsafe {
            drop_glue(&mut a as *mut NoDropA);
            drop_glue(&mut b as *mut NoDropB);
            drop_glue(&mut c as *mut NoDropC);
            drop_glue(&mut d as *mut NoDropD);
        }
        total = total + call_dyn(&a as &dyn Speak);
        total = total + call_dyn(&b as &dyn Speak);
        total = total + call_dyn(&c as &dyn Speak);
        total = total + call_dyn(&d as &dyn Speak);
        total = total + call_dyn(&t as &dyn Speak);
    }
    total + unsafe { DROPPED }
}
"#;

        let walk_drop_rows = |src: &'static str, pkg: &'static str| -> (usize, u8) {
            let alloc = blaze_own::testing::heap().alloc();
            let files = [SourceFile { path: "src/main.rs", text: src }];
            let tc = Toolchain::none(alloc);
            let new = NewFront { package: pkg, edition: "2024", shelf: None, overflow: OverflowChecks::Off };
            let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
                .unwrap_or_else(|e| panic!("texts: {e}"));
            let user = texts.user();
            let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
            let crates = inputs.crates();
            let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
            let main_key = test_item_key(&names, alloc, "main", Namespace::Values);

            let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
            let mut lazy = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main_key), alloc), "lazy");
            let drop_glue_key = crate::must_some(lazy.fn_lang(FnLang::DropInPlace), "drop_glue lang item");
            let mut state = crate::must_ok(test_maker(&lazy, main_key, blaze_build::Panic::Unwind, alloc), "state");
            let mut typing = SecondCheck;
            let mut checks = CheckCount::default();

            let mut walk = walk_main(main_key, 128, alloc);

            let mut row = 0usize;
            let mut drop_rows = 0usize;
            while row < walk.len() {
                let tabled = walk.tabled(row);
                if tabled == drop_glue_key {
                    drop_rows += 1;
                }
                let mut entry = Covariant::new(CapVec::new(), alloc);
                make_instance(&mut lazy, &mut typing, &mut state, &mut checks, tabled, walk.name(row), &mut entry)
                    .unwrap_or_else(|e| panic!("make_instance row {row}: {e}"));
                let view = crate::must_ok(EntryView::read(entry.as_slice()), "EntryView");
                let declared = crate::must_ok(declared_instances(&view, alloc), "each_declared");
                for decl in declared.iter() {
                    crate::must_ok(walk.root::<&str>((decl.tabled, decl.name), 128), "walk.root");
                }
                row += 1;
            }
            let exit = run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared())
                .unwrap_or_else(|e| panic!("run {pkg}: {e}"));
            (drop_rows, exit)
        };

        let (direct_drops, direct_exit) = walk_drop_rows(SRC_DIRECT, "drop_direct_elide");
        bstd::test::assert_eq!(
            direct_drops, 0,
            "direct drop_glue calls on 4 !needs_drop types must produce ZERO drop_glue Walk rows"
        );
        bstd::test::assert_eq!(direct_exit, 10);

        let (vtable_drops, vtable_exit) = walk_drop_rows(SRC_VTABLE, "drop_vtable_shared");
        bstd::test::assert_eq!(
            vtable_drops, 2,
            "4 !needs_drop vtables + 1 Drop vtable must produce EXACTLY 2 drop_glue Walk rows (1 shared noop_drop_glue<()> + 1 TrackedDrop), not 5!"
        );
        // 1 + (2+4) + 3 + 5 + 10 + 10 (from TrackedDrop::drop) = 35
        bstd::test::assert_eq!(vtable_exit, 35);
    }

    #[test]
    fn walk_insertion_deduplicates_layout_identical_generics_and_ptr_metadata_while_preserving_type_identity() {
        const SRC: &str = r#"#![feature(no_core, lang_items, intrinsics, rustc_attrs)]
#![no_core]
#![no_main]

#[lang = "pointee_sized"]
trait PointeeSized {}

#[lang = "meta_sized"]
trait MetaSized: PointeeSized {}

#[lang = "sized"]
trait Sized: MetaSized {}

#[lang = "copy"]
trait Copy {}

#[lang = "unsize"]
trait Unsize<T: PointeeSized> {}

#[lang = "coerce_unsized"]
trait CoerceUnsized<T> {}

impl Copy for u8 {}
impl Copy for u32 {}
impl Copy for u64 {}
impl Copy for i32 {}
impl Copy for i64 {}
impl Copy for usize {}
impl Copy for f64 {}
impl Copy for bool {}
impl Copy for () {}
impl<T: PointeeSized> Copy for *const T {}
impl<T: PointeeSized> Copy for *mut T {}
impl<T: PointeeSized> Copy for &T {}

#[lang = "pointee_trait"]
trait Pointee: PointeeSized {
    #[lang = "metadata_type"]
    type Metadata: Copy;
}

#[rustc_intrinsic]
const fn ptr_metadata<P: PointeeSized, M>(ptr: *const P) -> M;

#[rustc_intrinsic]
const fn type_name<T: PointeeSized>() -> &'static str;

#[lang = "panic_cannot_unwind"]
fn panic_cannot_unwind() -> ! {
    loop {}
}

struct TagA(u32);
struct TagB(u64);

#[inline(never)]
fn id<T>(x: T) -> T {
    x
}

#[inline(never)]
pub const fn metadata<T: PointeeSized>(ptr: *const T) -> <T as Pointee>::Metadata {
    ptr_metadata(ptr)
}

#[inline(never)]
fn type_name_len<T>() -> usize {
    let s: &'static str = const { type_name::<T>() };
    ptr_metadata::<str, usize>(s as *const str)
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let a = TagA(1);
    let b = TagB(2);
    let u = id::<u64>(10);
    let i = id::<i64>(20);
    let z = id::<usize>(30);
    let pa = id::<*const TagA>(&a as *const TagA);
    let pb = id::<*const TagB>(&b as *const TagB);
    let f = id::<f64>(4.0);
    let _ = metadata::<TagA>(pa);
    let _ = metadata::<TagB>(pb);
    let _ = metadata::<u32>(&a.0 as *const u32);
    let s1: &[u32] = &[1, 2, 3];
    let s2: &[u64] = &[10, 20];
    let s3: &str = "abcd";
    let m1 = metadata::<[u32]>(s1 as *const [u32]);
    let m2 = metadata::<[u64]>(s2 as *const [u64]);
    let m3 = metadata::<str>(s3 as *const str);
    let n_u64 = type_name_len::<u64>();
    let n_tag_a = type_name_len::<TagA>();
    let diff = if n_u64 != n_tag_a { 1 } else { 0 };
    (u as i32) + (i as i32) + (z as i32) + (f as i32) + (m1 as i32) + (m2 as i32) + (m3 as i32) + diff
}
"#;

        let alloc = blaze_own::testing::heap().alloc();
        let shared_alloc = blaze_own::testing::heap().shared();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "walk_poly_dedup", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let value_key = |name| test_item_key(&names, alloc, name, Namespace::Values);
        let main_key = value_key("main");
        let id_key = value_key("id");
        let meta_key = value_key("metadata");
        let tname_key = value_key("type_name_len");

        let shared: SharedLazyFrontHandle =
            SharedLazyFrontHandle::new_in(SharedLazyFront::new_in(shared_alloc), shared_alloc);
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut lazy = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main_key), alloc), "lazy");
        lazy.attach_shared(&shared);
        let mut state = crate::must_ok(test_maker(&lazy, main_key, blaze_build::Panic::Unwind, alloc), "state");
        let mut typing = SecondCheck;
        let mut checks = CheckCount::default();

        let mut walk = walk_main(main_key, 128, alloc);

        let mut id_rows = 0usize;
        let mut meta_rows = 0usize;
        let mut tname_rows = 0usize;
        let mut row = 0usize;
        while row < walk.len() {
            let tabled = walk.tabled(row);
            if tabled == id_key {
                id_rows += 1;
            } else if tabled == meta_key {
                meta_rows += 1;
            } else if tabled == tname_key {
                tname_rows += 1;
            }
            let mut entry = Covariant::new(CapVec::new(), alloc);
            make_instance(&mut lazy, &mut typing, &mut state, &mut checks, tabled, walk.name(row), &mut entry)
                .unwrap_or_else(|e| panic!("make_instance row {row}: {e}"));
            let view = crate::must_ok(EntryView::read(entry.as_slice()), "EntryView");
            let declared = crate::must_ok(declared_instances(&view, alloc), "each_declared");
            for decl in declared.iter() {
                crate::must_ok(walk.root::<&str>((decl.tabled, decl.name), 128), "walk.root");
            }
            row += 1;
        }

        // Rule 23 causal assertions:
        // - On this 64-bit target u64 and usize share, i64 stays signed.
        // - `id::<*const TagA>`, `id::<*const TagB>` merge -> 1 Walk row (`*const ()`)
        // - `id::<f64>` stays distinct -> 1 Walk row (`f64`)
        // Four rows for six concrete instantiations.
        bstd::test::assert_eq!(
            id_rows, 4,
            "id must keep distinct unsigned, signed, pointer and floating-point classes"
        );
        // - `metadata::<TagA/TagB/u32>` merge -> 1 Walk row (`()`)
        // - `metadata::<[u32]/[u64]/str>` merge -> 1 Walk row (`[u8]`)
        // Total `metadata` Walk rows = 2 (down from 6 concrete instantiations!).
        bstd::test::assert_eq!(
            meta_rows, 2,
            "ptr::metadata across 3 thin + 3 slice/str types must collapse from 6 -> 2 Walk rows"
        );
        // - `type_name_len::<u64>` vs `type_name_len::<TagA>` MUST stay 2 distinct Walk rows!
        bstd::test::assert_eq!(
            tname_rows, 2,
            "type_name::<T>() reflection functions MUST NOT merge across distinct types"
        );
        assert!(
            state.poly_stats().canonicalized_calls >= 7,
            "expected >= 7 Walk-insertion canonicalized calls, got {}",
            state.poly_stats().canonicalized_calls
        );

        // End-to-end execution check: 10 + 20 + 30 + 4 + 3 + 2 + 4 + 1 = 74.
        let exit = run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared())
            .unwrap_or_else(|e| panic!("run walk_poly_dedup: {e}"));
        bstd::test::assert_eq!(exit, 74);
    }

    const IMPL_PARENT_CANON_SOURCE: &str = r#"#![feature(no_core, lang_items, intrinsics, rustc_attrs)]
#![no_core]
#![no_main]

#[lang = "pointee_sized"]
trait PointeeSized {}

#[lang = "meta_sized"]
trait MetaSized: PointeeSized {}

#[lang = "sized"]
trait Sized: MetaSized {}

#[lang = "copy"]
trait Copy {}

#[lang = "drop"]
trait Drop {
    fn drop(&mut self);
}

#[lang = "drop_glue"]
pub unsafe fn drop_glue<T: PointeeSized>(_: *mut T) {}

#[lang = "phantom_data"]
struct PhantomData<T: PointeeSized>;

impl Copy for u8 {}
impl Copy for i8 {}
impl Copy for u32 {}
impl Copy for i32 {}
impl Copy for u64 {}
impl Copy for usize {}
impl Copy for bool {}
impl Copy for () {}
impl<T: PointeeSized> Copy for *const T {}
impl<T: PointeeSized> Copy for *mut T {}
impl<T: PointeeSized> Copy for &T {}
impl<T: PointeeSized> Copy for PhantomData<T> {}

#[rustc_intrinsic]
const fn type_name<T: PointeeSized>() -> &'static str;

#[rustc_intrinsic]
const fn ptr_metadata<P: PointeeSized, M>(ptr: *const P) -> M;

#[lang = "panic_cannot_unwind"]
fn panic_cannot_unwind() -> ! {
    loop {}
}

struct TagA;
struct TagB;
struct TagC;

// 1. Unused parent param: `Idx<Tag>`
struct Idx<Tag>(u32, PhantomData<Tag>);

impl<Tag> Idx<Tag> {
    #[inline(never)]
    fn raw(self) -> u32 {
        self.0
    }
}

// 2. OpaquePtr parent param: `MiniVec<T>` (even with `impl Drop` on `MiniVec<T>`)
struct MiniVec<T> {
    ptr: *const T,
    len: usize,
}

impl<T> Drop for MiniVec<T> {
    fn drop(&mut self) {}
}

impl<T> MiniVec<T> {
    #[inline(never)]
    fn len(&self) -> usize {
        self.len
    }

    #[inline(never)]
    fn as_ptr(&self) -> *const T {
        self.ptr
    }
}

// 3. LayoutOnly parent param: `MyOpt<T>` (`Option<T>` equivalent)
enum MyOpt<T> {
    None,
    Some(T),
}

impl<T> MyOpt<T> {
    #[inline(never)]
    fn is_some(&self) -> bool {
        match self {
            MyOpt::Some(_) => true,
            MyOpt::None => false,
        }
    }
}

// 4. Soundness negative: reflection on `impl<T>` parent param MUST stay Concrete!
struct ReflBox<T>(PhantomData<T>);

impl<T> ReflBox<T> {
    #[inline(never)]
    fn name_len(&self) -> usize {
        let s: &'static str = const { type_name::<T>() };
        ptr_metadata::<str, usize>(s as *const str)
    }
}

// 5. Soundness negative: `needs_drop` types under `LayoutOnly` MUST stay Concrete!
struct DropA(u64);
struct DropB(u64);
impl Drop for DropA { fn drop(&mut self) {} }
impl Drop for DropB { fn drop(&mut self) {} }

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    // 3 distinct Idx<Tag>::raw calls -> MUST collapse to 1 Walk row (`Idx<()>::raw`)!
    let i1 = Idx::<TagA>(3, PhantomData);
    let i2 = Idx::<TagB>(4, PhantomData);
    let i3 = Idx::<TagC>(5, PhantomData);
    let sum_idx = i1.raw() + i2.raw() + i3.raw(); // 12

    // 3 distinct MiniVec<T>::len & as_ptr calls -> MUST collapse to 1 Walk row each!
    let a: u8 = 1;
    let b: u64 = 2;
    let d_a = DropA(10);
    let v1 = MiniVec::<u8> { ptr: &a as *const u8, len: 2 };
    let v2 = MiniVec::<u64> { ptr: &b as *const u64, len: 3 };
    let v3 = MiniVec::<DropA> { ptr: &d_a as *const DropA, len: 4 };
    let sum_vec = v1.len() + v2.len() + v3.len(); // 9
    let p1 = v1.as_ptr() as usize;
    let p2 = v2.as_ptr() as usize;
    let p3 = v3.as_ptr() as usize;
    let ptr_ok = if p1 != 0 && p2 != 0 && p3 != 0 { 1 } else { 0 };

    // MyOpt<T>::is_some across:
    // - `*const u8` & `*const u64` -> 1 Walk row (`*const ()`)
    // - u32 and i32 retain distinct signedness despite identical register widths.
    // - `u8` (Zext) & `i8` (Sext) -> 2 distinct Walk rows!
    // - `&u8` (NON_NULL niche) vs `*const u8` (no niche) -> distinct! (`&u8` & `&u64` share 1 row)
    // - `DropA` & `DropB` (`needs_drop`) -> 2 distinct Walk rows!
    // Eight MyOpt::is_some rows for ten concrete instantiations.
    let o_pu8 = MyOpt::Some(&a as *const u8);
    let o_pu64 = MyOpt::Some(&b as *const u64);
    let o_u32 = MyOpt::Some(10u32);
    let o_i32 = MyOpt::Some(-5i32);
    let o_u8 = MyOpt::Some(1u8);
    let o_i8 = MyOpt::Some(-1i8);
    let o_ru8 = MyOpt::Some(&a);
    let o_ru64 = MyOpt::Some(&b);
    let o_da = MyOpt::Some(DropA(1));
    let o_db = MyOpt::Some(DropB(2));
    let mut some_cnt: i32 = 0;
    if o_pu8.is_some() { some_cnt = some_cnt + 1; }
    if o_pu64.is_some() { some_cnt = some_cnt + 1; }
    if o_u32.is_some() { some_cnt = some_cnt + 1; }
    if o_i32.is_some() { some_cnt = some_cnt + 1; }
    if o_u8.is_some() { some_cnt = some_cnt + 1; }
    if o_i8.is_some() { some_cnt = some_cnt + 1; }
    if o_ru8.is_some() { some_cnt = some_cnt + 1; }
    if o_ru64.is_some() { some_cnt = some_cnt + 1; }
    if o_da.is_some() { some_cnt = some_cnt + 1; }
    if o_db.is_some() { some_cnt = some_cnt + 1; }

    // Reflection negative control: ReflBox<u32> vs ReflBox<TagA> MUST stay 2 Walk rows!
    let r1 = ReflBox::<u32>(PhantomData);
    let r2 = ReflBox::<TagA>(PhantomData);
    let refl_ok = if r1.name_len() != r2.name_len() { 1 } else { 0 };

    // 12 + 9 + 1 + 10 + 1 = 33
    (sum_idx as i32) + (sum_vec as i32) + ptr_ok + some_cnt + refl_ok
}
"#;

    #[test]
    fn walk_insertion_deduplicates_impl_parent_params_across_unused_opaque_layout_and_preserves_soundness() {
        let alloc = blaze_own::testing::heap().alloc();
        let shared_alloc = blaze_own::testing::heap().shared();
        let files = [SourceFile { path: "src/main.rs", text: IMPL_PARENT_CANON_SOURCE }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "walk_impl_parent_canon", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Unwind)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let main_key = test_item_key(&names, alloc, "main", Namespace::Values);

        let shared: SharedLazyFrontHandle =
            SharedLazyFrontHandle::new_in(SharedLazyFront::new_in(shared_alloc), shared_alloc);

        let run_walk = |shared_handle: &SharedLazyFrontHandle| {
            let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
            let mut lazy = crate::must_ok(LazyProgram::new(&names, &frame, &files, Some(main_key), alloc), "lazy");
            lazy.attach_shared(shared_handle);
            let mut state = crate::must_ok(test_maker(&lazy, main_key, blaze_build::Panic::Unwind, alloc), "state");
            let mut typing = SecondCheck;
            let mut checks = CheckCount::default();

            let mut walk = walk_main(main_key, 256, alloc);

            let mut counts_by_path = Covariant::new(CapMap::<std::string::String, usize>::new(), alloc);
            let mut main_entry_bytes = Covariant::new(CapVec::new(), alloc);
            let mut row = 0usize;
            while row < walk.len() {
                let tabled = walk.tabled(row);
                let mut entry = Covariant::new(CapVec::new(), alloc);
                make_instance(&mut lazy, &mut typing, &mut state, &mut checks, tabled, walk.name(row), &mut entry)
                    .unwrap_or_else(|e| panic!("make_instance row {row}: {e}"));
                if row == 0 {
                    with alloc = alloc {
                        main_entry_bytes.extend_from_slice(entry.as_slice());
                    }
                }
                if let Some(fi) = crate::seam::FrontEnd::fn_index(&lazy, tabled) {
                    let path = std::string::String::from(crate::seam::FrontEnd::function(&lazy, fi).path);
                    let leaf = path.rsplit("::").next().unwrap_or(path.as_str()).to_owned();
                    with alloc = alloc {
                        *counts_by_path.entry(leaf).or_insert(0) += 1;
                    }
                }
                let view = crate::must_ok(EntryView::read(entry.as_slice()), "EntryView");
                let declared = crate::must_ok(declared_instances(&view, alloc), "each_declared");
                for decl in declared.iter() {
                    crate::must_ok(walk.root::<&str>((decl.tabled, decl.name), 256), "walk.root");
                }
                row += 1;
            }
            (counts_by_path, state.poly_stats(), main_entry_bytes)
        };

        // Worker A: cold SharedLazyFront -> computes & publishes AdtParamUse + WitnessFreePlan!
        let (counts_a, stats_a, main_bytes_a) = run_walk(&shared);
        let shared_after_a = shared.stats();
        assert!(
            shared_after_a.adt_param_use_puts >= 3,
            "Worker A must publish AdtParamUse for Idx, MiniVec, MyOpt into SharedLazyFront, got {}",
            shared_after_a.adt_param_use_puts
        );
        assert!(
            shared_after_a.poly_witness_puts >= 4,
            "Worker A must publish impl<T> witness-free plans into SharedLazyFront, got {}",
            shared_after_a.poly_witness_puts
        );

        // Rule 23 causal Walk-insertion row-count assertions:
        bstd::test::assert_eq!(counts_a.get().0.get("raw").copied().unwrap_or(0), 1, "Idx<TagA/B/C>::raw must collapse 3 -> 1 Walk row");
        bstd::test::assert_eq!(counts_a.get().0.get("len").copied().unwrap_or(0), 1, "MiniVec<u8/u64/DropA>::len must collapse 3 -> 1 Walk row");
        bstd::test::assert_eq!(counts_a.get().0.get("as_ptr").copied().unwrap_or(0), 1, "MiniVec<u8/u64/DropA>::as_ptr must collapse 3 -> 1 Walk row");
        bstd::test::assert_eq!(
            counts_a.get().0.get("is_some").copied().unwrap_or(0),
            8,
            "MyOpt::is_some needs *const (), u32, i32, u8, i8, &(), DropA and DropB"
        );
        bstd::test::assert_eq!(
            counts_a.get().0.get("name_len").copied().unwrap_or(0),
            2,
            "ReflBox<T>::name_len (type_name::<T>) MUST stay 2 distinct Walk rows"
        );
        assert!(
            stats_a.canonicalized_calls >= 12,
            "expected >= 12 Walk-insertion canonicalized impl<T> calls, got {}",
            stats_a.canonicalized_calls
        );

        // Worker B: fresh LazyProgram sharing `shared` -> hits `poly_witness_free` in O(1) AND
        // emits byte-for-byte identical `main` entry (Rule 25)!
        let (_counts_b, _stats_b, main_bytes_b) = run_walk(&shared);
        let shared_after_b = shared.stats();
        assert!(
            shared_after_b.poly_witness_hits >= 4,
            "Worker B must hit SharedLazyFront::poly_witness_free for impl<T> methods, got {}",
            shared_after_b.poly_witness_hits
        );
        assert_eq!(
            main_bytes_a.as_slice(),
            main_bytes_b.as_slice(),
            "Worker B hitting SharedLazyFront impl<T> plans must emit byte-identical entry (Rule 25)"
        );

        // End-to-end native execution check: 12 + 9 + 1 + 10 + 1 = 33.
        let exit = run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared())
            .unwrap_or_else(|e| panic!("run walk_impl_parent_canon: {e}"));
        bstd::test::assert_eq!(exit, 33);
    }

    #[test]
    fn direct_isel_live_cold_jit_causal_hits_and_native_arm64_equivalence() {
        use super::{BuildSink, BuiltLir, run_instance_loop};
        use crate::code_records::{DirectIselCounters, InstanceNames, try_emit_direct_fast_isel_a64};

        const SRC: &str = r#"#![feature(no_core, lang_items, rustc_attrs)]
#![no_core]
#![no_main]

#[lang = "pointee_sized"]
trait PointeeSized {}

#[lang = "meta_sized"]
trait MetaSized: PointeeSized {}

#[lang = "sized"]
trait Sized: MetaSized {}

#[lang = "copy"]
trait Copy {}

#[lang = "panic_cannot_unwind"]
fn panic_cannot_unwind() -> ! {
    loop {}
}

struct Pair {
    a: i64,
    b: i32,
    c: i64,
}

#[inline(never)]
fn arith_mix(a: i64, b: i64, c: i64) -> i64 {
    let p = a * 7 + b;
    let q = p ^ (a >> 3);
    let d = c | 1;
    if b > c { q - d } else { q + d }
}

#[inline(never)]
fn struct_fold(a: i64, b: i32, c: i64) -> i64 {
    let p = Pair { a, b: b + 5, c };
    p.a + (p.b as i64) + p.c
}

#[inline(never)]
fn float_blend(x: f64, y: f64, z: f64) -> f64 {
    let p = x * y + z;
    if p > z { p - y } else { p + x }
}

#[inline(never)]
fn wide_i128(a: u64, b: u64) -> u64 {
    let w = (a as u128) * (b as u128);
    ((w >> 64) ^ w) as u64
}

#[inline(never)]
fn sum_loop(n: i64) -> i64 {
    let mut i = 1i64;
    let mut acc = 0i64;
    while i <= n {
        acc = acc + i;
        i = i + 1;
    }
    acc
}

#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    let a = arith_mix(13, 99, 5);
    let b = struct_fold(10, 20, 30);
    let f = float_blend(2.5, 4.0, 1.0);
    let w = wide_i128(0x1234_5678_9abc_def0, 0x0fed_cba9_8765_4321);
    let s = sum_loop(10);
    let ok = a == 186 && b == 65 && f == 7.0 && w != 0 && s == 55;
    if ok { 42 } else { 1 }
}
"#;

        let alloc = blaze_own::testing::heap().alloc();
        let files = [SourceFile { path: "src/main.rs", text: SRC }];
        let tc = Toolchain::none(alloc);
        let new = NewFront { package: "ladder", edition: "2024", shelf: None, overflow: OverflowChecks::Off };
        let texts = crate::program_texts::ProgramTexts::new(&files, "src/main.rs", new, &tc, blaze_build::Panic::Abort)
            .unwrap_or_else(|e| panic!("texts: {e}"));
        let user = texts.user();
        let inputs = Inputs::new(&user, &tc).unwrap_or_else(|e| panic!("inputs: {e}"));
        let crates = inputs.crates();
        let names = inputs.resolve(&crates, blaze_own::testing::bump()).unwrap_or_else(|e| panic!("resolve: {e}"));
        let value_key = |name| test_item_key(&names, alloc, name, Namespace::Values);
        let main_key = value_key("main");
        let arith_key = value_key("arith_mix");
        let struct_key = value_key("struct_fold");
        let float_key = value_key("float_blend");
        let wide_key = value_key("wide_i128");
        let loop_key = value_key("sum_loop");

        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "frame");
        let mut lazy = LazyProgram::new(&names, &frame, &files, Some(main_key), alloc)
            .unwrap_or_else(|e| panic!("lazy: {e}"));
        let isa = TEST_ISA;
        let mut state = test_maker(&lazy, main_key, blaze_build::Panic::Abort, alloc).unwrap_or_else(|e| panic!("maker state: {e}"));
        let mut typing = SecondCheck;
        let mut checks = CheckCount::default();

        let no_lir_materialization = |before: DirectIselCounters, after: DirectIselCounters| {
            after.verified_func_materializations == before.verified_func_materializations
                && after.func_sink_op_block_allocs == before.func_sink_op_block_allocs
        };
        let assert_air_streamed = |before: DirectIselCounters, after: DirectIselCounters| {
            assert_eq!(after.air_direct_stream_hits, before.air_direct_stream_hits + 1);
            assert!(no_lir_materialization(before, after), "{before:?} -> {after:?}");
        };

        // 1. Live cold JIT Walk: compile every reachable function via `make_instance` (`BuildSink::Entry`).
        let mut walk = walk_main(main_key, 64, alloc);

        let mut row = 0usize;
        let mut saw_wide = false;
        let mut saw_loop = false;
        let mut streamed_arith = Covariant::new(CapVec::new(), alloc);
        while row < walk.len() {
            let tabled = walk.tabled(row);
            let mut entry = Covariant::new(CapVec::new(), alloc);
            let before = state.direct_isel_stats();
            make_instance(&mut lazy, &mut typing, &mut state, &mut checks, tabled, walk.name(row), &mut entry)
                .unwrap_or_else(|e| panic!("make_instance row {row}: {e}"));
            let after = state.direct_isel_stats();
            if tabled == wide_key {
                saw_wide = true;
                assert_eq!(after.hits, before.hits + 1, "wide_i128 must hit direct isel");
                assert_eq!(after.unsupported, before.unsupported, "wide_i128 must emit directly");
                assert_air_streamed(before, after);
            }
            if tabled == loop_key {
                saw_loop = true;
                assert_eq!(after.unsupported, before.unsupported + 1, "sum_loop must refuse the JIT back-edge");
                assert_eq!(after.hits, before.hits, "sum_loop must take the fallback route");
                assert_eq!(after.air_direct_stream_hits, before.air_direct_stream_hits);
                assert_eq!(after.verified_func_materializations, before.verified_func_materializations + 1);
                assert!(after.func_sink_op_block_allocs > before.func_sink_op_block_allocs);
            }
            let view = EntryView::read(entry.as_slice()).unwrap_or_else(|e| panic!("EntryView row {row}: {e:?}"));
            if tabled == arith_key {
                assert_air_streamed(before, after);
                with alloc = alloc { streamed_arith.extend_from_slice(view.record.bytes()); }
            }
            let declared = declared_instances(&view, alloc).unwrap_or_else(|e| panic!("each_declared row {row}: {e:?}"));
            for decl in declared.iter() {
                let _ = walk
                    .root::<&str>((decl.tabled, decl.name), 64)
                    .unwrap_or_else(|e| panic!("walk.root: {e}"));
            }
            row += 1;
        }

        assert!(saw_wide && saw_loop, "walk must reach both counter controls");
        let stats = state.direct_isel_stats();
        assert!(
            stats.hits >= 5,
            "expected at least five live cold JIT direct hits including wide_i128, got {stats:?}"
        );
        assert!(
            stats.unsupported >= 1,
            "expected a clean fallthrough for the sum_loop JIT back-edge, got {stats:?}"
        );

        // 2. Force the same function through the LIR capture route to exercise the
        // materialization oracle, then compare the direct selector's bzcode10 bytes.
        let mut build_fn_lir = |key: ItemKey| {
            let fn_name = instance_name(key, List::EMPTY, PTys::EMPTY, alloc);
            let mut out: Option<BuiltLir<Alloc<'static>>> = None;
            let mut sink = BuildSink::Lir { alloc, out: &mut out, declared: None };
            let before = state.direct_isel_stats();
            run_instance_loop(&mut lazy, &mut typing, &mut state.core, alloc, &mut checks, key, fn_name.as_slice(), &mut sink)
                .unwrap_or_else(|e| panic!("build_lir: {e}"));
            let after = state.direct_isel_stats();
            assert!(!no_lir_materialization(before, after), "capture bypassed the materialization control");
            assert_eq!(after.air_direct_stream_hits, before.air_direct_stream_hits);
            assert_eq!(after.verified_func_materializations, before.verified_func_materializations + 1);
            assert!(after.func_sink_op_block_allocs > before.func_sink_op_block_allocs);
            crate::must_some(out, "BuiltLir produced")
        };

        let lir_arith = build_fn_lir(arith_key);
        let lir_struct = build_fn_lir(struct_key);
        let lir_float = build_fn_lir(float_key);
        let empty_names = InstanceNames { funcs: &[], statics: &[], c_statics: &[], vtables: &[], tls: &[] };
        let machine = blaze_tier::Machine {
            arch: blaze_tier::Arch::Arm64,
            os: blaze_tier::Os::MacOs,
            features: blaze_tier::Machine::LSE | blaze_tier::Machine::DOTPROD
                | blaze_tier::Machine::CRC32 | blaze_tier::Machine::SHA2,
        };

        let vf_arith = crate::must_ok(blaze_lir::VerifiedFunc::new(lir_arith.func), "verify arith");
        let (dir_arith, _, _) = crate::must_some(crate::must_ok(try_emit_direct_fast_isel_a64(
            vf_arith.verified(), &empty_names, &lir_arith.traps, machine, blaze_emit::CallMode::GotSlot, None, false, &[], false, alloc,
        ), "direct arith ok"), "arith_mix must hit DirectFastIselSink");
        // The independent blaze_tier::record::encode oracle writes to a stored allocator vector.
        let mut materialized_arith = crate::code_records::EncodedRecord::new_in(alloc);
        let sealed = crate::must_ok(blaze_tier::record::seal(dir_arith), "seal arith");
        blaze_tier::record::encode(&sealed, &mut materialized_arith);
        assert_eq!(streamed_arith.as_slice(), materialized_arith.as_slice());
        let (ref_arith, _, _) = crate::must_ok(blaze_emit::emit_opt_record_measured(
            vf_arith.verified(), &empty_names, &blaze_emit::RoutinePlaces::NONE, isa, &lir_arith.traps, alloc,
        ), "ref arith ok");

        let vf_struct = crate::must_ok(blaze_lir::VerifiedFunc::new(lir_struct.func), "verify struct");
        let (dir_struct, _, _) = crate::must_some(crate::must_ok(try_emit_direct_fast_isel_a64(
            vf_struct.verified(), &empty_names, &lir_struct.traps, machine, blaze_emit::CallMode::GotSlot, None, false, &[], false, alloc,
        ), "direct struct ok"), "struct_fold must hit DirectFastIselSink");
        let (ref_struct, _, _) = crate::must_ok(blaze_emit::emit_opt_record_measured(
            vf_struct.verified(), &empty_names, &blaze_emit::RoutinePlaces::NONE, isa, &lir_struct.traps, alloc,
        ), "ref struct ok");

        let vf_float = crate::must_ok(blaze_lir::VerifiedFunc::new(lir_float.func), "verify float");
        let (dir_float, _, _) = crate::must_some(crate::must_ok(try_emit_direct_fast_isel_a64(
            vf_float.verified(), &empty_names, &lir_float.traps, machine, blaze_emit::CallMode::GotSlot, None, false, &[], false, alloc,
        ), "direct float ok"), "float_blend must hit DirectFastIselSink");
        let (ref_float, _, _) = crate::must_ok(blaze_emit::emit_opt_record_measured(
            vf_float.verified(), &empty_names, &blaze_emit::RoutinePlaces::NONE, isa, &lir_float.traps, alloc,
        ), "ref float ok");

        // Check the emitted ARM64 records even on hosts that cannot execute them.
        assert!(!ref_arith.code.is_empty(), "empty arithmetic reference");
        assert!(!dir_struct.code.is_empty(), "empty direct struct_fold");
        assert!(!ref_struct.code.is_empty(), "empty struct_fold reference");
        assert!(!dir_float.code.is_empty(), "empty direct float_blend");
        assert!(!ref_float.code.is_empty(), "empty float_blend reference");

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        #[expect(unsafe_code, reason = "native ARM64 JIT equivalence check between DirectFastIselSink and FuncSink/misel_fast")]
        // SAFETY: both emitters target this host. The three fixtures take and
        // return only scalars, with the AArch64 C register assignments of the
        // function types below. Each mapping stays live through its calls.
        unsafe {
            let arith_code = crate::must_ok(blaze_tier::record::read(&streamed_arith), "read streamed arith");
            let e_dir_a = crate::must_ok(blaze_launch_rt::exec::Executable::new(arith_code.code(), 0), "map streamed arith");
            let e_ref_a = crate::must_ok(blaze_launch_rt::exec::Executable::new(&ref_arith.code, 0), "map ref arith");
            let f_dir_a: extern "C" fn(i64, i64, i64) -> i64 = e_dir_a.as_fn();
            let f_ref_a: extern "C" fn(i64, i64, i64) -> i64 = e_ref_a.as_fn();
            for &(a, b, c) in &[(0, 0, 0), (13, 99, 5), (-77, 12, 999), (1234567, -89, 3)] {
                assert_eq!(f_dir_a(a, b, c), f_ref_a(a, b, c), "arith_mix mismatch for ({a}, {b}, {c})");
            }

            let e_dir_s = crate::must_ok(blaze_launch_rt::exec::Executable::new(&dir_struct.code, 0), "map dir struct");
            let e_ref_s = crate::must_ok(blaze_launch_rt::exec::Executable::new(&ref_struct.code, 0), "map ref struct");
            let f_dir_s: extern "C" fn(i64, i32, i64) -> i64 = e_dir_s.as_fn();
            let f_ref_s: extern "C" fn(i64, i32, i64) -> i64 = e_ref_s.as_fn();
            for &(a, b, c) in &[(10, 20, 30), (-5, i32::MAX, 100), (0, -1, 0)] {
                assert_eq!(f_dir_s(a, b, c), f_ref_s(a, b, c), "struct_fold mismatch for ({a}, {b}, {c})");
            }

            let e_dir_f = crate::must_ok(blaze_launch_rt::exec::Executable::new(&dir_float.code, 0), "map dir float");
            let e_ref_f = crate::must_ok(blaze_launch_rt::exec::Executable::new(&ref_float.code, 0), "map ref float");
            let f_dir_f: extern "C" fn(f64, f64, f64) -> f64 = e_dir_f.as_fn();
            let f_ref_f: extern "C" fn(f64, f64, f64) -> f64 = e_ref_f.as_fn();
            for &(x, y, z) in &[(2.5, 4.0, 1.0), (-3.0, 2.0, 10.0), (0.0, 5.5, -1.25)] {
                assert_eq!(
                    f_dir_f(x, y, z).to_bits(),
                    f_ref_f(x, y, z).to_bits(),
                    "float_blend mismatch for ({x}, {y}, {z})"
                );
            }
        }

        // 3. Full end-to-end live JIT run of the program on Apple Silicon!
        let exit = run(&files, "src/main.rs", None, new, blaze_own::testing::heap().shared())
            .unwrap_or_else(|e| panic!("live JIT run failed: {e}"));
        assert_eq!(exit, 42);
    }
}
