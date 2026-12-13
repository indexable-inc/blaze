//! Native machine-code emission (`blaze-emit`), `bzcode10` sealing (`blaze-tier`), and
//! standalone Mach-O/ELF linking + structural verification (`blaze-export`).

use blaze_build::instance_key;
use blaze_build::tls::index;
use blaze_code::record::{Space, Symbol, Target, TrapSource};
use blaze_emit::opt::emit_opt_record_with_profile;
use blaze_emit::{EmitProfile, RoutinePlaces};
use blaze_export::{
    CExport, Data, DataPlace, Entry, Exported, Panic, RecordFunction, RecordsProgramIn, Tier,
    TlsRuntime, export_records,
};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::ContentId;
use blaze_lir::Verified;
use blaze_own::{AVec, Alloc, HeapArena};
use blaze_tier::record::{Declare, DeclaredKind, Declares, declare, encode, read};
use blaze_tier::{Named, Names, Outside};

use crate::error::{BootstrapError, fmt_msg};
use crate::front::{CompiledProgram, EntryKind};
use crate::lower::code_id_of;
use crate::target::TargetSpec;

/// Linked native executable bytes and summary metadata.
pub struct LinkedBinary<'a> {
    pub bytes: AVec<'a, u8>,
    pub exported: Exported,
    pub function_count: usize,
}

struct BootstrapNames<'a, 'b> {
    callee_names: &'a [CalleeTarget<'a>],
    static_names: &'a [Named<'a>],
    vtable_symbols: &'a [Symbol],
    tls_symbols: &'a [Symbol],
    runtime: &'a BootstrapDeclares<'b>,
}

enum CalleeTarget<'a> {
    Internal(Symbol),
    ExternalC(&'a str),
}

impl Names for BootstrapNames<'_, '_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        match of {
            Outside::Func(place) => match self.callee_names.get(place as usize)? {
                CalleeTarget::Internal(sym) => Some(Named::Symbol(*sym)),
                CalleeTarget::ExternalC(name) => Some(Named::C(name)),
            },
            Outside::Static(place) => self.static_names.get(place as usize).copied(),
            Outside::Vtable(place) => self.vtable_symbols.get(place as usize).copied().map(Named::Symbol),
            Outside::Tls(place) => self.tls_symbols.get(place as usize).copied().map(Named::Symbol),
            Outside::TlsDesc => Some(Named::Symbol(self.runtime.descriptor)),
            Outside::TlsGetter => Some(Named::Symbol(self.runtime.getter)),
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

struct BootstrapDeclares<'a> {
    descriptor: Symbol,
    getter: Symbol,
    items: Map<Symbol, (Space, u128), FixedState, Alloc<'a>>,
}

impl Declares for BootstrapDeclares<'_> {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        if t.space == Space::Func && t.symbol == self.getter {
            return Some(Declare { kind: DeclaredKind::TlsGetter, item: 0, name: &[] });
        }
        if t.space == Space::Static && t.symbol == self.descriptor {
            return Some(Declare { kind: DeclaredKind::TlsDescriptor, item: 0, name: &[] });
        }
        // These records go directly to the standalone exporter. Use the
        // canonical linked symbol to distinguish instances of one item.
        let (symbol, &(space, item)) = self.items.get_key_value(&t.symbol)?;
        if t.space != space {
            return None;
        }
        match t.space {
            Space::Func => Some(Declare { kind: DeclaredKind::Instance, item, name: &symbol.0 }),
            Space::Static => Some(Declare { kind: DeclaredKind::Static, item, name: &[] }),
            Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item, name: &symbol.0 }),
            Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item, name: &[] }),
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

fn emit_record<'s, 'a>(
    func: Verified<'_>,
    names: &BootstrapNames<'_, '_>,
    traps: &[TrapSource],
    display_name: &str,
    target: TargetSpec,
    scratch: Alloc<'s>,
    alloc: Alloc<'a>,
) -> Result<blaze_tier::record::Sealed<'s>, BootstrapError<'a>> {
    let (mut emitted, _, _) = emit_opt_record_with_profile(
        func,
        names,
        &RoutinePlaces::NONE,
        target.machine(),
        EmitProfile::Fast,
        traps,
        scratch,
    )
    .map_err(|err| BootstrapError::Emit(fmt_msg(
        format_args!("native emit failed for `{display_name}`: {err}"), alloc,
    )))?;
    declare(&mut emitted, names.runtime).map_err(|err| BootstrapError::Record(fmt_msg(
        format_args!("declare failed for `{display_name}`: {err}"), alloc,
    )))?;
    target.seal(emitted).map_err(|err| BootstrapError::Record(fmt_msg(
        format_args!("seal failed for `{display_name}`: {err}"), alloc,
    )))
}

/// The reference places of each generated TLS routine are its C imports in
/// blaze-build order. The exporter supplies the descriptor and the startup code.
fn tls_record<'a>(
    func: Verified<'_>,
    imports: &[&str],
    display_name: &str,
    runtime: &BootstrapDeclares<'_>,
    target: TargetSpec,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, u8>, BootstrapError<'a>> {
    let mut callees = AVec::with_capacity_in(imports.len(), alloc);
    for &name in imports {
        callees.push(CalleeTarget::ExternalC(name));
    }
    let names = BootstrapNames {
        callee_names: &callees,
        static_names: &[],
        vtable_symbols: &[],
        tls_symbols: &[],
        runtime,
    };
    let sealed = emit_record(func, &names, &[], display_name, target, alloc, alloc)?;
    let mut bytes = AVec::new_in(alloc);
    encode(&sealed, &mut bytes);
    Ok(bytes)
}

/// Emits every compiled LIR function to a sealed `bzcode10` record, links a standalone native
/// Mach-O/ELF executable via `blaze-export`, and structurally verifies the resulting image.
pub fn emit_and_link<'a>(
    program: &CompiledProgram<'a>,
    bin_name: &str,
    target: TargetSpec,
    alloc: Alloc<'a>,
) -> Result<LinkedBinary<'a>, BootstrapError<'a>> {
    let has_tls = program.statics.iter().any(|st| st.space == Space::Tls);
    let fn_count = program.functions.len() + if has_tls { 2 } else { 0 };
    let mut encoded_records: AVec<'a, AVec<'a, u8>> = AVec::with_capacity_in(fn_count, alloc);
    let mut symbols: AVec<'a, Symbol> = AVec::with_capacity_in(fn_count, alloc);
    let mut symbol_names: AVec<'a, (Symbol, &str)> = AVec::with_capacity_in(fn_count, alloc);
    let mut exports: AVec<'a, CExport<'_>> = AVec::new_in(alloc);

    let mut runtime = BootstrapDeclares {
        descriptor: Symbol(ContentId::of("blaze-bootstrap TLS runtime 1", b"descriptor").0),
        getter: Symbol(ContentId::of("blaze-bootstrap TLS runtime 1", b"getter").0),
        items: Map::new(MapOpts {
            hasher: FixedState,
            alloc,
            capacity: Some(fn_count + program.statics.len()),
        }),
    };
    for f in program.functions.iter() {
        runtime.items.insert(f.symbol, (Space::Func, f.item.0));
    }
    for data in program.statics.iter() {
        runtime.items.insert(data.symbol, (data.space, data.item.0));
    }

    // Only the final encoded bytes survive each function. Reuse the arena
    // for key hashing, symbol tables, machine emission and record placement.
    let mut arena = HeapArena::new();
    for compiled in program.functions.iter() {
        arena.reset();
        let scratch = arena.alloc();
        let mut callee_targets = AVec::with_capacity_in(compiled.built.refs.len(), scratch);
        for &callee in compiled.built.refs.iter() {
            if let Some(c_name) = program.extern_c_fns.get(&callee.item) {
                callee_targets.push(CalleeTarget::ExternalC(c_name.as_str()));
                continue;
            }
            let ckey = instance_key(
                code_id_of(callee.item),
                callee.args,
                program.ground_tys.view(),
                scratch,
            )
            .map_err(|err| {
                BootstrapError::Emit(fmt_msg(
                    format_args!("callee key lookup failed in `{}`: {err:?}", compiled.display_name.as_str()),
                    alloc,
                ))
            })?;
            let sym = program
                .instance_symbols
                .get(&ckey)
                .copied()
                .unwrap_or(Symbol(ckey.0.0));
            callee_targets.push(CalleeTarget::Internal(sym));
        }

        let mut static_names = AVec::with_capacity_in(compiled.built.statics.len(), scratch);
        for &st_item in compiled.built.statics.iter() {
            let name = match program.extern_c_statics.get(&st_item) {
                Some(&(name, false)) => Named::C(name),
                Some(&(name, true)) => Named::WeakC(name),
                None => Named::Symbol(program.static_symbols.get(&st_item).copied()
                    .unwrap_or_else(|| Symbol(code_id_of(st_item).0))),
            };
            static_names.push(name);
        }

        let mut vtable_symbols = AVec::with_capacity_in(compiled.built.vtables.len(), scratch);
        for table in compiled.built.vtables.iter() {
            let symbol = program.vtable_symbols.get(table).copied().ok_or_else(|| {
                BootstrapError::Emit(fmt_msg(
                    format_args!("missing vtable {table:?} in `{}`", compiled.display_name.as_str()),
                    alloc,
                ))
            })?;
            vtable_symbols.push(symbol);
        }
        let mut tls_symbols = AVec::with_capacity_in(compiled.built.thread_locals.len(), scratch);
        for key in compiled.built.thread_locals.iter() {
            let symbol = program.static_symbols.get(key).copied().ok_or_else(|| {
                BootstrapError::Emit(fmt_msg(
                    format_args!("missing thread-local {key:?} in `{}`", compiled.display_name.as_str()),
                    alloc,
                ))
            })?;
            tls_symbols.push(symbol);
        }
        let names = BootstrapNames {
            callee_names: &callee_targets,
            static_names: &static_names,
            vtable_symbols: &vtable_symbols,
            tls_symbols: &tls_symbols,
            runtime: &runtime,
        };
        let sealed = emit_record(
            compiled.built.func.verified(),
            &names,
            &compiled.built.traps,
            compiled.display_name.as_str(),
            target,
            scratch,
            alloc,
        )?;
        let mut record_bytes = AVec::new_in(scratch);
        encode(&sealed, &mut record_bytes);
        // The standalone linker needs concrete `Location` fields. Resolve only after
        // sealing has checked the offsets and proved no slot overlaps a relocation.
        if !sealed.record().position_slots.is_empty() {
            let mut placed = AVec::new_in(scratch);
            let result = blaze_export::materialize_record_bytes(
                record_bytes.as_slice(),
                |item, site| program.source_position(item, site),
                &mut placed,
                scratch,
            ).map_err(|err| {
                BootstrapError::Record(fmt_msg(
                    format_args!("caller positions in `{}`: {err:?}", compiled.display_name.as_str()),
                    alloc,
                ))
            })?;
            if let blaze_export::MaterializedRecord::Encoded = result {
                record_bytes = placed;
            }
        }
        encoded_records.push(AVec::from_slice_in(record_bytes.as_slice(), alloc));
        symbols.push(compiled.symbol);
        symbol_names.push((compiled.symbol, compiled.display_name.as_str()));
        if let Some(ref cname) = compiled.export_c_name {
            exports.push(CExport { name: cname.as_str().as_bytes(), symbol: compiled.symbol });
        }
    }

    let tls = if has_tls {
        let ender_symbol = Symbol(ContentId::of("blaze-bootstrap TLS runtime 1", b"ender").0);
        let getter = index::getter(alloc).map_err(|err| BootstrapError::Emit(fmt_msg(
            format_args!("building thread-local getter: {err:?}"), alloc,
        )))?;
        let ender = index::ender(alloc).map_err(|err| BootstrapError::Emit(fmt_msg(
            format_args!("building thread-local destructor: {err:?}"), alloc,
        )))?;
        encoded_records.push(tls_record(
            getter.verified(), &index::GETTER_IMPORTS, "tls_getter", &runtime, target, alloc,
        )?);
        symbols.push(runtime.getter);
        symbol_names.push((runtime.getter, "tls_getter"));
        encoded_records.push(tls_record(
            ender.verified(), &index::ENDER_IMPORTS, "tls_ender", &runtime, target, alloc,
        )?);
        symbols.push(ender_symbol);
        symbol_names.push((ender_symbol, "tls_ender"));
        Some(TlsRuntime { descriptor: runtime.descriptor, ender: ender_symbol })
    } else {
        None
    };
    let mut record_fns: AVec<'_, RecordFunction<'_>> = AVec::with_capacity_in(fn_count, alloc);
    for (idx, bytes) in encoded_records.iter().enumerate() {
        let view = read(bytes.as_slice()).map_err(|err| {
            BootstrapError::Record(fmt_msg(
                format_args!("read-back verification failed for record {idx}: {err}"),
                alloc,
            ))
        })?;
        record_fns.push(RecordFunction {
            symbol: symbols[idx],
            record: view,
            tier: Tier::Fast,
        });
    }

    let mut data_entries: AVec<'_, Data<'_>> = AVec::with_capacity_in(program.statics.len(), alloc);
    for st in program.statics.iter() {
        let place = if st.mutable { DataPlace::Writable } else { DataPlace::ReadOnly };
        data_entries.push(Data {
            target: Target { space: st.space, symbol: st.symbol },
            bytes: st.bytes.as_slice(),
            align: st.align,
            words: st.words.as_slice(),
            outside: st.outside.as_slice(),
            place,
        });
    }

    let entry = match program.entry_kind {
        EntryKind::RustMain => Entry::RustMain { main: program.entry_symbol },
        EntryKind::CMain => Entry::CMain { main: program.entry_symbol },
    };

    let program_in = RecordsProgramIn {
        name: bin_name,
        functions: &record_fns,
        data: &data_entries,
        entry,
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

    let mut out_bytes = AVec::new_in(alloc);
    let exported = export_records(&program_in, target.platform(), &mut out_bytes, alloc)
        .map_err(|err| BootstrapError::Export(fmt_msg(format_args!("{err}"), alloc)))?;

    target
        .verify_image(out_bytes.as_slice())
        .map_err(|err| BootstrapError::Check(fmt_msg(format_args!("{err}"), alloc)))?;

    Ok(LinkedBinary {
        bytes: out_bytes,
        exported,
        function_count: fn_count,
    })
}
