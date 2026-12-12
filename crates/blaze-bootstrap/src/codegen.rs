//! Native machine-code emission (`blaze-emit`), `bzcode10` sealing (`blaze-tier`), and
//! standalone Mach-O/ELF linking + structural verification (`blaze-export`).

use blaze_build::instance_key;
use blaze_code::record::{Space, Symbol, Target};
use blaze_emit::opt::emit_opt_record_with_profile;
use blaze_emit::{EmitProfile, RoutinePlaces};
use blaze_export::{
    CExport, Data, DataPlace, Entry, Exported, Panic, RecordFunction, RecordsProgramIn, Tier,
    export_records,
};
use blaze_own::{AVec, Alloc};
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

struct BootstrapNames<'a> {
    callee_names: &'a [CalleeTarget<'a>],
    static_symbols: &'a [Symbol],
}

enum CalleeTarget<'a> {
    Internal(Symbol),
    ExternalC(&'a str),
}

impl Names for BootstrapNames<'_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        match of {
            Outside::Func(place) => match self.callee_names.get(place as usize)? {
                CalleeTarget::Internal(sym) => Some(Named::Symbol(*sym)),
                CalleeTarget::ExternalC(name) => Some(Named::C(name)),
            },
            Outside::Static(place) => {
                self.static_symbols.get(place as usize).copied().map(Named::Symbol)
            }
            Outside::Vtable(_)
            | Outside::Tls(_)
            | Outside::TlsDesc
            | Outside::TlsGetter => None,
        }
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

struct BootstrapDeclares;

impl Declares for BootstrapDeclares {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        match t.space {
            Space::Func => Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"fn" }),
            Space::Static => Some(Declare { kind: DeclaredKind::Static, item: 1, name: b"" }),
            Space::Vtable => Some(Declare { kind: DeclaredKind::Vtable, item: 1, name: b"vtable" }),
            Space::Tls => Some(Declare { kind: DeclaredKind::ThreadLocal, item: 1, name: b"" }),
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

/// Emits every compiled LIR function to a sealed `bzcode10` record, links a standalone native
/// Mach-O/ELF executable via `blaze-export`, and structurally verifies the resulting image.
pub fn emit_and_link<'a>(
    program: &CompiledProgram<'a>,
    bin_name: &str,
    target: TargetSpec,
    alloc: Alloc<'a>,
) -> Result<LinkedBinary<'a>, BootstrapError<'a>> {
    let fn_count = program.functions.len();
    let mut encoded_records: AVec<'a, AVec<'a, u8>> = AVec::with_capacity_in(fn_count, alloc);
    let mut symbols: AVec<'a, Symbol> = AVec::with_capacity_in(fn_count, alloc);
    let mut symbol_names: AVec<'a, (Symbol, &str)> = AVec::with_capacity_in(fn_count, alloc);
    let mut exports: AVec<'a, CExport<'_>> = AVec::new_in(alloc);

    let machine = target.machine();

    for compiled in program.functions.iter() {
        let mut callee_targets: AVec<'a, CalleeTarget<'_>> =
            AVec::with_capacity_in(compiled.built.refs.len(), alloc);
        for &callee in compiled.built.refs.iter() {
            if let Some(c_name) = program.extern_c_fns.get(&callee.item) {
                callee_targets.push(CalleeTarget::ExternalC(c_name.as_str()));
                continue;
            }
            let ckey = instance_key(
                code_id_of(callee.item),
                callee.args,
                program.ground_tys.view(),
                alloc,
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

        let mut static_syms: AVec<'a, Symbol> =
            AVec::with_capacity_in(compiled.built.statics.len(), alloc);
        for &st_item in compiled.built.statics.iter() {
            let sym = program
                .static_symbols
                .get(&st_item)
                .copied()
                .unwrap_or_else(|| Symbol(code_id_of(st_item).0));
            static_syms.push(sym);
        }

        let names = BootstrapNames {
            callee_names: &callee_targets,
            static_symbols: &static_syms,
        };
        let (mut emitted, _insts, _called) = emit_opt_record_with_profile(
            compiled.built.func.verified(),
            &names,
            &RoutinePlaces::NONE,
            machine,
            EmitProfile::Fast,
            &compiled.built.traps,
            alloc,
        )
        .map_err(|err| {
            BootstrapError::Emit(fmt_msg(
                format_args!("native emit failed for `{}`: {err}", compiled.display_name.as_str()),
                alloc,
            ))
        })?;

        declare(&mut emitted, &BootstrapDeclares).map_err(|err| {
            BootstrapError::Record(fmt_msg(
                format_args!("declare failed for `{}`: {err}", compiled.display_name.as_str()),
                alloc,
            ))
        })?;
        let sealed = target.seal(emitted).map_err(|err| {
            BootstrapError::Record(fmt_msg(
                format_args!("seal failed for `{}`: {err}", compiled.display_name.as_str()),
                alloc,
            ))
        })?;
        let mut record_bytes = AVec::new_in(alloc);
        encode(&sealed, &mut record_bytes);
        // The standalone linker needs concrete `Location` fields. Resolve only after
        // sealing has checked the offsets and proved no slot overlaps a relocation.
        if !sealed.record().position_slots.is_empty() {
            let mut placed = AVec::new_in(alloc);
            let result = blaze_export::materialize_record_bytes(
                record_bytes.as_slice(),
                |item, site| program.source_position(item, site),
                &mut placed,
                alloc,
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
        encoded_records.push(record_bytes);
        symbols.push(compiled.symbol);
        symbol_names.push((compiled.symbol, compiled.display_name.as_str()));
        if let Some(ref cname) = compiled.export_c_name {
            exports.push(CExport { name: cname.as_str().as_bytes(), symbol: compiled.symbol });
        }
    }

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
            target: Target { space: Space::Static, symbol: st.symbol },
            bytes: st.bytes.as_slice(),
            align: st.align,
            words: st.words.as_slice(),
            outside: &[],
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
        tls: None,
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
