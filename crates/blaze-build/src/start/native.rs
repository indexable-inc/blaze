//! Native entry wrappers. The driver resolves host adapters in the same reference table
//! as the user's function. No symbol names or process addresses enter the LIR.

use core::alloc::Allocator;

use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv, Ext, RefId, SlotKind};
use blaze_lir::{Builder, Flags, Full, IntCond, Op, Ty};

use crate::BuildError;
use crate::abi::Pass;
use crate::layout::{Layout, LayoutError};
use crate::shims::layout_error;
use blaze_typeck::{IntTy, ItemKey, Mutbl, PNode, PTys, UintTy};

/// Grants available to native entry points. Declaration order determines the
/// trailing ABI slots (`UsingParam::param_index`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostCapability {
    Alloc, Out, Cx, Fs, Net, Clock, Args, Env, Heap, Rng, In, Term, Code, Host, Streams,
    Mem, Roots, User, Locale, Power, Opener, Window, Audio, Keys, Screen, Clipboard,
    Notify, Location, Camera, Bluetooth, Serial, Usb, Automation, Http,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamPassing {
    ByVal,
    SharedRef,
    MutRef,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapabilityParam {
    pub capability: HostCapability,
    pub passing: ParamPassing,
}

impl CapabilityParam {
    /// Parse shorthand or a fully qualified capability. A bare type spelling has no identity.
    pub fn parse(name: &str) -> Option<Self> {
        let name = name.trim();
        let (passing, name) = match name.strip_prefix('&').map(str::trim_start) {
            None => (ParamPassing::ByVal, name),
            Some(rest) => match rest.strip_prefix("mut").and_then(|s| s.strip_prefix(char::is_whitespace)) {
                Some(inner) => (ParamPassing::MutRef, inner.trim_start()),
                None => (ParamPassing::SharedRef, rest),
            },
        };
        let capability = match name.split_once('<') {
            None => HostCapability::from_path(name.strip_prefix("r#").unwrap_or(name))?,
            Some((path, args)) => {
                // Only the qualified Alloc type takes an argument. Do not erase
                // arbitrary type arguments before deciding which grant to request.
                let path = path.trim_end();
                if !path.contains("::") || HostCapability::from_path(path)? != HostCapability::Alloc {
                    return None;
                }
                let args = args.strip_suffix('>')?.trim();
                let lifetime = args.strip_suffix(',').unwrap_or(args).trim_end().strip_prefix('\'')?;
                let mut chars = lifetime.chars();
                let first = chars.next()?;
                if !(first == '_' || first.is_alphabetic()) || !chars.all(|c| c == '_' || c.is_alphanumeric()) {
                    return None;
                }
                HostCapability::Alloc
            }
        };
        Some(Self { capability, passing })
    }
}

impl HostCapability {
    fn from_path(path: &str) -> Option<Self> {
        Some(match path {
            "alloc" | "bstd::Alloc" | "bstd::cap::Alloc" | "bstd::mem::Alloc"
            | "blaze_own::Alloc" | "blaze_own::alloc_ref::Alloc" => Self::Alloc,
            "out" | "bstd::Out" | "bstd::out::Out" => Self::Out,
            "cx" | "bstd::Cx" | "bstd::cx::Cx" => Self::Cx,
            "fs" | "bstd::Fs" | "bstd::fs::Fs" => Self::Fs,
            "net" | "bstd::Net" | "bstd::net::Net" => Self::Net,
            "clock" | "bstd::Clock" | "bstd::clock::Clock" => Self::Clock,
            "args" | "bstd::Args" | "bstd::args::Args" => Self::Args,
            "env" | "bstd::Env" | "bstd::env::Env" => Self::Env,
            "heap" | "bstd::Heap" | "bstd::cap::Heap" | "bstd::mem::Heap" => Self::Heap,
            "rng" | "bstd::Rng" | "bstd::rng::Rng" => Self::Rng,
            "in" | "bstd::In" | "bstd::input::In" => Self::In,
            "term" | "bstd::Term" | "bstd::term::Term" => Self::Term,
            "code" | "bstd::Code" | "bstd::code::Code" => Self::Code,
            "host" | "bstd::Host" | "bstd::host::Host" => Self::Host,
            "streams" | "bstd::Streams" | "bstd::streams::Streams" => Self::Streams,
            "mem" | "bstd::Mem" | "bstd::mem::Mem" => Self::Mem,
            "roots" | "bstd::Roots" | "bstd::roots::Roots" => Self::Roots,
            "user" | "bstd::User" | "bstd::user::User" => Self::User,
            "locale" | "bstd::Locale" | "bstd::locale::Locale" => Self::Locale,
            "power" | "bstd::Power" | "bstd::power::Power" => Self::Power,
            "opener" | "bstd::Opener" | "bstd::opener::Opener" => Self::Opener,
            "window" | "bstd::Window" | "bstd::window::Window" => Self::Window,
            "audio" | "bstd::Audio" | "bstd::audio::Audio" => Self::Audio,
            "keys" | "bstd::Keys" | "bstd::keys::Keys" => Self::Keys,
            "screen" | "bstd::Screen" | "bstd::device::Screen" => Self::Screen,
            "clipboard" | "bstd::Clipboard" | "bstd::device::Clipboard" => Self::Clipboard,
            "notify" | "bstd::Notify" | "bstd::device::Notify" => Self::Notify,
            "location" | "bstd::Location" | "bstd::device::Location" => Self::Location,
            "camera" | "bstd::Camera" | "bstd::device::Camera" => Self::Camera,
            "bluetooth" | "bstd::Bluetooth" | "bstd::device::Bluetooth" => Self::Bluetooth,
            "serial" | "bstd::Serial" | "bstd::device::Serial" => Self::Serial,
            "usb" | "bstd::Usb" | "bstd::device::Usb" => Self::Usb,
            "automation" | "bstd::Automation" | "bstd::automation::Automation" => Self::Automation,
            "http" | "bstd::Http" | "bstd::requests::Http" => Self::Http,
            _unknown_name => return None,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub enum HostEntry {
    /// Open a process frame with `(argc: i32, argv: ptr) -> ptr`. Null indicates failure.
    Main { open: RefId },
    /// Borrow the live per-test frame from the harness.
    Test,
}

/// The checked return ABI. A monomorphized outcome reporter consumes a Result
/// before its frame closes. It receives the frame followed by the Rust return
/// value and produces i32. Never assume a particular Result discriminant.
#[derive(Clone, Copy, Debug)]
pub enum EntryReturn {
    Unit,
    /// An unclassified ExitCode cannot be emitted. Use `EntryReturn::checked`.
    ExitCode,
    /// A primitive status, classified from its ground type and Rust ABI.
    Scalar(ExitScalar),
    /// A niche-encoded scalar Result.
    ResultScalar { report: RefId, scalar: Param },
    /// Rust's indirect aggregate result. Alignment is log2 bytes, from Layout.
    ResultIndirect { report: RefId, size: u32, align: u8 },
}

#[derive(Clone, Copy, Debug)]
pub struct ExitScalar(Param);

fn rust_pass(layout: &Layout, ground: PTys<'_>) -> Result<Pass, BuildError> {
    layout.rust_pass(ground).map_err(|why| layout_error(LayoutError { ty: layout.ty, why }))
}

impl EntryReturn {
    /// Only primitive u8 and i32 are their own statuses. A wrapper, including a
    /// transparent wrapper, passes through the same outcome reporter as a Result.
    pub fn checked(layout: &Layout, ground: PTys<'_>, report: Option<RefId>) -> Result<Self, BuildError> {
        let node = ground.node(layout.ty).map_err(BuildError::Erasure)?;
        let pass = rust_pass(layout, ground)?;
        if let PNode::Tuple(fields) = node
            && ground.list(fields).map_err(BuildError::Erasure)?.is_empty()
            && pass == Pass::Ignore
        {
            return Ok(Self::Unit);
        }
        if let Pass::Scalar { ty, ext, agg: false } = pass
            && matches!((node, ty, ext),
                (PNode::Uint(UintTy::U8), Ty::I8, Ext::Zext)
                | (PNode::Int(IntTy::I32), Ty::I32, Ext::None))
        {
            return Ok(Self::Scalar(ExitScalar(Param { ext, ..Param::of(ty) })));
        }
        let report = report.ok_or(BuildError::UnsupportedSig { what: "native entry outcome requires a reporter" })?;
        match pass {
            Pass::Scalar { ty, ext, .. } => Ok(Self::ResultScalar { report, scalar: Param { ext, ..Param::of(ty) } }),
            Pass::Ref => Ok(Self::ResultIndirect {
                report,
                size: u32::try_from(layout.size).map_err(|_| BuildError::UnsupportedSig { what: "native outcome exceeds slot size" })?,
                align: layout.align,
            }),
            Pass::Ignore | Pass::Wide { .. } | Pass::Memory { .. } | Pass::Words { .. } | Pass::Hfa { .. } =>
                Err(BuildError::UnsupportedSig { what: "unsupported native outcome ABI" }),
        }
    }
}

/// A distinct grant per binding, even when multiple parameters have the same type.
#[derive(Clone, Copy, Debug)]
pub struct EntryBinding<'a> {
    name: &'a str,
    param: CapabilityParam,
    pass: Pass,
    bind: RefId,
}

impl<'a> EntryBinding<'a> {
    /// Resolve the ADT key against the driver's trusted grant definitions.
    /// Different crates can print identical paths. The adapter sees the
    /// original layout, including the reference ABI for a borrowed grant.
    pub fn checked(
        name: &'a str,
        layout: &Layout,
        ground: PTys<'_>,
        resolve: impl FnOnce(ItemKey) -> Result<HostCapability, BuildError>,
        adapter: impl FnOnce(&str, CapabilityParam, &Layout, Pass) -> Result<RefId, BuildError>,
    ) -> Result<Self, BuildError> {
        let mut node = ground.node(layout.ty).map_err(BuildError::Erasure)?;
        let passing = if let PNode::Ref(mutability, inner) = node {
            node = ground.node(inner).map_err(BuildError::Erasure)?;
            match mutability {
                Mutbl::Not => ParamPassing::SharedRef,
                Mutbl::Mut => ParamPassing::MutRef,
            }
        } else {
            ParamPassing::ByVal
        };
        let PNode::Adt(item, _) = node else {
            return Err(BuildError::UnsupportedSig { what: "native capability must name a grant type" });
        };
        let capability = resolve(item)?;
        let pass = rust_pass(layout, ground)?;
        let param = CapabilityParam { capability, passing };
        let bind = adapter(name, param, layout, pass)?;
        Ok(Self { name, param, pass, bind })
    }

    pub fn param(&self) -> CapabilityParam {
        self.param
    }
}

const PTR: Param = Param::of(Ty::PTR);
const STATUS: Param = Param::of(Ty::I32);
const MAX_CAPS: usize = 34;

/// Emit a C main or harness trampoline for shorthand grants. For explicit
/// parameter types use `build_resolved` with checked definitions. For each grant
/// resolve its non-unwinding `(frame: ptr) -> ptr` adapter and the parameter's
/// `Layout::rust_pass`. For a borrow, storage holds the reference itself, so
/// the wrapper loads a pointer. The adapter returns an address of grant storage, or null
/// for refusal. Indirect grants are caller copies. The frame owns untransferred
/// grants until user invocation, then only their backing storage.
///
/// `finish(frame, status: i32, caught_exception: ptr) -> i32` closes the frame,
/// consumes a non-null exception, and returns the final status. For tests it
/// releases this test's grants and leaves the harness itself alive. All host
/// hooks, including outcome reporters, must be non-unwinding.
pub fn build<'a, A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    entry: HostEntry,
    user: RefId,
    outcome: EntryReturn,
    finish: RefId,
    capabilities: impl IntoIterator<Item = &'a str>,
    mut resolve: impl FnMut(CapabilityParam) -> Result<(RefId, Pass), BuildError>,
) -> Result<(), BuildError> {
    let bindings = capabilities.into_iter().map(|name| {
        let param = CapabilityParam::parse(name)
            .ok_or(BuildError::UnsupportedSig { what: "unknown native entry capability" })?;
        let (bind, pass) = resolve(param)?;
        if param.passing != ParamPassing::ByVal
            && !matches!(pass, Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false })
        {
            return Err(BuildError::UnsupportedSig { what: "borrowed native grant requires a pointer ABI" });
        }
        Ok(EntryBinding { name, param, pass, bind })
    });
    build_resolved(b, entry, user, outcome, finish, bindings)
}

/// Emit an entry with typed bindings in parameter order. Map each parameter
/// through `EntryBinding::checked` so adapters can distinguish e.g. out and err.
pub fn build_resolved<'a, A: Allocator + Clone>(
    b: &mut Builder<A, Full>,
    entry: HostEntry,
    user: RefId,
    outcome: EntryReturn,
    finish: RefId,
    bindings: impl IntoIterator<Item = Result<EntryBinding<'a>, BuildError>>,
) -> Result<(), BuildError> {
    let inputs: &[Param] = match entry {
        HostEntry::Main { .. } => &[STATUS, PTR],
        HostEntry::Test => &[PTR],
    };
    let own = b.sig(Conv::C, Variadic::No, inputs, &[STATUS]);
    b.set_signature(own);
    let bind_sig = b.sig(Conv::C, Variadic::No, &[PTR], &[PTR]);
    let leave_sig = b.sig(Conv::C, Variadic::No, &[PTR, STATUS, PTR], &[STATUS]);
    let first = b.create_block(BlockKind::Normal);
    b.begin(first);
    let frame = match entry {
        HostEntry::Main { open } => {
            let argc = b.param(Ty::I32);
            let argv = b.param(Ty::PTR);
            let open_sig = b.sig(Conv::C, Variadic::No, inputs, &[PTR]);
            b.call(Flags::NONE, open, open_sig, &[argc, argv])
        }
        HostEntry::Test => b.param(Ty::PTR),
    };
    let null = b.null();
    let missing = b.icmp(IntCond::Eq, frame, null);
    let failed = b.create_block(BlockKind::Cold);
    let ready = b.create_block(BlockKind::Normal);
    b.br(Flags::NONE, missing, (failed, &[]), (ready, &[]));
    b.begin(failed);
    let failure = b.iconst(Ty::I32, 1);
    b.ret(&[failure]);
    b.begin(ready);
    let leave = b.create_block(BlockKind::Normal);
    let refused = b.iconst(Ty::I32, 77); // bstd::entry::Status::REFUSED
    // One hidden result pointer, then at most two registers per Rust argument.
    let mut args = [null; MAX_CAPS * 2 + 1];
    let mut params = [PTR; MAX_CAPS * 2 + 1];
    let mut count = 0;
    let mut push = |param, value| -> Result<(), BuildError> {
        let Some((p, v)) = params.get_mut(count).zip(args.get_mut(count)) else {
            return Err(BuildError::UnsupportedSig { what: "too many native entry registers" });
        };
        *p = param;
        *v = value;
        count += 1;
        Ok(())
    };
    let mut indirect = None;
    let ret = match outcome {
        EntryReturn::Unit => None,
        EntryReturn::ExitCode => return Err(BuildError::UnsupportedSig { what: "native ExitCode requires a checked return layout" }),
        EntryReturn::Scalar(ExitScalar(scalar)) => Some(scalar),
        EntryReturn::ResultScalar { scalar, .. } => Some(scalar),
        EntryReturn::ResultIndirect { size, align, .. } => {
            let slot = b.slot(size, align, SlotKind::Temp);
            let address = b.slot_addr(slot);
            push(PTR, address)?;
            indirect = Some(address);
            None
        }
    };
    let mut seen = [None; MAX_CAPS];
    for (i, binding) in bindings.into_iter().enumerate() {
        let EntryBinding { name, bind, pass, .. } = binding?;
        let name = name.trim();
        let name = name.strip_prefix("r#").unwrap_or(name);
        if name.is_empty() || seen.contains(&Some(name)) {
            return Err(BuildError::UnsupportedSig { what: "empty or duplicate native entry binding" });
        }
        *seen.get_mut(i).ok_or(BuildError::UnsupportedSig { what: "too many native entry capabilities" })? = Some(name);
        let storage = b.call(Flags::NONE, bind, bind_sig, &[frame]);
        let denied = b.icmp(IntCond::Eq, storage, null);
        let granted = b.create_block(BlockKind::Normal);
        b.br(Flags::NONE, denied, (leave, &[refused, null]), (granted, &[]));
        b.begin(granted);
        match pass {
            Pass::Ignore => {}
            Pass::Ref => push(PTR, storage)?,
            Pass::Scalar { ty, ext, .. } => {
                push(Param { ext, ..Param::of(ty) }, b.load(ty, Flags::NONE, storage, 0, MemAttrs::default()))?;
            }
            Pass::Wide { metadata } => {
                let offset = match b.ptr_bits() {
                    32 => 4,
                    64 => 8,
                    _unsupported_width => return Err(BuildError::UnsupportedSig { what: "unsupported native entry pointer width" }),
                };
                push(PTR, b.load(Ty::PTR, Flags::NONE, storage, 0, MemAttrs::default()))?;
                push(Param::of(metadata), b.load(metadata, Flags::NONE, storage, offset, MemAttrs::default()))?;
            }
            Pass::Memory { .. } | Pass::Words { .. } | Pass::Hfa { .. } => {
                return Err(BuildError::UnsupportedSig { what: "C aggregate pass for a Rust entry capability" });
            }
        }
    }
    let user_sig = b.sig(Conv::C, Variadic::No, params.split_at(count).0, ret.as_slice());
    let normal = b.create_block(BlockKind::Normal);
    let caught = b.create_block(BlockKind::Catch);
    let result = b.invoke(Flags::NONE, user, user_sig, args.split_at(count).0, normal, caught);
    b.begin(normal);
    let status = match outcome {
        EntryReturn::Unit => b.iconst(Ty::I32, 0),
        EntryReturn::ExitCode => return Err(BuildError::UnsupportedSig { what: "native ExitCode requires a checked return layout" }),
        EntryReturn::Scalar(ExitScalar(scalar)) => {
            if scalar.ty == Ty::I8 { b.convert(Op::Zext, Flags::NONE, Ty::I32, result) } else { result }
        }
        EntryReturn::ResultScalar { report, scalar } => {
            let sig = b.sig(Conv::C, Variadic::No, &[PTR, scalar], &[STATUS]);
            b.call(Flags::NONE, report, sig, &[frame, result])
        }
        EntryReturn::ResultIndirect { report, .. } => {
            let address = indirect.ok_or(BuildError::Malformed { what: "missing entry result slot" })?;
            let sig = b.sig(Conv::C, Variadic::No, &[PTR, PTR], &[STATUS]);
            b.call(Flags::NONE, report, sig, &[frame, address])
        }
    };
    b.jump((leave, &[status, null]));
    b.begin(caught);
    let exception = b.param(Ty::PTR);
    let panic_status = b.iconst(Ty::I32, 101);
    b.jump((leave, &[panic_status, exception]));
    b.begin(leave);
    let code = b.param(Ty::I32);
    let exception = b.param(Ty::PTR);
    let status = b.call(Flags::NONE, finish, leave_sig, &[frame, code, exception]);
    b.ret(&[status]);
    match b.error() {
        Some(error) => Err(BuildError::Lir(error.clone())),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BlockKind, BuildError, Builder, CapabilityParam, EntryBinding, EntryReturn, ExitScalar, Ext,
        Full, HostCapability, HostEntry, IntTy, Mutbl, Op, PNode, Param, ParamPassing, Pass, RefId,
        STATUS, Ty, UintTy, build, build_resolved, layout_error,
    };
    use crate::layout::tests::{F, G, World, lay};
    use crate::layout::{Layouts, ReprAttrs};
    use blaze_lir::func::{RefKind, SigId};
    use blaze_typeck::ItemKey;
    use std::alloc::Global;

    fn check_wrapper(
        main: bool,
        names: &[&str],
        expected: &[HostCapability],
    ) -> Result<(), BuildError> {
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let user = b.reference(RefKind::Func, 0);
        let finish = b.reference(RefKind::Func, 1);
        let entry = if main {
            HostEntry::Main { open: b.reference(RefKind::Func, 2) }
        } else {
            HostEntry::Test
        };
        let refs = [3, 4, 5, 6, 7, 8].map(|place| b.reference(RefKind::Func, place));
        let mut requested = expected.iter().copied().zip(refs);
        build(&mut b, entry, user, EntryReturn::Unit, finish, names.iter().copied(), |cap| {
            let Some((want, bind)) = requested.next() else { panic!("unexpected grant {cap:?}") };
            assert_eq!(cap, CapabilityParam { capability: want, passing: ParamPassing::ByVal });
            Ok((bind, Pass::Ref))
        })?;
        assert!(requested.next().is_none());
        let f = b.finish_checked().map_err(BuildError::Lir)?;
        let view = f.view();
        if let Err(error) = blaze_lir::verify(view) {
            panic!("entry verification failed {error:?}");
        }
        let own = view.sig(SigId(view.head.sig));
        let inputs: &[Ty] = if main { &[Ty::I32, Ty::PTR] } else { &[Ty::PTR] };
        assert!(own.params.iter().map(|p| Ty(p.ty)).eq(inputs.iter().copied()));
        assert!(own.rets.iter().map(|p| Ty(p.ty)).eq([Ty::I32]));
        let mut calls = (0..view.len()).filter(|&i| view.op(i) == Op::Call);
        if let HostEntry::Main { open } = entry {
            assert_eq!(calls.next().map(|i| view.operands(i).reference()), Some(open));
        }
        let mut invokes = (0..view.len()).filter(|&i| view.op(i) == Op::Invoke);
        let Some(i) = invokes.next() else { panic!("no user call") };
        assert!(invokes.next().is_none());
        let mut invoke = view.operands(i);
        assert_eq!(invoke.reference(), user);
        assert_eq!(view.sig(invoke.sig()).params.len(), expected.len());
        let _normal = invoke.block();
        assert_eq!(view.block_kind(invoke.block()), BlockKind::Catch);
        let args = invoke.values();
        assert_eq!(args.len(), expected.len());
        for (arg, bind) in args.iter().zip(refs) {
            let Some(grant) = calls.next() else { panic!("missing bind call") };
            assert_eq!(view.operands(grant).reference(), bind);
            assert_eq!(arg.index(), grant);
        }
        assert_eq!(calls.next().map(|i| view.operands(i).reference()), Some(finish));
        assert!(calls.next().is_none());
        Ok(())
    }

    #[test]
    fn native_main_and_test_preserve_using_order() -> Result<(), BuildError> {
        use HostCapability::{Alloc, Clock, Cx, Fs, Net, Out};
        check_wrapper(true, &["alloc", "out", "cx", "fs", "net", "clock"], &[Alloc, Out, Cx, Fs, Net, Clock])?;
        check_wrapper(false, &["alloc", "cx"], &[Alloc, Cx])
    }

    #[test]
    fn native_resolver_distinguishes_borrows_from_indirect_values() -> Result<(), BuildError> {
        use ParamPassing::{ByVal, MutRef, SharedRef};
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let user = b.reference(RefKind::Func, 0);
        let finish = b.reference(RefKind::Func, 1);
        let refs = [2, 3, 4].map(|place| b.reference(RefKind::Func, place));
        let names = ["&bstd::Out", "&mut bstd::Out", "blaze_own::Alloc<'_>"];
        let mut expected = [
            (HostCapability::Out, SharedRef),
            (HostCapability::Out, MutRef),
            (HostCapability::Alloc, ByVal),
        ].into_iter().zip(refs);
        build(&mut b, HostEntry::Test, user, EntryReturn::Unit, finish, names, |param| {
            let Some(((capability, passing), bind)) = expected.next() else { panic!("extra grant") };
            assert_eq!(param, CapabilityParam { capability, passing });
            let pass = match passing {
                ByVal => Pass::Ref,
                SharedRef | MutRef => Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false },
            };
            Ok((bind, pass))
        })?;
        assert!(expected.next().is_none());
        let f = b.finish_checked().map_err(BuildError::Lir)?;
        let view = f.view();
        assert!(blaze_lir::verify(view).is_ok());
        assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Load).count(), 2);
        assert_eq!(CapabilityParam::parse("mut bstd::Out"), None);
        Ok(())
    }

    #[test]
    fn native_grants_respect_reexports_and_type_arguments() {
        let alloc = CapabilityParam { capability: HostCapability::Alloc, passing: ParamPassing::ByVal };
        for name in ["r#alloc", "bstd::cap::Alloc<'_>", "bstd::mem::Alloc<'a,>", "blaze_own::Alloc<'static>"] {
            assert_eq!(CapabilityParam::parse(name), Some(alloc));
        }
        assert_eq!(CapabilityParam::parse("bstd::cap::Heap"), CapabilityParam::parse("heap"));
        for name in ["alloc<'_>", "bstd::Out<Other>", "blaze_own::Alloc<T>", "bstd::mem::Alloc<'a, 'b>"] {
            assert_eq!(CapabilityParam::parse(name), None);
        }
    }

    #[test]
    fn duplicate_grants_normalize_raw_names_and_whitespace() {
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let user = b.reference(RefKind::Func, 0);
        let finish = b.reference(RefKind::Func, 1);
        let bind = b.reference(RefKind::Func, 2);
        let result = build(&mut b, HostEntry::Test, user, EntryReturn::Unit, finish, ["in", " r#in "], |_| {
            Ok((bind, Pass::Ref))
        });
        assert!(matches!(result, Err(BuildError::UnsupportedSig { what: "empty or duplicate native entry binding" })));
    }

    #[test]
    fn borrowed_grants_reject_indirect_value_passes() {
        for name in ["&bstd::Out", "&mut bstd::Out"] {
            let mut b = Builder::<Global, Full>::new_in(64, Global);
            let user = b.reference(RefKind::Func, 0);
            let finish = b.reference(RefKind::Func, 1);
            let bind = b.reference(RefKind::Func, 2);
            let result = build(&mut b, HostEntry::Test, user, EntryReturn::Unit, finish, [name], |_| {
                Ok((bind, Pass::Ref))
            });
            assert!(matches!(result, Err(BuildError::UnsupportedSig {
                what: "borrowed native grant requires a pointer ABI",
            })));
        }
    }

    #[test]
    fn typed_grants_preserve_bindings_and_check_definitions() -> Result<(), BuildError> {
        let mut w = World::default();
        let fields = [F::Leaf(PNode::Uint(UintTy::U8))];
        let out = w.strukt(0, &fields, ReprAttrs::RUST);
        let input = w.strukt(0, &fields, ReprAttrs::RUST);
        let unrelated = w.strukt(0, &fields, ReprAttrs::RUST);
        let resolve = |item: ItemKey| {
            if item == out {
                Ok(HostCapability::Out)
            } else if item == input {
                Ok(HostCapability::In)
            } else {
                Err(BuildError::UnsupportedSig { what: "unknown native capability definition" })
            }
        };
        let mut g = G::new();
        let mut ls = Layouts::new_in(blaze_own::testing::TestHeap);
        let mut b = Builder::<Global, Full>::new_in(64, Global);
        let user = b.reference(RefKind::Func, 0);
        let finish = b.reference(RefKind::Func, 1);
        let refs = [2, 3, 4].map(|place| b.reference(RefKind::Func, place));
        let ty = g.adt(unrelated, &[]);
        let row = lay(&w, &mut g, &mut ls, ty).map_err(layout_error)?;
        assert!(EntryBinding::checked("alloc", ls.get(row), g.t.view(), resolve, |_, _, _, _| {
            panic!("requested an adapter for app::Alloc")
        }).is_err());
        assert_eq!(CapabilityParam::parse("Alloc"), None);
        assert_eq!(CapabilityParam::parse("app::Alloc"), None);
        let grants = [
            ("out", out, HostCapability::Out, ParamPassing::SharedRef),
            ("err", out, HostCapability::Out, ParamPassing::MutRef),
            ("input", input, HostCapability::In, ParamPassing::ByVal),
        ];
        let bindings = grants.into_iter().zip(refs).map(|((name, item, capability, passing), bind)| {
            let inner = g.adt(item, &[]);
            let pointer = Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false };
            let (ty, expected) = match passing {
                ParamPassing::SharedRef => (g.n(PNode::Ref(Mutbl::Not, inner)), pointer),
                ParamPassing::MutRef => (g.n(PNode::Ref(Mutbl::Mut, inner)), pointer),
                ParamPassing::ByVal => (inner, Pass::Ref),
            };
            let row = lay(&w, &mut g, &mut ls, ty).map_err(layout_error)?;
            EntryBinding::checked(name, ls.get(row), g.t.view(), resolve, |actual, param, layout, pass| {
                assert_eq!(param, CapabilityParam { capability, passing });
                assert_eq!((actual, layout.ty, pass), (name, ty, expected));
                Ok(bind)
            })
        });
        build_resolved(&mut b, HostEntry::Test, user, EntryReturn::Unit, finish, bindings)?;
        let f = b.finish_checked().map_err(BuildError::Lir)?;
        let view = f.view();
        assert!(blaze_lir::verify(view).is_ok());
        assert!((0..view.len()).filter(|&i| view.op(i) == Op::Call)
            .map(|i| view.operands(i).reference()).eq(refs.into_iter().chain([finish])));
        Ok(())
    }

    #[test]
    fn native_outcome_abis_verify() -> Result<(), BuildError> {
        let mut w = World::default();
        let wrapper = w.strukt(0, &[F::Leaf(PNode::Uint(UintTy::U8))], ReprAttrs::RUST);
        let mut g = G::new();
        let mut ls = Layouts::new_in(blaze_own::testing::TestHeap);
        let byte = g.n(PNode::Uint(UintTy::U8));
        let status = g.n(PNode::Int(IntTy::I32));
        let aggregate = g.adt(wrapper, &[]);
        let byte = lay(&w, &mut g, &mut ls, byte).map_err(layout_error)?;
        let status = lay(&w, &mut g, &mut ls, status).map_err(layout_error)?;
        let aggregate = lay(&w, &mut g, &mut ls, aggregate).map_err(layout_error)?;
        let byte = EntryReturn::checked(ls.get(byte), g.t.view(), None)?;
        let status = EntryReturn::checked(ls.get(status), g.t.view(), None)?;
        assert!(EntryReturn::checked(ls.get(aggregate), g.t.view(), None).is_err());
        let aggregate = EntryReturn::checked(ls.get(aggregate), g.t.view(), Some(RefId(2)))?;
        assert!(matches!(byte, EntryReturn::Scalar(ExitScalar(Param { ty: Ty::I8, ext: Ext::Zext, .. }))));
        assert!(matches!(status, EntryReturn::Scalar(ExitScalar(Param { ty: Ty::I32, ext: Ext::None, .. }))));
        assert!(matches!(aggregate, EntryReturn::ResultIndirect { size: 1, align: 0, .. }));
        for bits in [32, 64] {
            for outcome in [
                byte, status, aggregate,
                EntryReturn::ResultScalar { report: RefId(2), scalar: STATUS },
                EntryReturn::ResultIndirect { report: RefId(2), size: 24, align: 3 },
            ] {
                let mut b = Builder::<Global, Full>::new_in(bits, Global);
                let user = b.reference(RefKind::Func, 0);
                let finish = b.reference(RefKind::Func, 1);
                assert_eq!(b.reference(RefKind::Func, 2), RefId(2));
                let bind = b.reference(RefKind::Func, 3);
                build(&mut b, HostEntry::Test, user, outcome, finish, ["cx"], |_| {
                    Ok((bind, Pass::Scalar { ty: Ty::PTR, ext: Ext::None, agg: false }))
                })?;
                let f = b.finish_checked().map_err(BuildError::Lir)?;
                if let Err(error) = blaze_lir::verify(f.view()) {
                    panic!("outcome verification failed {error:?}");
                }
            }
        }
        Ok(())
    }
}
