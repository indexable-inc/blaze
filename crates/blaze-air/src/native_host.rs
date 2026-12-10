//! Host-side execution of sealed AArch64 AIR functions on Apple Silicon.
#![blaze::host_glue]
#![cfg(all(target_arch = "aarch64", target_os = "macos"))]

use blaze_emit::opt::direct_isel::{DirectIselOut, DirectIselStats};
use blaze_launch_rt::exec::Executable;
use blaze_own::Alloc;

use crate::native::{DirectAArch64Sink, MAX_ARGS, NativeEmitError, fmt};
use crate::{StageB, Ty, VerifiedAir};

#[derive(Debug)]
pub enum NativeError {
    Emit(NativeEmitError),
    NotSelfContained,
    StackFrame { bytes: u32 },
    Mapping(blaze_launch_rt::sys::SysError),
    ArgumentCount { expected: usize, actual: usize },
    BooleanArgument { index: usize },
    Arithmetic { inst: u32 },
    Payload { inst: u32 },
    InvalidStatus(u64),
}

impl fmt::Display for NativeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{self:?}") }
}

impl core::error::Error for NativeError {}

#[repr(C)]
struct Return {
    value: i64,
    status: u64,
}

/// Relocation-free code emitted from a verified function, sealed with its scalar ABI.
pub struct NativeFunction {
    executable: Executable,
    params: [Ty; MAX_ARGS],
    param_count: usize,
    stats: DirectIselStats,
}

impl NativeFunction {
    pub fn new(air: &VerifiedAir<'_, StageB>, alloc: Alloc<'_>) -> Result<Self, NativeError> {
        let DirectIselOut { emitted, stats, .. } =
            DirectAArch64Sink::emit(air, alloc).map_err(NativeError::Emit)?;
        if emitted.code.is_empty() || emitted.is_x86_64 || !emitted.relocs.is_empty()
            || !emitted.relro.is_empty() || !emitted.traps.is_empty()
            || !emitted.position_slots.is_empty()
        {
            return Err(NativeError::NotSelfContained);
        }
        // The frame record occupies another 16 bytes. Keep an unprobed
        // stack adjustment within one page so it cannot skip the guard.
        let page = blaze_launch_rt::sys::page().map_err(NativeError::Mapping)?;
        if u64::from(emitted.frame) + 16 > page as u64 {
            return Err(NativeError::StackFrame { bytes: emitted.frame });
        }
        let executable = Executable::new(&emitted.code, 0).map_err(NativeError::Mapping)?;
        let param_count = air.func.params.len();
        let mut params = [Ty::Unit; MAX_ARGS];
        params[..param_count].copy_from_slice(&air.func.params);
        Ok(Self { executable, params, param_count, stats })
    }

    pub fn stats(&self) -> DirectIselStats { self.stats }

    pub fn call(&self, args: &[i64]) -> Result<i64, NativeError> {
        let params = &self.params[..self.param_count];
        if args.len() != params.len() {
            return Err(NativeError::ArgumentCount { expected: params.len(), actual: args.len() });
        }
        for (index, (&arg, &ty)) in args.iter().zip(params).enumerate() {
            if ty == Ty::Bool && !matches!(arg, 0 | 1) {
                return Err(NativeError::BooleanArgument { index });
            }
        }

        let exec = &self.executable;
        #[expect(unsafe_code, reason = "invoke the sealed AArch64 entry using its emitted ABI")]
        // SAFETY: the private mapping comes from verified AIR with a C signature of
        // exactly this many i64 inputs and two result words. The only addresses in the
        // supported memory operations come from the function's own frame. Scalar
        // arguments cannot supply addresses, and no relocation or trap needs a host
        // handler. The mapping remains borrowed throughout the call.
        let result = unsafe {
            match *args {
                [] => exec.as_fn::<extern "C" fn() -> Return>()(),
                [a] => exec.as_fn::<extern "C" fn(i64) -> Return>()(a),
                [a, b] => exec.as_fn::<extern "C" fn(i64, i64) -> Return>()(a, b),
                [a, b, c] => exec.as_fn::<extern "C" fn(i64, i64, i64) -> Return>()(a, b, c),
                [a, b, c, d] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64) -> Return>()(a, b, c, d),
                [a, b, c, d, e] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64, i64) -> Return>()(a, b, c, d, e),
                [a, b, c, d, e, f] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64, i64, i64) -> Return>()(a, b, c, d, e, f),
                [a, b, c, d, e, f, g] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64, i64, i64, i64) -> Return>()(a, b, c, d, e, f, g),
                [a, b, c, d, e, f, g, h] => exec.as_fn::<extern "C" fn(i64, i64, i64, i64, i64, i64, i64, i64) -> Return>()(a, b, c, d, e, f, g, h),
                _ => return Err(NativeError::ArgumentCount { expected: params.len(), actual: args.len() }),
            }
        };
        if result.status == 0 { return Ok(result.value); }
        let status = result.status - 1;
        let inst = u32::try_from(status / 2).map_err(|_| NativeError::InvalidStatus(result.status))?;
        if status % 2 == 0 {
            Err(NativeError::Arithmetic { inst })
        } else {
            Err(NativeError::Payload { inst })
        }
    }
}
