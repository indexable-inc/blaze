//! The seam: what the walk asks of the type table and the resolver. The crate names no front
//! end; a driver implements [`EffectFacts`] for one body instance (its type arguments applied:
//! a `Param` type is answered as the instance's argument), over the checked record's type table
//! and the trait solver. `AirTy`, `ItemId`, and the argument ranges in a `Callee` are all local
//! to the scanned body. Read them through that body's `VerifiedAirBody::view()`.
//!
//! Every answer is `Result<Answer<T, Need>, Error>`: the error is the driver's, terminal and
//! reported; the need says a record is not made yet (the driver makes it and scans again), and
//! is never read as "no". The shape is blaze-query's `Answer` (query-answers.md, D225) without
//! its absent channel, which no fact here has; when blaze-query is a workspace member this
//! `Answer` is that one (a `tools/switches.txt` row).
#![blaze::sans_io]

use core::fmt;

use blaze_air::{AirTy, Callee, ItemId};
use blaze_ty::effect_ty::EffectSet;

/// A fact, or what must be made before it is known.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer<T, N> {
    Have(T),
    Need(N),
}

/// How memory is held along a path of pointers from a root: `Excl` when every hop is owned, a
/// `&mut` or a `Box`; `Shared` once a hop is a `&T` or a raw pointer. Joined by `max`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mode {
    Excl,
    Shared,
}

impl Mode {
    /// Both hops: shared if either is.
    pub fn join(self, other: Mode) -> Mode {
        if self >= other { self } else { other }
    }
}

/// What a type is to the reach walk.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    /// `&T` or `&mut T`.
    Ref { mutable: bool, pointee: AirTy },
    /// `*const T` or `*mut T`.
    Ptr { mutable: bool, pointee: AirTy },
    /// `Box<T>` (its deref is the body's `DerefBox` projection): an owned hop.
    Boxed { pointee: AirTy },
    /// An array or a slice, and its element type.
    Elem(AirTy),
    /// A value that holds no pointer: an integer, a float, `bool`, `char`, `!`, a fn item, `()`.
    Scalar,
    /// Anything else (an ADT, a tuple, a closure, a fn pointer, a `dyn`): may hold pointers in
    /// its fields.
    Other,
}

impl Shape {
    /// The hop a deref through this type makes; `None` for a type that is no pointer.
    pub fn hop(self) -> Option<Mode> {
        match self {
            Shape::Ref { mutable: true, .. } | Shape::Boxed { .. } => Some(Mode::Excl),
            Shape::Ref { mutable: false, .. } | Shape::Ptr { .. } => Some(Mode::Shared),
            Shape::Elem(_) | Shape::Scalar | Shape::Other => None,
        }
    }

    /// The type a deref through this type reaches; `None` for a type that is no pointer.
    pub fn pointee(self) -> Option<AirTy> {
        match self {
            Shape::Ref { pointee, .. } | Shape::Ptr { pointee, .. } | Shape::Boxed { pointee } => {
                Some(pointee)
            }
            Shape::Elem(_) | Shape::Scalar | Shape::Other => None,
        }
    }

    /// A shared pointer (`&T`, `*const T`): what the shared-to-mutable primitive starts from.
    pub fn is_shared_pointer(self) -> bool {
        matches!(self, Shape::Ref { mutable: false, .. } | Shape::Ptr { mutable: false, .. })
    }

    /// A mutable pointer (`&mut T`, `*mut T`): what the shared-to-mutable primitive makes.
    pub fn is_mut_pointer(self) -> bool {
        matches!(self, Shape::Ref { mutable: true, .. } | Shape::Ptr { mutable: true, .. })
    }
}

/// What a `static` is to `state`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StaticKind {
    /// A `static` whose type is `Freeze`: its bytes never change, so reading it is not `state`.
    Frozen,
    /// A `static` whose type is not `Freeze` (an atomic, a lock, a `Cell` inside): every use of
    /// its address is `state`.
    Interior,
    /// A `static mut`: every use of its address is `state`.
    Mutable,
}

/// What a call calls, as far as effects go.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Target<I> {
    /// A body whose summary is asked: a fn item or a method resolved at the instance's
    /// arguments, a closure's body, drop glue.
    Body(I),
    /// A method of an `Allocator` impl: its summary without `state` (an allocator's bookkeeping
    /// is its own; what it does to its caller is `alloc` or nothing, by its own body).
    Allocator(I),
    /// A row taken as written: a foreign function by the foreign table, an intrinsic by the
    /// intrinsic table, a fn pointer or `dyn` method whose type declares a row, a generic
    /// bound's declared row, a `trusted` list.
    Row { row: EffectSet, from: RowFrom },
    /// What the check cannot see: it may do anything (every word, `state` through any memory).
    Unseen(Unseen),
}

/// Where a [`Target::Row`] came from, for the refusal's words.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RowFrom {
    Foreign,
    Intrinsic,
    FnPtrType,
    DynMethod,
    Bound,
    Trusted,
}

/// Why a call is unseen.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Unseen {
    /// A foreign function the foreign table does not know.
    Foreign,
    /// A call through a fn pointer whose type declares no row.
    FnPtr,
    /// A call through a `dyn` whose method declares no row.
    Dyn,
    /// A callee with no body to walk (a body that did not lower).
    NoBody,
    /// Inline assembly.
    Asm,
    /// A method of a type parameter whose bound declares no row.
    Generic,
}

/// Which destructor is called and whether the context permits an elided drop.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DropStyle {
    Ordinary,
    Contextual { context: AirTy, is_bump_alloc: bool, needs_drop: bool },
}

impl fmt::Display for Unseen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Unseen::Foreign => "a foreign function the foreign table does not know",
            Unseen::FnPtr => "a call through a fn pointer whose type declares no `/` effect row",
            Unseen::Dyn => "a call through a `dyn` whose method declares no `/` effect row",
            Unseen::NoBody => "a callee whose body did not lower",
            Unseen::Asm => "inline assembly",
            Unseen::Generic => {
                "a method of a type parameter whose bound declares no `/` effect row"
            }
        })
    }
}

/// What the walk asks, for one body instance.
pub trait EffectFacts {
    /// A body instance: an item at ground arguments, or a generic body at its own parameters.
    type Inst: Copy + Ord + fmt::Debug;
    /// What must be made before a fact is known.
    type Need: Copy + fmt::Debug;
    /// The driver's own failure.
    type Error: fmt::Debug;

    /// What type `ty` (a handle of the body's table) is to the walk.
    fn shape(&self, ty: AirTy) -> Result<Answer<Shape, Self::Need>, Self::Error>;

    /// What the static in the scanned body's reference directory is to `state`.
    fn static_kind(&self, item: ItemId) -> Result<Answer<StaticKind, Self::Need>, Self::Error>;

    /// What a direct or witness-dispatched call calls. A [`Callee::Value`] is asked through
    /// [`Self::callable`] with the value's type.
    fn callee(&self, callee: Callee)
    -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error>;

    /// What calling a value of type `ty` calls: a closure's body, a fn item's, a fn pointer's
    /// declared row, or unseen.
    fn callable(&self, ty: AirTy) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error>;

    /// The drop glue of `ty`. A contextual destructor takes the place's address followed by
    /// the context. Return `None` when the selected drop runs nothing.
    fn drop_glue(
        &self,
        ty: AirTy,
        style: DropStyle,
    ) -> Result<Answer<Option<Target<Self::Inst>>, Self::Need>, Self::Error>;

    /// The row the callee's explicit parameter `arg` (0-based) demands of the value passed
    /// to it: the `#[blaze::pure]` or `#[blaze::expect(..)]` on the type parameter it is of
    /// (effect-check.md, "The bound a library writes"); `None` when it demands none.
    fn bound(
        &self,
        callee: Callee,
        arg: u32,
    ) -> Result<Answer<Option<EffectSet>, Self::Need>, Self::Error>;

    /// Signedness and bit width `(is_signed, bits)` of a primitive integer type `ty`, if known.
    /// Used by the scanner to fold provably-non-panicking constant shift/division/arithmetic
    /// asserts (e.g. `x / 8`, `x >> 3`, `Self::BITS - 1`).
    fn int_width(&self, _ty: AirTy) -> Option<(bool, u32)> {
        None
    }

    /// Return true only for alias-independent finite iterators whose progress
    /// state lives exclusively in the iterator local. Repeated `next` calls must
    /// reach `None` even if aliases mutate the underlying elements. Examples
    /// include integer `Range`, `RangeInclusive`, and slice or array iterators.
    /// Shared interior-mutable progress state such as `Rc<Cell<_>>` is excluded.
    fn is_finite_iterator(&self, _ty: AirTy) -> bool {
        false
    }

    /// The resolved method is `Iterator::next` and its `Option::None` discriminant is zero.
    /// A finite receiver type alone cannot distinguish `next` from a method that resets it.
    fn is_iterator_next(&self, _callee: Callee) -> bool {
        false
    }

    /// One verified `decreases` ranking covers this body's loops and every
    /// direct self-call. It cannot certify indirect calls or mutual recursion.
    fn has_termination_measure(&self) -> bool {
        false
    }

    /// Identifies the verified ranking used by all direct calls certified by
    /// `is_terminating_call`. Equal IDs within a recursive component must denote
    /// the same well-founded ranking across bodies. Return `None` if unknown.
    fn shared_termination_measure(&self) -> Option<u8> {
        None
    }

    /// Every direct call to this callee in the current body strictly decreases
    /// the ranking identified by `shared_termination_measure`. Without an ID
    /// this fact supplies no evidence to the solver.
    fn is_terminating_call(&self, _callee: Callee) -> bool {
        false
    }

    /// Scalar bit pattern of a `const` item (`ConstKind::Item`) if statically known, for folding
    /// provably-non-panicking constant asserts and dead constant branches (e.g. `Self::BITS - 1`,
    /// `i128::from(i32::MIN) <= i128::from(u16::MIN)`, `EMULATE_ATOMIC_BOOL`).
    fn const_item_scalar(
        &self,
        _item: ItemId,
    ) -> Result<Answer<Option<u128>, Self::Need>, Self::Error> {
        Ok(Answer::Have(None))
    }

    /// Scalar bit pattern of a specialized const generic parameter (`ConstKind::Param`) if
    /// statically known (e.g. `N = 8` in `slice::as_chunks::<8>()`).
    fn const_param_scalar(&self, _index: u32) -> Option<u128> {
        None
    }

    /// Byte size of `ty` (`Value::SizeOf`) if statically known (e.g. `size_of::<i32>() == 4`).
    fn type_size(&self, _ty: AirTy) -> Option<u64> {
        None
    }
}

/// Effect row of a compiler intrinsic (`#[rustc_intrinsic]`) by its declared name in `core::intrinsics`.
///
/// Returns `None` for intrinsics whose effects depend on type/callable arguments (`transmute`,
/// `catch_unwind`, `const_eval_select`) or that are unknown to this table (which drivers treat as
/// [`Unseen::Foreign`], never silently pure; rule 3).
pub fn intrinsic_effect_row(name: &str) -> Option<EffectSet> {
    match name {
        // Integer, bit, and comparison arithmetic (pure value operations).
        "add_with_overflow"
        | "sub_with_overflow"
        | "mul_with_overflow"
        | "wrapping_add"
        | "wrapping_sub"
        | "wrapping_mul"
        | "saturating_add"
        | "saturating_sub"
        | "unchecked_add"
        | "unchecked_sub"
        | "unchecked_mul"
        | "unchecked_div"
        | "unchecked_rem"
        | "unchecked_shl"
        | "unchecked_shr"
        | "exact_div"
        | "ctpop"
        | "ctlz"
        | "ctlz_nonzero"
        | "cttz"
        | "cttz_nonzero"
        | "bswap"
        | "bitreverse"
        | "rotate_left"
        | "rotate_right"
        | "three_way_compare"
        | "disjoint_bitor"
        | "carrying_mul_add"
        | "unchecked_funnel_shl"
        | "unchecked_funnel_shr"
        | "carryless_mul"
        | "integer_min"
        | "integer_max"
        | "blaze_int_cast"
        // Floating-point arithmetic and math intrinsics.
        | "sqrt"
        | "powi"
        | "sin"
        | "cos"
        | "powf"
        | "exp"
        | "exp2"
        | "log"
        | "log10"
        | "log2"
        | "fma"
        | "fmuladd"
        | "floor"
        | "ceil"
        | "trunc"
        | "round_ties_even"
        | "round"
        | "fabs"
        | "copysign"
        | "minnum"
        | "maxnum"
        | "minimumf16"
        | "minimumf32"
        | "minimumf64"
        | "minimumf128"
        | "maximumf16"
        | "maximumf32"
        | "maximumf64"
        | "maximumf128"
        | "minimum_number_nsz_f16"
        | "minimum_number_nsz_f32"
        | "minimum_number_nsz_f64"
        | "minimum_number_nsz_f128"
        | "maximum_number_nsz_f16"
        | "maximum_number_nsz_f32"
        | "maximum_number_nsz_f64"
        | "maximum_number_nsz_f128"
        | "fadd_fast"
        | "fsub_fast"
        | "fmul_fast"
        | "fdiv_fast"
        | "frem_fast"
        | "fadd_algebraic"
        | "fsub_algebraic"
        | "fmul_algebraic"
        | "fdiv_algebraic"
        | "frem_algebraic"
        | "float_to_int_unchecked"
        | "sqrtf32"
        | "sqrtf64"
        | "fabsf32"
        | "fabsf64"
        | "copysignf32"
        | "copysignf64"
        | "floorf32"
        | "floorf64"
        | "ceilf32"
        | "ceilf64"
        | "truncf32"
        | "truncf64"
        | "roundf32"
        | "roundf64"
        | "round_ties_even_f32"
        | "round_ties_even_f64"
        | "fmaf32"
        | "fmaf64"
        | "minnumf32"
        | "minnumf64"
        | "maxnumf32"
        | "maxnumf64"
        | "sinf32"
        | "sinf64"
        | "cosf32"
        | "cosf64"
        | "powf32"
        | "powf64"
        | "powif32"
        | "powif64"
        | "expf32"
        | "expf64"
        | "exp2f32"
        | "exp2f64"
        | "logf32"
        | "logf64"
        | "log10f32"
        | "log10f64"
        | "log2f32"
        | "log2f64"
        // Type, layout, comptime, and reflection queries.
        | "size_of"
        | "align_of"
        | "size_of_val"
        | "align_of_val"
        | "needs_drop"
        | "variant_count"
        | "offset_of"
        | "field_offset"
        | "vtable_size"
        | "vtable_align"
        | "discriminant_value"
        | "type_name"
        | "type_id"
        | "type_id_type_of"
        | "type_id_variants"
        | "type_id_fields"
        | "type_id_field_representing_type"
        | "field_representing_type_actual_type_id"
        | "field_representing_type_name"
        | "field_representing_type_offset"
        | "type_id_variant_name"
        | "type_id_variant_non_exhaustive"
        | "type_id_non_exhaustive"
        | "type_id_generics"
        | "type_id_eq"
        | "type_id_function_ptr"
        | "type_id_is_signed"
        | "type_id_array_len"
        | "type_id_element_ty"
        | "type_id_size_of"
        | "type_id_points_to"
        | "type_id_points_mutably"
        | "type_id_vtable"
        | "blaze_type_name_of"
        | "blaze_code_id"
        | "blaze_field_count"
        | "blaze_field_name"
        | "blaze_fn_code_hash"
        | "blaze_is_enum"
        | "blaze_is_unit_enum"
        | "blaze_record_schema_id"
        | "blaze_records_disjoint"
        | "blaze_type_schema_hash"
        | "blaze_variant_count"
        | "blaze_variant_name"
        | "overflow_checks"
        | "ub_checks"
        | "caller_location"
        | "is_val_statically_known"
        // Optimizer hints and no-op markers.
        | "black_box"
        | "likely"
        | "unlikely"
        | "assume"
        | "cold_path"
        | "unreachable"
        | "select_unpredictable"
        | "forget"
        | "rustc_peek"
        | "prefetch_read_data"
        | "prefetch_write_data"
        | "prefetch_read_instruction"
        | "prefetch_write_instruction"
        | "__rust_no_alloc_shim_is_unstable_v2"
        // Pointer arithmetic, metadata, and raw memory ops (writing through an existing `*mut`
        // does not introduce `SharedToMut`; `UnsafeCell::get` is caught where `*mut` is created).
        | "offset"
        | "arith_offset"
        | "ptr_offset_from"
        | "ptr_offset_from_unsigned"
        | "ptr_metadata"
        | "aggregate_raw_ptr"
        | "ptr_guaranteed_cmp"
        | "ptr_mask"
        | "slice_get_unchecked"
        | "raw_eq"
        | "compare_bytes"
        | "read_via_copy"
        | "write_via_move"
        | "write_box_via_move"
        | "copy"
        | "copy_nonoverlapping"
        | "write_bytes"
        | "typed_swap_nonoverlapping"
        | "nontemporal_store"
        | "init_zeroed"
        // Static validity guards: compile-time/UB guards that statically do nothing for valid types.
        | "assert_inhabited"
        | "assert_zero_valid"
        | "assert_mem_uninitialized_valid" => Some(EffectSet::PURE),
        // SIMD lane operations.
        n if n.starts_with("simd_") => Some(EffectSet::PURE),
        // Unconditional abort.
        "abort_immediate" => Some(EffectSet::PANIC),
        // Volatile and atomic memory operations touch shared/observable state.
        "volatile_load"
        | "volatile_store"
        | "unaligned_volatile_load"
        | "unaligned_volatile_store"
        | "volatile_copy_memory"
        | "volatile_copy_nonoverlapping_memory"
        | "volatile_set_memory" => Some(EffectSet::STATE),
        n if n.starts_with("atomic_") => Some(EffectSet::STATE),
        // GPU device intrinsics: barriers, subgroup ops, quad derivatives, and implicit-LOD
        // texture sampling require convergent control flow; other device ops only require DEVICE.
        "gpu_barrier" | "workgroup_barrier" | "storage_barrier" | "gpu_tex_sample_implicit" => {
            Some(EffectSet::DEVICE.union(EffectSet::CONVERGENT))
        }
        n if n.starts_with("gpu_subgroup_") || n.starts_with("gpu_deriv_") => {
            Some(EffectSet::DEVICE.union(EffectSet::CONVERGENT))
        }
        "gpu_tex_sample_lod" | "gpu_tex_sample_grad" | "gpu_tex_load" | "gpu_discard" | "gpu_ray_query" => {
            Some(EffectSet::DEVICE)
        }
        n if n.starts_with("gpu_builtin_") => Some(EffectSet::DEVICE),
        _ => None,
    }
}

/// Effect row of a known foreign (`extern "C"` / `"system"`) libc, POSIX, Linux, Darwin, or Windows
/// symbol by its declared name.
///
/// Known host contracts include capability use independently of blocking and allocation.
/// Unknown symbols return `None` so the driver retains [`Unseen::Foreign`] and charges
/// [`EffectSet::HOST_ALL`]. A known symbol that can invoke arbitrary code gets that same row.
pub fn foreign_effect_row(name: &str) -> Option<EffectSet> {
    let blocking = EffectSet::STATE.union(EffectSet::BLOCK);
    let fs = blocking.union(EffectSet::FS);
    let net = blocking.union(EffectSet::NET);
    let io = fs.union(net);
    match name {
        // Pure C memory and string primitives (no allocation, blocking, panic, or global state).
        "memcmp"
        | "bcmp"
        | "strlen"
        | "strnlen"
        | "memchr"
        | "memcpy"
        | "memmove"
        | "memset" => Some(EffectSet::PURE),

        // Win32 process/thread metadata, clocks, error state, wakes and page mappings.
        // As for mmap, OS-managed pages and handles do not call the Rust global allocator.
        "GetLastError"
        | "SetLastError"
        | "WSAGetLastError"
        | "RtlNtStatusToDosError"
        | "GetCurrentProcess"
        | "GetCurrentProcessId"
        | "GetCurrentThreadId"
        | "GetCurrentThreadStackLimits"
        | "GetStdHandle"
        | "GetSystemInfo"
        | "IsProcessorFeaturePresent"
        | "GetNumaHighestNodeNumber"
        | "QueryPerformanceCounter"
        | "QueryPerformanceFrequency"
        | "GetSystemTimePreciseAsFileTime"
        | "CertVerifyTimeValidity"
        | "SwitchToThread"
        | "WakeByAddressSingle"
        | "WakeByAddressAll"
        | "WakeConditionVariable"
        | "ReleaseSRWLockExclusive"
        | "VirtualAlloc"
        | "VirtualAllocExNuma"
        | "VirtualFree"
        | "VirtualProtect"
        | "FlushInstructionCache" => Some(EffectSet::STATE),

        // Waits, synchronization, process and handle management. Include BLOCK for calls
        // that may take loader locks, wait on another process or serialize kernel state.
        "Sleep"
        | "WaitForSingleObject"
        | "WaitForMultipleObjects"
        | "WaitOnAddress"
        | "AcquireSRWLockExclusive"
        | "SleepConditionVariableSRW"
        | "CreateEventW"
        | "SetEvent"
        | "CreateIoCompletionPort"
        | "PostQueuedCompletionStatus"
        | "CreatePipe"
        | "PeekNamedPipe"
        | "SetNamedPipeHandleState"
        | "GetConsoleMode"
        | "SetConsoleMode"
        | "GetConsoleScreenBufferInfo"
        | "GetHandleInformation"
        | "SetHandleInformation"
        | "DuplicateHandle"
        | "CloseHandle"
        | "GetFileType"
        | "GetModuleHandleW"
        | "GetModuleFileNameW"
        | "GetProcAddress"
        | "K32EnumProcessModules"
        | "K32GetProcessMemoryInfo"
        | "RtlAddFunctionTable"
        | "RtlDeleteFunctionTable"
        | "ProcessPrng"
        | "GetProcessTimes"
        | "GetSystemTimes"
        | "OpenProcess"
        | "GetExitCodeProcess"
        | "ResumeThread"
        | "InitializeProcThreadAttributeList"
        | "UpdateProcThreadAttribute"
        | "DeleteProcThreadAttributeList"
        | "CreateJobObjectW"
        | "SetInformationJobObject"
        | "AssignProcessToJobObject"
        | "DeriveAppContainerSidFromAppContainerName"
        | "FreeSid"
        | "WHvGetCapability"
        | "WHvCreatePartition"
        | "WHvSetPartitionProperty"
        | "WHvSetupPartition"
        | "WHvDeletePartition"
        | "WHvMapGpaRange"
        | "WHvUnmapGpaRange"
        | "WHvCreateVirtualProcessor"
        | "WHvDeleteVirtualProcessor"
        | "WHvGetVirtualProcessorRegisters"
        | "WHvSetVirtualProcessorRegisters" => Some(blocking),

        // Termination can target the current process. A guest CPU can run indefinitely.
        "ExitProcess" | "TerminateProcess" | "TerminateJobObject" | "WHvRunVirtualProcessor" => {
            Some(blocking.union(EffectSet::DIVERGE))
        }

        // File-backed mappings, directories, image launch and profile creation can all
        // reach the filesystem. Even an overlapped operation can block at submission.
        "NtCreateFile"
        | "NtFlushBuffersFileEx"
        | "CreateFileW"
        | "DeleteFileW"
        | "GetFileAttributesW"
        | "GetFileInformationByHandle"
        | "GetFileInformationByHandleEx"
        | "GetFileSizeEx"
        | "SetFileInformationByHandle"
        | "MoveFileExW"
        | "CreateDirectoryW"
        | "RemoveDirectoryW"
        | "GetTempPathW"
        | "FlushFileBuffers"
        | "LockFileEx"
        | "UnlockFileEx"
        | "CreateFileMappingW"
        | "MapViewOfFile"
        | "UnmapViewOfFile"
        | "PrefetchVirtualMemory"
        | "CreateProcessW"
        | "CreateAppContainerProfile"
        | "DeleteAppContainerProfile" => Some(fs),

        "WSAStartup" | "WSASocketW" => Some(net),

        // Generic I/O handles include sockets. Certificate stores may use local files
        // or remote providers. Neither capability can be ruled out by the symbol alone.
        "ReadFile"
        | "WriteFile"
        | "DeviceIoControl"
        | "GetOverlappedResult"
        | "CancelIoEx"
        | "CertOpenStore"
        | "CertEnumCertificatesInStore"
        | "CertFreeCertificateContext"
        | "CertCloseStore" => Some(io),

        // Thread, process and clock queries and nonblocking synchronization.
        "pthread_self"
        | "pthread_threadid_np"
        | "pthread_mach_thread_np"
        | "pthread_from_mach_thread_np"
        | "pthread_get_stackaddr_np"
        | "pthread_get_stacksize_np"
        | "pthread_attr_init"
        | "pthread_attr_destroy"
        | "pthread_attr_getstack"
        | "pthread_attr_getstacksize"
        | "pthread_get_qos_class_np"
        | "pthread_set_qos_class_self_np"
        | "pthread_getspecific"
        | "pthread_key_delete"
        | "pthread_mutex_trylock"
        | "pthread_mutex_unlock"
        | "pthread_cond_signal"
        | "pthread_cond_broadcast"
        | "os_unfair_lock_trylock"
        | "os_unfair_lock_unlock"
        | "__ulock_wake"
        | "sched_yield"
        | "clock_gettime"
        | "clock_getres"
        | "gettimeofday"
        | "time"
        | "mach_absolute_time"
        | "mach_continuous_time"
        | "mach_timebase_info"
        | "mach_thread_self"
        | "mach_task_self_"
        | "mach_host_self"
        | "mach_port_deallocate"
        | "mach_port_mod_refs"
        | "host_page_size"
        | "host_statistics64"
        | "task_info"
        | "thread_info"
        | "thread_resume"
        | "thread_get_state"
        | "vm_deallocate"
        | "getpid"
        | "getppid"
        | "gettid"
        | "getuid"
        | "geteuid"
        | "getgid"
        | "getegid"
        | "getpgid"
        | "getpgrp"
        | "getsid"
        | "setpgid"
        | "setsid"
        | "__error"
        | "__errno_location"
        | "getpagesize"
        | "getrusage"
        | "getrlimit"
        | "getpriority"
        | "setpriority"
        | "memorystatus_control"
        | "proc_pidinfo"
        | "proc_pid_rusage"
        | "proc_listallpids"
        | "uname"
        | "getenv"
        | "sigaction"
        | "signal"
        | "sigemptyset"
        | "sigfillset"
        | "sigaddset"
        | "sigdelset"
        | "sigismember"
        | "sigaltstack"
        | "mprotect"
        | "pipe"
        | "pipe2"
        | "kqueue"
        | "epoll_create1"
        | "eventfd"
        | "_dyld_image_count"
        | "_dyld_get_image_name"
        | "_dyld_get_image_vmaddr_slide"
        | "_dyld_get_image_header"
        | "posix_spawnattr_setflags"
        | "posix_spawnattr_setsigdefault"
        | "posix_spawnattr_setsigmask" => Some(EffectSet::STATE),

        // Waits, including entropy acquisition before the random pool is ready.
        "thread_suspend"
        | "getrandom"
        | "nanosleep"
        | "clock_nanosleep"
        | "usleep"
        | "sleep"
        | "pause"
        | "waitpid"
        | "wait4"
        | "waitid"
        | "pthread_join"
        | "pthread_mutex_lock"
        | "pthread_cond_wait"
        | "pthread_cond_timedwait"
        | "pthread_rwlock_rdlock"
        | "pthread_rwlock_wrlock"
        | "os_unfair_lock_lock"
        | "os_unfair_lock_lock_with_options"
        | "sem_wait"
        | "futex"
        | "__ulock_wait"
        | "__ulock_wait2" => Some(blocking),

        // File metadata and path operations can wait for storage just like reads.
        "pthread_getname_np"
        | "pthread_setname_np"
        | "vm_read_overwrite"
        | "mach_vm_read_overwrite"
        | "proc_pidpath"
        | "umask"
        | "mmap"
        | "munmap"
        | "madvise"
        | "stat"
        | "lstat"
        | "fstatat"
        | "statfs"
        | "access"
        | "faccessat"
        | "readlink"
        | "readlinkat"
        | "chdir"
        | "fchdir"
        | "mkdir"
        | "mkdirat"
        | "mkfifo"
        | "rmdir"
        | "unlink"
        | "unlinkat"
        | "rename"
        | "renameat"
        | "renameatx_np"
        | "link"
        | "linkat"
        | "symlink"
        | "symlinkat"
        | "chmod"
        | "fchmod"
        | "chown"
        | "fchown"
        | "truncate"
        | "ftruncate"
        | "lseek"
        | "clonefile"
        | "fclonefileat"
        | "setxattr"
        | "fsetxattr"
        | "getxattr"
        | "fgetxattr"
        | "removexattr"
        | "utimensat"
        | "futimens"
        | "pread"
        | "pwrite"
        | "preadv"
        | "pwritev"
        | "open"
        | "openat"
        | "fsync"
        | "fdatasync"
        | "msync"
        | "sync"
        | "flock" => Some(fs),

        // Socket setup and options also exercise network authority.
        "getpeereid"
        | "socket"
        | "socketpair"
        | "listen"
        | "setsockopt"
        | "getsockopt"
        | "getsockname"
        | "getpeername"
        | "shutdown"
        | "accept"
        | "accept4"
        | "send"
        | "recv"
        | "recvfrom" => Some(net),

        // An fd may be a file or a socket. Unix-domain destinations can use paths.
        "sysctl"
        | "sysctlbyname"
        | "sysctlnametomib"
        | "proc_pidfdinfo"
        | "isatty"
        | "fcntl"
        | "ioctl"
        | "dup"
        | "dup2"
        | "epoll_ctl"
        | "fstat"
        | "fstatfs"
        | "bind"
        | "read"
        | "write"
        | "readv"
        | "writev"
        | "close"
        | "connect"
        | "sendto"
        | "sendmsg"
        | "recvmsg" // SCM_RIGHTS can import file descriptors.
        | "poll"
        | "ppoll"
        | "select"
        | "pselect"
        | "kevent"
        | "kevent64"
        | "kevent_id"
        | "kevent_qos"
        | "epoll_wait"
        | "epoll_pwait" => Some(io),

        // Library calls that may allocate or take an internal lock.
        "pthread_setspecific"
        | "pthread_key_create"
        | "unsetenv"
        | "malloc"
        | "calloc"
        | "realloc"
        | "free"
        | "setenv"
        | "host_processor_info"
        | "posix_spawnattr_init"
        | "posix_spawnattr_destroy"
        | "posix_spawn_file_actions_init"
        | "posix_spawn_file_actions_destroy"
        | "posix_spawn_file_actions_adddup2"
        | "sandbox_free_error" => Some(blocking.union(EffectSet::ALLOC)),

        // Library calls that may consult procfs, zoneinfo, or other host files.
        "pthread_getattr_np"
        | "gmtime_r"
        | "localtime_r"
        | "sysconf"
        | "getloadavg"
        | "getcwd"
        | "getentropy"
        | "arc4random_buf"
        | "dladdr"
        | "dlerror"
        | "realpath" => Some(fs.union(EffectSet::ALLOC)),

        // Process and image changes may run file actions and close inherited fds.
        "posix_spawn"
        | "vfork"
        | "_exit"
        | "execv"
        | "execve" => Some(io.union(EffectSet::DIVERGE).union(EffectSet::ALLOC)),

        // Signals, loader hooks, stream callbacks, atfork/exit handlers and NSS can run user code.
        "pthread_sigmask"
        | "sigprocmask"
        | "pthread_kill"
        | "kill"
        | "killpg"
        | "raise"
        | "dlsym"
        | "fflush"
        | "fcopyfile"
        | "fork"
        | "exit"
        | "abort"
        | "dlopen"
        | "dlclose"
        | "getpwuid"
        | "getpwuid_r" => Some(EffectSet::HOST_ALL),

        _ => None,
    }
}

/// Effect row of a `core::core_arch` / `extern "llvm-intrinsic"` hardware instruction intrinsic by
/// its declared name (or LLVM `link_name`).
///
/// Only strictly known register/ALU/CRC/crypto/SIMD instructions are classified as `PURE`, and
/// memory-barrier/yield/pause hints as `STATE`; unknown intrinsics return `None` (treated as
/// [`Unseen::Foreign`], never silently pure; rule 3).
pub fn core_arch_intrinsic_effect_row(name: &str) -> Option<EffectSet> {
    match name {
        // Hardware CRC32 / CRC32C register instructions (aarch64 & x86_64 SSE4.2).
        "___crc32b" | "___crc32h" | "___crc32w" | "___crc32d" | "___crc32cb" | "___crc32ch"
        | "___crc32cw" | "___crc32cd" | "__crc32b" | "__crc32h" | "__crc32w" | "__crc32d"
        | "__crc32cb" | "__crc32ch" | "__crc32cw" | "__crc32cd" | "crc32_32_8" | "crc32_32_16"
        | "crc32_32_32" | "crc32_64_64" | "_mm_crc32_u8" | "_mm_crc32_u16" | "_mm_crc32_u32"
        | "_mm_crc32_u64" | "___jcvt" => Some(EffectSet::PURE),
        n if n.starts_with("llvm.aarch64.crc32")
            || n.starts_with("llvm.x86.sse42.crc32")
            || n == "llvm.x86.avx2.pshuf.b"
            || n == "llvm.x86.ssse3.pshuf.b.128"
            || n.starts_with("llvm.aarch64.crypto.")
            || n.starts_with("llvm.x86.aesni.")
            || n.starts_with("llvm.x86.sha")
            || n.starts_with("llvm.x86.pclmulqdq") =>
        {
            Some(EffectSet::PURE)
        }
        // CPU memory barriers, pause, and yield hints touch architectural ordering state but never
        // allocate, panic, or block.
        "__isb" | "__dsb" | "__dmb" | "__yield" | "__sev" | "__sevl"
        | "__nop" | "_mm_pause" | "_mm_lfence" | "_mm_sfence" | "_mm_mfence" => {
            Some(EffectSet::STATE)
        }
        "__wfe" | "__wfi" => Some(EffectSet::STATE.union(EffectSet::BLOCK)),
        _ => None,
    }
}
