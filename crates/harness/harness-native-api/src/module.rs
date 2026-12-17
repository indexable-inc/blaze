//! The module ABI: what a den-native module cdylib exports and the host calls (den:docs/hot-reload.md, Native modules).
//!
//! [`module!`](crate::module!) exports, under names suffixed with the module's name (so any number of modules also link into
//! the host as rlibs, its built-in copies):
//!
//! - `den_module_manifest_<name>`: a data-only [`Manifest`] static (hyperion's schema 3) the host reads with `dlsym` before any
//!   code of the image runs: the rustc build id and this crate's layout table as the image's copy has it.
//! - `den_module_v2_init_<name>(world) -> 0`: create the module's systems. The host calls it with the world's scope set to the
//!   module's own entity, so all it makes is a child of that entity; deinit is the host deleting it, which drops the systems'
//!   closures through the image that made them while it is still mapped. The module keeps no state of its own.
//! - `den_module_take_panic_<name>(buf, cap) -> len`: a panic the image caught at an entry (init, a system), for the host's log.
//!   After one the image is quarantined: every entry returns at once.
use core::ffi::{CStr, c_int, c_void};
use harness_native_flecs::WorldRef;
use hyperion_manifest_types::manifest_u32;
pub use hyperion_manifest_types::{DEP_REQUIRED, MANIFEST_MAGIC, MANIFEST_SCHEMA, Manifest, ManifestDep};

// SAFETY: call only the versioned symbol from a live image with the compatible
// host world and callback lifetime described by `init`.
pub type InitFn = unsafe extern "C" fn(world: *mut c_void) -> c_int;
pub type TakePanicFn = hyperion_abi::TakePanicFn;

// Version 1 exported den_module_init_<name> and passed a bare WorldCore.
// Version 2 passes RefCell<WorldCore>. Never alias the old entry point.
/// Require this manifest contract before passing a world to a module.
pub const WORLD_ABI_VERSION: u32 = 2;
/// Append the module name for lookup. An incompatible image has no such entry.
pub const INIT_PREFIX: &str = "den_module_v2_init_";
const _: () = assert!(WORLD_ABI_VERSION == 2);

/// The init entry returns this after a panic (the message waits in `den_module_take_panic_<name>`).
pub const INIT_PANICKED: c_int = 1;

// ALLOW-STATE: per image, read only by this image's host through the manifest (`deps`).
static DEPS: [ManifestDep; 1] = [ManifestDep { flags: DEP_REQUIRED, _pad: 0, layouts: &crate::API_LAYOUTS }];

/// The manifest of a module built against this crate: one required dependency, its layouts.
#[must_use]
pub const fn manifest(name: &'static CStr) -> Manifest {
    manifest_with_deps(name, &DEPS)
}

/// A module's complete API tuple. Every listed crate is checked before any of its code runs.
#[must_use]
pub const fn manifest_with_deps(name: &'static CStr, deps: &'static [ManifestDep]) -> Manifest {
    Manifest {
        magic: MANIFEST_MAGIC,
        schema: MANIFEST_SCHEMA,
        size: manifest_u32(size_of::<Manifest>()),
        name: name.as_ptr(),
        version: 1,
        contract: WORLD_ABI_VERSION,
        host_need: 0,
        _pad: 0,
        build_id: hyperion_abi::BUILD_ID,
        n_deps: manifest_u32(deps.len()),
        n_data: 0,
        deps: deps.as_ptr(),
        data: core::ptr::null(),
        n_local: 0,
        _pad2: 0,
        local: core::ptr::null(),
    }
}

// Quarantine handles ordinary install panics. A second panic (including from
// dropping the original payload) or a mailbox failure must stay in this image.
fn abort_on_unwind<R>(entry: impl FnOnce() -> R) -> R {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(entry)) {
        Ok(value) => value,
        Err(_) => std::process::abort(),
    }
}

/// Body of the versioned init entry: `install` under this image's panic catch, after which a fault quarantines the image.
///
/// # Safety
/// `world` comes from a layout-compatible host's `World::as_ptr` and stays live on
/// its world thread outside `progress` for this call. The host must keep this
/// image mapped until all installed callbacks, hooks and drop glue are retired.
// SAFETY: only the host can establish the pointer's provenance and ownership.
// WorldRef checks null and alignment and borrows the host cell for install.
pub unsafe fn init(world: *mut c_void, install: fn(WorldRef<'_>)) -> c_int {
    abort_on_unwind(|| {
        hyperion_panic::enable_quarantine();
        hyperion_panic::catch(
            "init",
            || INIT_PANICKED,
            || {
                // Hook installation can panic. Keep it inside the ABI boundary
                // and avoid recursively wrapping the hook on repeated init.
                static HOOK: std::sync::Once = std::sync::Once::new();
                HOOK.call_once(|| {
                    let default = std::panic::take_hook();
                    std::panic::set_hook(Box::new(move |info| {
                        if let Some(l) = info.location() {
                            hyperion_panic::note_location(l);
                        }
                        default(info);
                    }));
                });
                // SAFETY: the host keeps its original world pointer live on this
                // thread and the higher-ranked install function cannot retain the borrow.
                install(unsafe { WorldRef::from_ptr(world) });
                0
            },
        )
    })
}

/// Body of `den_module_take_panic_<name>`.
///
/// # Safety
/// For nonzero `cap`, `buf` must designate `cap` exclusively writable bytes
/// in a single live allocation. The bytes may be uninitialized.
// SAFETY: the caller owns the destination. The copy is bounded by both the
// supplied capacity and the local mailbox, and a zero-byte copy skips buf.
pub unsafe fn take_panic(buf: *mut u8, cap: usize) -> usize {
    abort_on_unwind(|| {
        // Match hyperion_panic's fixed mailbox. Never form a Rust slice over
        // potentially uninitialized caller storage or touch the unused tail.
        let mut message = [0u8; 1024];
        let len = hyperion_panic::take(&mut message);
        let copied = len.min(cap).min(message.len());
        if copied != 0 && !buf.is_null() {
            // SAFETY: the fresh local array cannot overlap the caller's exclusive
            // buffer. Both have at least copied bytes, with byte alignment.
            unsafe { core::ptr::copy_nonoverlapping(message.as_ptr(), buf, copied) };
        }
        len
    })
}

/// Export a module: `harness_native_api::module!("hover", install);` with `fn install(w: WorldRef)` creating its systems.
/// Each module name must be unique among images linked into the same symbol namespace.
/// The three `export_name` attributes require literals at the caller's item definitions.
/// A function or const generic cannot emit these per-image linker symbols.
#[macro_export]
macro_rules! module {
    ($name:literal, $install:path) => {
        $crate::module!($name, $install, [$crate::API_LAYOUTS]);
    };
    ($name:literal, $install:path, [$($layouts:path),+ $(,)?]) => {
        // Per image, data only; kept alive by its exported manifest.
        static DEN_MODULE_DEPS: &[$crate::module::ManifestDep] = &[
            $($crate::module::ManifestDep { flags: $crate::module::DEP_REQUIRED, _pad: 0, layouts: &$layouts }),+
        ];
        // SAFETY: the module name reserves this unique manifest symbol. The
        // name and dependency table live for the lifetime of the image.
        #[unsafe(export_name = concat!("den_module_manifest_", $name))]
        pub static DEN_MODULE_MANIFEST: $crate::module::Manifest =
            match ::core::ffi::CStr::from_bytes_with_nul(concat!($name, "\0").as_bytes()) {
                Ok(c) => $crate::module::manifest_with_deps(c, DEN_MODULE_DEPS),
                // An interior NUL would identify the wrong module. Reject the image at the magic check.
                Err(_) => $crate::module::Manifest { magic: 0, ..$crate::module::manifest(c"") },
            };

        /// # Safety
        /// Pass the compatible host's live `World::as_ptr` on its world thread
        /// outside progress. Keep this image mapped until all hooks and callbacks
        /// and their destructors are retired.
        // SAFETY: the unique v2 symbol accepts only the host's borrowed
        // RefCell world. init contains panics before returning across C.
        #[unsafe(export_name = concat!("den_module_v2_init_", $name))]
        pub unsafe extern "C" fn den_module_init(world: *mut ::core::ffi::c_void) -> ::core::ffi::c_int {
            // SAFETY: the export requires the same world and image lifetime as init.
            unsafe { $crate::module::init(world, $install) }
        }

        /// # Safety
        /// For nonzero capacity, provide exclusive write access to `cap` bytes
        /// in one live allocation. Null is permitted for zero capacity.
        // SAFETY: this module's unique panic symbol forwards the host buffer
        // unchanged to take_panic, which aborts on unwind.
        #[unsafe(export_name = concat!("den_module_take_panic_", $name))]
        pub unsafe extern "C" fn den_module_take_panic(buf: *mut u8, cap: usize) -> usize {
            // SAFETY: the export requires exclusive storage for the forwarded capacity.
            unsafe { $crate::module::take_panic(buf, cap) }
        }

        // The loader resolves raw symbols and cannot type-check them itself.
        const _: $crate::module::InitFn = den_module_init;
        const _: $crate::module::TakePanicFn = den_module_take_panic;
    };
}
