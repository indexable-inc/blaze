//! Edition preludes. The compiler selects [`blaze_2026_11`] for existing programs.
//! [`v2026_11`] provides the capability-based collections and formatting functions.

#![cfg_attr(not(test), no_std)]
#![deny(unsafe_code)]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(
    allocator_ext,
    atomic_internals,
    auto_traits,
    coerce_unsized,
    const_cmp,
    const_trait_impl,
    contracts,
    core_intrinsics,
    custom_inner_attributes,
    default_field_values,
    fn_static,
    freeze,
    generic_atomic,
    intrinsics,
    macro_attr,
    marker_trait_attr,
    negative_impls,
    portable_simd,
    register_tool,
    rustc_attrs,
    specialization,
    thread_local,
    type_info,
    unsize
)]
#![allow(
    internal_features,
    reason = "`core_intrinsics` for the one reflection intrinsic `own::raw` asks directly \
              (`type_id_vtable`, of an unsized type); `atomic_internals` for the bound of \
              `Atomic<T>` (`AtomicPrimitive`), which `own`'s one `Owns` impl for every atomic \
              has to name; `rustc_attrs` for `#[rustc_comptime]` on `own`'s walk, which calls \
              reflection's compile-time-only functions and so is compile-time-only itself"
)]
#![allow(
    incomplete_features,
    reason = "`contracts`: nightly's `#[core::contracts::ensures]`, the one contract form both \
              builders read"
)]
#![register_tool(blaze)]

#[cfg(test)]
mod bridge_tests;

/// Import `blaze_prelude::blaze_2027::*` for borrowed collection methods and the print functions
/// that take one text, which shadow those of the earlier prelude.
pub mod blaze_2027 {
    pub use super::blaze_2026_11::*;
    pub use blaze_iter::Items;
    pub use blaze_text::Text;
    pub use blaze_assert as assert;
    pub use blaze_assert::assert;
    pub use blaze_runtime::out::{eprint, panic, print, todo, unreachable};
}

#[cfg(test)]
#[test]
fn borrowed_vector() {
    use self::blaze_2027::{Items, Vec};
    let v = Vec::<i32>::new();
    assert_eq!(v.map(|x| *x).next(), None);
    assert_eq!(v.len(), 0);
}

/// Compiler-selected prelude with entry grants and capability-based collections.
pub mod blaze_2026_11 {
    // Preserve both the panic module and macro exposed by the edition prelude.
    pub use core::panic;
    pub use core::prelude::rust_2024::{
        AsMut, AsRef, AsyncFn, AsyncFnMut, AsyncFnOnce, Clone, Copy, Default, DoubleEndedIterator,
        Drop, Eq, Err, ExactSizeIterator, Extend, Fn, FnMut, FnOnce, From, FromIterator, Future,
        Into, IntoFuture, IntoIterator, Iterator, None, Ok, Option, Ord, PartialEq, PartialOrd,
        Result, Send, Sized, Some, Sync, TryFrom, TryInto, Unpin, align_of, align_of_val, drop,
        size_of, size_of_val,
        Debug, Hash, alloc_error_handler, assert, assert_eq, assert_ne, bench, cfg, cfg_select,
        column, compile_error, concat,
        debug_assert, debug_assert_eq, debug_assert_ne, derive, env, file, format_args,
        global_allocator, include, include_bytes, include_str, line, matches, module_path,
        option_env, stringify, test, test_case, todo, r#try, unimplemented, unreachable, write, writeln,
    };

    pub use blaze_hash::cap::{Map, OrderMap, OrderSet, Set};
    pub use blaze_own::cap::{BitCol, Buckets, Lists, Soa, String, Vec};
    pub use blaze_own::{AllocFailure, DropWith, Provide};

    // Keep these legacy exports only for the Box<dyn Trait, &Frame> and Heap fixtures
    // x-clo-07-returned, x-gen-06-box-dyn-drop and x-unsize-01-pin-box-async.
    // v2026_11 uses cap::Box with zero allocator bytes and has no legacy exports.
    pub use blaze_own::Box;
    pub use blaze_runtime::mem::{Frame, Heap, format_in};

    pub use blaze_runtime::{
        cx::Cx,
        entry::Error,
        fmt::{FmtArgs, FmtSpec, format, format_into},
        mem::Alloc,
    };
    pub use blaze_memo::Memo;
    pub use blaze_reflect::{Enum, EnumMeta, FromLowercaseStr, FromSnakeStr, FromVariantStr, UnitEnum};
    pub use blaze_runtime::safety::{RelPath, ScopeGuard, Secret, Url};

    pub use blaze_locale::Locale;

    // Entry grants are available without an explicit import (D104).
    pub use blaze_runtime::{
        args::Args,
        audio::Audio,
        automation::Automation,
        clock::Clock,
        code::Code,
        device::{Bluetooth, Camera, Clipboard, Location, Notify, Screen, Serial, Usb},
        env::{Env, EnvVar},
        fs::{Dir, Fs, ReadOnly, ReadWrite},
        grant::Spec,
        host::Host,
        input::In,
        keys::Keys,
        mem::Mem,
        net::Net,
        opener::Opener,
        out::Out, fmt::{print, println},
        power::Power,
        rng::Rng,
        roots::Roots,
        streams::Streams,
        term::Term,
        user::User,
        window::Window,
    };
    #[cfg(feature = "requests")]
    pub use blaze_runtime::requests::Http;
}

/// Explicit capabilities and collections that store zero bytes of allocator state.
pub mod v2026_11 {
    // Each path exports both the trait and its derive macro.
    pub use core::fmt::Debug;
    pub use core::hash::Hash;
    pub use core::prelude::rust_2024::{
        AsMut, AsRef, AsyncFn, AsyncFnMut, AsyncFnOnce, Clone, Copy, Default, DoubleEndedIterator,
        Drop, Eq, Err, ExactSizeIterator, Extend, Fn, FnMut, FnOnce, From, FromIterator, Future,
        Into, IntoFuture, IntoIterator, Iterator, None, Ok, Option, Ord, PartialEq, PartialOrd,
        Result, Send, Sized, Some, Sync, TryFrom, TryInto, Unpin, align_of, align_of_val, drop,
        size_of, size_of_val,
    };

    pub use blaze_hash::cap::{Map, OrderMap, OrderSet, Set};
    pub use blaze_own::cap::{BitCol, Box, Buckets, Lists, Soa, String, Vec};
    pub use blaze_own::{AllocFailure, DropWith, Provide};

    pub use blaze_runtime::clock::Clock;
    pub use blaze_runtime::cx::Cx;
    pub use blaze_runtime::env::{Env, EnvVar};
    pub use blaze_runtime::fmt::{FmtArgs, FmtSpec, format, format_into};
    pub use blaze_runtime::fs::Fs;
    pub use blaze_runtime::mem::Alloc;
    pub use blaze_memo::Memo;
    pub use blaze_runtime::net::Net;
    pub use blaze_runtime::{out::Out, fmt::{print, println}};
    pub use blaze_runtime::rng::Rng;
    pub use blaze_runtime::safety::{RelPath, ScopeGuard, Secret, Url};
}

#[cfg(test)]
#[test]
fn canonical_prelude() -> Result<(), blaze_runtime::fmt::FmtError> {
    use crate::v2026_11::{
        Alloc, AllocFailure, BitCol, Box, Buckets, Clock, Cx, DropWith, Env, EnvVar, FmtArgs,
        FmtSpec, Fs, Lists, Map, Memo, Net, OrderMap, OrderSet, Out, Provide, RelPath, Rng,
        ScopeGuard, Secret, Set, Soa, String, Url, Vec, format, format_into, print, println,
    };
    use blaze_runtime::io::Io;
    use blaze_runtime::mem::TASK_FRAME;
    use core::marker::PhantomData;
    use core::time::Duration;

    // Type identity catches an accidental switch to a stored-allocator collection.
    let _: PhantomData<(
        BitCol, Box<u8>, Buckets<u8, 2>, Lists<u8>, Soa<(u64, u32)>, String, Vec<u8>,
        Map<u8, u8>, OrderMap<u8, u8>, OrderSet<u8>, Set<u8>,
    )> = PhantomData::<(
        blaze_own::cap::BitCol, blaze_own::cap::Box<u8>, blaze_own::cap::Buckets<u8, 2>, blaze_own::cap::Lists<u8>,
        blaze_own::cap::Soa<(u64, u32)>, blaze_own::cap::String, blaze_own::cap::Vec<u8>, blaze_hash::cap::Map<u8, u8>,
        blaze_hash::cap::OrderMap<u8, u8>, blaze_hash::cap::OrderSet<u8>, blaze_hash::cap::Set<u8>,
    )>;
    let _capabilities = PhantomData::<(Clock, Cx, Env, Fs, Net, Out, Rng)>;
    let _safety = PhantomData::<(
        Secret<8>, EnvVar<'static>, ScopeGuard<(), fn(())>,
        AllocFailure,
    )>;
    let _: PhantomData<(RelPath<'static>, Url<'static>, Memo<u8, u8>)> = PhantomData::<(
        blaze_runtime::safety::RelPath<'static>, blaze_runtime::safety::Url<'static>, blaze_memo::Memo<u8, u8>,
    )>;

    let io = Io::sim(11);
    let cx = match io.cx(Duration::from_secs(1), TASK_FRAME) {
        Ok(cx) => cx,
        Err(error) => panic!("simulation context failed: {error:?}"),
    };
    let Some(out) = io.out() else { panic!("simulation requires output") };
    with out = &out {
        with cx = &cx {
            assert_eq!(print("a", ()), Ok(()));
            assert_eq!(println("b", ()), Ok(()));
        }
    }
    assert_eq!(io.script(|host| host.out.as_slice() == b"ab\n"), Some(true));

    let scratch = blaze_own::Inline::<256>::new();
    let erased = blaze_own::Erased::new(&scratch);
    let handle: Alloc<'_> = erased.provide();
    with alloc = handle {
        const SPEC: FmtSpec<1> = FmtSpec::new("{}");
        assert_eq!(<(u8,)>::ARITY, 1);
        let mut text: String = format(SPEC, (7u8,))?;
        let appended = format_into(&mut text, "!", ());
        let matches = text.as_str() == "7!";
        text.drop_with(handle);
        appended?;
        assert!(matches);
    }
    Ok(())
}
