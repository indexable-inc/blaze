//! Edition preludes. The compiler selects [`blaze_2026_11`] for existing programs.
//! [`v2026_11`] provides the capability-based collections and formatting functions.

/// Import `bstd::prelude::blaze_2027::*` for borrowed collection methods.
pub mod blaze_2027 {
    pub use super::blaze_2026_11::*;
    pub use crate::iter::Items;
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
    pub use crate::boxed::Box;
    pub use crate::mem::{Frame, Heap, format_in};

    pub use crate::{
        cx::Cx,
        entry::Error,
        fmt::{FmtArgs, FmtSpec, format, format_into},
        mem::Alloc,
        memo::Memo,
        reflect::{Enum, EnumMeta, FromLowercaseStr, FromSnakeStr, FromVariantStr, UnitEnum},
        safety::{RelPath, ScopeGuard, Secret, Url},
    };

    // Entry grants are available without an explicit import (D104).
    pub use crate::{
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
        locale::Locale,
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
    pub use crate::requests::Http;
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

    pub use crate::clock::Clock;
    pub use crate::cx::Cx;
    pub use crate::env::{Env, EnvVar};
    pub use crate::fmt::{FmtArgs, FmtSpec, format, format_into};
    pub use crate::fs::Fs;
    pub use crate::mem::Alloc;
    pub use crate::memo::Memo;
    pub use crate::net::Net;
    pub use crate::{out::Out, fmt::{print, println}};
    pub use crate::rng::Rng;
    pub use crate::safety::{RelPath, ScopeGuard, Secret, Url};
}

#[cfg(test)]
#[test]
fn canonical_prelude() -> Result<(), crate::fmt::FmtError> {
    use crate::prelude::v2026_11::{
        Alloc, AllocFailure, BitCol, Box, Buckets, Clock, Cx, DropWith, Env, EnvVar, FmtArgs,
        FmtSpec, Fs, Lists, Map, Memo, Net, OrderMap, OrderSet, Out, Provide, RelPath, Rng,
        ScopeGuard, Secret, Set, Soa, String, Url, Vec, format, format_into, print, println,
    };
    use crate::io::Io;
    use crate::mem::TASK_FRAME;
    use core::marker::PhantomData;
    use core::time::Duration;

    // Type identity catches an accidental switch to a stored-allocator collection.
    let _: PhantomData<(
        BitCol, Box<u8>, Buckets<u8, 2>, Lists<u8>, Soa<(u64, u32)>, String, Vec<u8>,
        Map<u8, u8>, OrderMap<u8, u8>, OrderSet<u8>, Set<u8>,
    )> = PhantomData::<(
        crate::cap::BitCol, crate::cap::Box<u8>, crate::cap::Buckets<u8, 2>, crate::cap::Lists<u8>,
        crate::cap::Soa<(u64, u32)>, crate::cap::String, crate::cap::Vec<u8>, crate::cap::Map<u8, u8>,
        crate::cap::OrderMap<u8, u8>, crate::cap::OrderSet<u8>, crate::cap::Set<u8>,
    )>;
    let _capabilities = PhantomData::<(Clock, Cx, Env, Fs, Net, Out, Rng)>;
    let _safety = PhantomData::<(
        Secret<8>, EnvVar<'static>, ScopeGuard<(), fn(())>,
        AllocFailure,
    )>;
    let _: PhantomData<(RelPath<'static>, Url<'static>, Memo<u8, u8>)> = PhantomData::<(
        crate::safety::RelPath<'static>, crate::safety::Url<'static>, crate::memo::Memo<u8, u8>,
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
    let erased = crate::cap::Erased::new(&scratch);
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

/// The explicit import shadows the two-argument print of the earlier prelude.
pub mod blaze_2027 {
    pub use super::blaze_2026_11::*;
    pub use crate::{Text, assert, eprint, panic, print, todo, unreachable};
}
