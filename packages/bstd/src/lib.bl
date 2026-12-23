//! Compatibility re-exports while callers migrate to individual packages.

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

extern crate alloc;

pub use blaze_actors as actors;
pub use blaze_alloc_stacks as alloc_stacks;
pub use blaze_archive as archive;
pub use blaze_runtime::args;
pub use blaze_terminal::ansi;
pub use blaze_runtime::audio;
pub use blaze_autodiff as autodiff;
pub use blaze_automaton as automaton;
pub use blaze_runtime::automation;
pub use blaze_kv::blobs;
pub use blaze_block as block;
pub use blaze_vfs::block_fs;
pub use blaze_boot as boot;
#[cfg(any(test, feature = "std-bridge"))]
pub mod bridge {
    pub use blaze_own::bridge::*;
    pub use blaze_runtime::mem::scratch_frame;
}
pub use blaze_budget as budget;
pub use blaze_kv::cache;
#[cfg(feature = "cad")]
pub mod cad;
pub use blaze_cell as cell;
pub use blaze_cli_output as cli;
pub use blaze_cidr as cidr;
pub use blaze_runtime::clock;
pub use blaze_runtime::code;
pub use blaze_cookie as cookie;
pub use blaze_cpu as cpu;
pub use blaze_csv as csv;
pub use blaze_crypto as crypto;
pub use blaze_cron as cron;
pub use blaze_runtime::cx;
pub use blaze_runtime::device;
pub use blaze_diff as diff;
pub use blaze_digest as digest;
pub use blaze_runtime::disk;
pub use blaze_dns as dns;
pub use blaze_dotenv as dotenv;
pub use blaze_runtime::entry;
pub use blaze_enum_int as enum_int;
pub use blaze_runtime::env;
pub use blaze_error as error;
pub use blaze_eval as eval;
pub use blaze_reflect as reflect;
pub use blaze_flat as flat;
pub use blaze_runtime::fmt;
pub use blaze_assert as assert;
pub use assert::assert;
pub use blaze_text::{Parts, Text};
pub use out::{eprint, panic, print, todo, unreachable};
pub use blaze_frame as frame;
pub use blaze_runtime::fs;
pub use blaze_own::ghost;
pub use blaze_glob_dir as glob;
pub use blaze_runtime::gpu;
pub use blaze_graphql as graphql;
pub use blaze_hex as hex;
pub use blaze_markup::html;
pub use blaze_runtime::host;
pub use blaze_hw as hw;
#[cfg(feature = "image")]
pub use blaze_image as image;
#[cfg(feature = "git")]
pub use blaze_git_status as git;
pub use blaze_runtime::hosted;
pub use blaze_runtime::input;
pub use blaze_runtime::io;
pub use blaze_iter as iter;
pub use blaze_jwt as jwt;
pub use blaze_keyof as keyof;
pub use blaze_runtime::keys;
pub use blaze_kv as kv;
pub use blaze_runtime::net::local;
pub use blaze_locale as locale;
pub use blaze_lz4 as lz4;
pub use blaze_machine as machine;
pub use blaze_markdown as markdown;
pub use blaze_runtime::mem;
pub use blaze_memo as memo;
pub use blaze_module_region as module_region;
pub use blaze_name as name;
pub use blaze_vfs::namespace;

pub use blaze_runtime::net;
pub use blaze_runtime::network;
pub use blaze_runtime::opener;
pub use blaze_order as order;
pub use blaze_otp as otp;
pub use crate::otp::{base32, pem};
pub use blaze_runtime::out;
pub use blaze_runtime::par;



pub use blaze_own::pod;
pub use blaze_runtime::own;
pub use blaze_ownership as ownership;
pub use blaze_runtime::path;
pub use blaze_runtime::grant;
pub use blaze_runtime::spec;
pub use blaze_wire as wire;
pub use blaze_runtime::guest;
pub use blaze_runtime::hosting;
pub use blaze_runtime::layers;
pub use blaze_reflect::comptime;
pub use blaze_pattern_domain as pattern_domain;
#[cfg(feature = "batteries")]
pub use blaze_ecs as ecs;

pub use blaze_runtime::pending;
#[cfg(not(blaze_stage0_rustc))]
pub use blaze_data::pointer;
pub use blaze_runtime::power;
pub use blaze_runtime::procs;
pub use blaze_program as program;
#[cfg(feature = "net")]
pub mod quic {
    pub use blaze_http::h3::{
        ALPN, ClientConfig, Closed, ConnId, Direction, Endpoint, Error, Event, Identity, LINGER,
        MOST_HELD, MOST_VALID, PinRefused, SETTINGS_WAIT, ServerConfig, SessionId, SessionRequest,
        Settings, Step, StreamRef, Transmit, Transport, WINDOW, check_pinned, drain,
    };
}
pub use blaze_query as query;
pub use blaze_regex as regex;
pub use blaze_rate as rate;
pub use blaze_replay_trace as replay_trace;
#[cfg(feature = "requests")]
pub use blaze_runtime::requests;
pub use blaze_runtime::resolver;
pub use blaze_runtime::rng;

pub use blaze_runtime::roots;
pub use blaze_router as router;
pub use blaze_runtime::safety;
pub use blaze_secret as secret;
pub use blaze_memchr::simd;

pub use blaze_snappy as snappy;
pub use blaze_storage as storage;
pub use blaze_runtime::streams;
pub use blaze_strx as strx;
pub use blaze_sse as sse;
pub use blaze_runtime::sync;
pub use blaze_terminal::table;
pub use blaze_runtime::task;
pub use blaze_runtime::telemetry;
pub use blaze_template as template;
pub use blaze_runtime::term;
#[doc(hidden)]
pub use blaze_assert::{test_asserts, __bstd_test_assert_eq, __bstd_test_assert_ne};
#[cfg(any(test, feature = "testing"))]
#[doc(hidden)]
pub use blaze_test_kit as test_kit;
pub use blaze_time as time;
pub use blaze_runtime::trace;

#[cfg(feature = "video")]
pub use blaze_video_encoder as video;
pub use blaze_url as url;
pub use blaze_runtime::user;
pub use blaze_uuid as uuid;
pub use blaze_vfs as vfs;
pub use blaze_watch as watch;
pub use blaze_runtime::window;
pub use blaze_ws as ws;
pub use blaze_markup::xml;
pub use blaze_yaml as yaml;
pub use blaze_zip as zip;
pub use blaze_zstd as zstd;
pub use blaze_bzip2 as bzip2;
pub use blaze_runtime::workers;
pub use blaze_runtime::gathered;

pub mod bytes {
    pub use blaze_bytes::{Bytes, le};
}

pub mod text {
    #[cfg(blaze)]
    pub use alloc::string::InlineString;
    pub use blaze_bytes::{Text, text_of};
    pub use blaze_own::{FixedString, Overflow};
}

pub mod vec {
    pub use blaze_kit::InlineVec;
    pub use blaze_own::{Appender, CollectIn, FixedVec, Full, Pack, Packed, Refused, SharedSegs, Vec};
}

pub mod boxed {
    pub use blaze_own::arc::Weak as WeakArc;
    pub use blaze_own::rc::Weak as WeakRc;
    pub use blaze_own::{Arc, Box, CallOnce, Rc};
}

pub mod rows {
    pub use blaze_own::cap::{BucketWriter, Buckets, Lists, OpenRow};
    pub use blaze_own::{BucketBuilder, BucketCounts, BucketsIter};
}

pub mod soa {
    pub use blaze_own::cap::{BitCol, SmallTagCol, Soa as TupleSoa, SoaSlab};
    pub use blaze_own::soa::{CloneColumns, ColumnAt, Columns, DebugColumns};
    pub use blaze_own::{
        BindCol, BitColView, BitColViewMut, BrandedBitCol, BrandedBitColMut, BrandedCol,
        BrandedColMut, BrandedColumns, BrandedIdx, BrandedLen, BrandedOnesIter, BrandedRange,
        BrandedSoa, BrandedSoaMut, LenMismatch, LenOverflow, SoaView, SoaViewMut,
        try_with_shared_len, with_shared_len, with_soa_branded, with_soa_branded_mut,
    };
    #[cfg(blaze)]
    pub use blaze_soa_reflect::{
        for_each_reflected_field, reflect_fields, soa_column_plan, verify_soa_row_schema,
    };
    pub use blaze_soa_reflect::{
        SOA_BIT_BLOCK, Soa, SoaBitCol, SoaBitColMut, SoaBitField, SoaColumnDesc, SoaColumnPlan,
        SoaColumnStorage, SoaField, SoaFieldMeta, SoaLayout, SoaPushError, SoaRow, SoaSchema,
        plan_soa_columns,
    };
}

pub mod bits {
    pub use blaze_kit::{ChunkedBitSet, SparseSet};
}

pub mod paths {
    pub use blaze_own::paths::{BadColumns, PathColumns};
    pub use blaze_own::{DirId, PathId, PathsView};
}

pub mod map {
    pub use crate::safety::sorted_entries;
    pub use blaze_own::BTreeMap;
    pub use blaze_own::sorted::NotSorted;
    pub use blaze_core::{SharedByHash, SharedMap};
    pub use blaze_hash::{ByHash, Equivalent, HashMap, IndexMap, KeyedMap, OrderMap, hash_map::Entry};
    pub use blaze_hash::{Map, MapOpts, OrderMapOpts};
    pub use blaze_hash::SharedMapOpts;
    pub use blaze_hash::{BuildKeyHasher, FixedState, SipKey};
    #[cfg(feature = "batteries")]
    pub use blaze_hashcons::{Consed as Content, ContentMap, Mismatch, content_of};
}

pub mod set {
    pub use blaze_own::BTreeSet;
    pub use blaze_core::SharedSet;
    pub use blaze_hash::{ByHashSet, HashSet, IndexSet, KeyedSet, OrderSet};
    pub use blaze_hash::{OrderSetOpts, Set, SetOpts, SharedSetOpts};
    pub use blaze_hash::{BuildKeyHasher, FixedState, SipKey};
}

pub mod cap {
    pub use blaze_logical_table::{
        FieldProj, FieldProjMut, LensProj, LensProjMut, RowId, RowIdIter, Table, TableEntries,
        TableEntriesMut, TableFieldProfile, TableLayoutChoice, TablePushError, TableRows,
        TableRowsMut, choose_layout_from_pgo,
    };
    pub use crate::mem::{Arena, Frame, FrameArena, Heap};
    pub use blaze_soa_reflect::Soa as StructSoa;
    pub use blaze_hash::cap::{
        Entry as MapEntry, Map, OccupiedEntry as OccupiedMapEntry, OrderMap, OrderSet, Set,
        VacantEntry as VacantMapEntry,
    };
    pub use blaze_hash::{BuildKeyHasher, FixedState, SipKey};
    pub use blaze_own::cap::{
        Appender, Arc, BTreeMap, BTreeSet, BitCol, Box, BucketWriter, Buckets, ByteCursor,
        CompactString, CompactVec, FlatMap, FlatSet, Heap4, Lists, OpenRow, Packed, Rc, SharedSegs,
        SmallString, SmallTagCol, SmallVec, Soa, String, StringIdx, ThinArc, ThinArcSlice, ThinStr,
        Vec, VecDeque, VecIdx,
    };
    pub use blaze_own::{
        Alloc, AllocFailure, BucketBuilder, BucketCounts, BucketsIter, Bump, BumpAlloc, DropWith,
        Erased, LenIdx, LinearGuard, PatchSlot, Provide, ScratchBuf, ScratchFull, SharedAlloc,
        SliceWriter, replace_linear, swap_linear, take_option, with_alloc,
    };
}

pub mod arena {
    pub use blaze_own::{Arena, BucketBuilder, BucketCounts, BucketsIter};
    pub use blaze_text::{frame_text_in, text_exact_in_arena, text_in_arena};
}

pub mod brand {
    pub use blaze_own::{
        Brand, BrandedAlloc, BrandedBump, BucketBuilder, BucketCounts, BucketsIter, DropWith,
        LenIdx, LinearGuard, replace_linear, swap_linear, take_option, with_brand,
    };
}

pub mod hash {
    pub use blaze_hash::{
        Blake3Hasher, BuildKeyHasher, FixedHasher, FixedState, KeyHasher, SipHasher, SipKey,
    };
    pub use crate::order::{
        AsciiCaseInsensitiveHash, DefaultHash, HashStrategy, StrategyMap, StrategySet,
    };
}

pub mod id {
    pub use blaze_ids::{
        ContentId, Domain, Fingerprint, Hasher as ContentHasher, Idx, Interner, Sharded, index_key,
    };
    pub use blaze_kit::table::{Branded, Ix};
    pub use blaze_kit::{Id, NonMax, Table, TableMap, TableSet, id};
}

pub use blaze_newtype as newtype;

pub use blaze_pool as pool;

#[cfg(any(test, feature = "batteries"))]
pub use blaze_algebra as algebra;

pub mod sort {
    pub use blaze_radix::{
        Csr, Key, PARALLEL, Radix, SMALL, Serial, WIDE, Workers, on, pack_32, pack_64, signed_32,
        signed_64,
    };
    pub use blaze_sort::{
        LSD_FROM, RadixKey, TINY, binary_search, cmp, contains, dedup, eq, is_sorted, kernels,
        lower_bound, lsd_from, max, min, position, sort, sort_by_key_in, sort_in,
        sort_stable_by_in, sort_stable_in, sort_unstable, sort_unstable_by,
    };
    pub use crate::order::{
        AsciiCaseInsensitiveOrd, ByKeyOrd, EqStrategy, NaturalOrd, OrdStrategy, ReverseOrd,
        WeightedOrd, binary_search_with, is_sorted_with, sort_with,
    };
}

pub mod phf {
    pub use blaze_phf::{
        NAME_K, Phf, buckets, bytes_eq, hash, name_hash, name_hash_finish, name_hash_start,
        name_hash_word, slots,
    };
}

pub mod data {
    #[cfg(not(blaze_stage0_rustc))]
    pub use blaze_data::pointer;
    pub use blaze_data::{
        At, Build, Cursor, DataPlant, Decoded, Extra, FieldDesc, Fields, FromValue, FromValueLossy,
        Int, IsolatedList, ItemOutcome, Kind, LossyFields, LossyPlant, Map, Order, ReflectType, Shape,
        ShapeError, Step, Taken, ToValue, TypeReflect, TypeTag, Value, Visit, Walk, decode_list_isolated,
        decode_lossy, decode_strict, decode_versioned_str, merge_unknown_into, merge_unknown_into_planted,
        reflect, write_step,
    };
}

pub use blaze_json as json;

pub use blaze_cbor as cbor;

pub use blaze_toml as toml;

pub use blaze_tab as tab;

pub use blaze_base64 as base64;

pub use blaze_semver as semver;

pub use blaze_deflate as compress;

pub use blaze_tar as tar;

pub mod search {
    pub use blaze_memchr::{
        Memchr, blaze_int, memchr, memchr_iter, memchr2, memchr3, memmem, memrchr, memrchr2,
        memrchr3, paths,
    };

    #[cfg(feature = "batteries")]
    pub use blaze_search as engine;
}

pub mod bitflags {
    pub use blaze_bitflags::{Bits, Flags, iter, parser};
}

pub use blaze_unicode as unicode;

pub use blaze_math as math;

#[cfg(any(test, feature = "batteries"))]
pub use blaze_units as units;

pub use blaze_int as int;

#[cfg(feature = "batteries")]
pub use blaze_h2 as h2;

pub use blaze_columns as columns;

#[cfg(feature = "batteries")]
pub use blaze_arrow_ipc as arrow;

pub mod record {
    pub use blaze_format::{
        ALIGN, Aligned, FormatError, HEADER_LEN, Header, MAGIC, Part, Persist, Placed, Record,
        Rel, SCHEMA_DOMAIN, SchemaHash, Slice, Str, Writer, buffer_id, bytes_of_slice,
        header, open, open_as, open_verified, read_verified, record_at, schema, schema_of,
        to_bytes,
    };
}

pub mod report {
    pub use blaze_report::{
        Blocks, Caps, Fact, Fix, NAMED, Report, Roots, Severity, Span, Text, json, json_message,
        render, render_into, terminal,
    };
}

#[cfg(feature = "net")]
pub mod http {
    pub use blaze_h1 as h1;
    pub use blaze_http::{
        Client, Completion, Config, ConfigOpts, ConnId, Error, Event, HeaderRefused, IDLE_FOR,
        IDLE_MOST, Io, IoWhy, Kind, Method, Proxies, Proxy, ProxyError, ProxyKind, ProxyWhy,
        REDIRECTS, Range, Request, RequestId, Retries, Step, TlsError, TunnelWhy, UrlRefused, Var,
        WINDOW,
    };
}

pub use blaze_runtime::{main, test, var};

pub use blaze_prelude as prelude;


pub use crate::{
    clock::Clock,
    cx::Cx,
    env::{EnvVar, VarName},
    eval::Eval,
    fmt::{
        ByteSink, DebugVal, FmtArg, FmtArgs, FmtArity, FmtError, FmtInput, FmtSpec, FmtSpecError,
        PlaceholderKind, PrintError, dbg, format, format_into, format_to, format_to_bytes,
        println, validate_fmt,
    },
    io::{Io, Missing, Offers},
    net::HostPort,
    path::Path,
    pending::Pending,
    safety::{
        Align, CheckedLeb128, Depth, DepthExceeded, FileOffset, FiniteF32, FiniteF64, IntNarrowExt,
        KeyRuns, LenMismatch, MonotonicCounter, PublishedBool, PublishedU64, PublishedUsize,
        RelPath, RelPathError, RelSpan, SanitizedTermIter, SanitizedTermStr, ScopeGuard, Secret,
        SliceSafeExt, WireSlice, decode_sleb128, decode_uleb128, eintr_retry, encode_sleb128,
        encode_uleb128, key_runs, sanitize_term_str, sorted_entries, truncate_utf8,
    },
    task::{Scope, Task},
};
#[cfg(feature = "requests")]
pub use crate::requests::Http;
pub use crate::{
    url::{Origin, Url},
};
pub use blaze_core::wait::Deadline;
pub use blaze_runtime::Stopped;
