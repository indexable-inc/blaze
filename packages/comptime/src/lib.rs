//! COMPILE-TIME CODE AS BLAZE'S OWN CODE (D175 step 1): WebAssembly is a bridge; a proc macro
//! or build script runs as native code from blaze's records, in its own confined process, and
//! reaches the world only through this protocol, answered from its grants alone
//! (packages/comptime/comptime-native.md).
//!
//! - `Grants` (`grant.rs`, feature `protocol`): everything one run may reach, with the two constructors
//!   `Grants::proc_macro` and `Grants::build_script`; roots and the read list are
//!   blaze-roots'.
//! - `Call` and `Answer` (`call.rs`, feature `protocol`): every reach of the system the wasm path serves today,
//!   typed both ways; `SysError` the real system's errors a refusal is answered with.
//! - The wire (`wire.rs`, feature `protocol`): a length-prefixed frame of deterministic CBOR, every length capped.
//! - `Host` (`host.rs`) and `Guest` (`guest.rs`, feature `protocol`): the two sans-IO machines (C5).
//! - `first_difference` (`equal.rs`, feature `protocol`): the equality harness's core, wasm against native.
//!
//! Nothing here runs a process, reads a file or reads a clock: the drivers do, and step the
//! machines with what they saw.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes, default_field_values)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

#[cfg(feature = "protocol")]
mod call;
#[cfg(feature = "protocol")]
mod equal;
#[cfg(feature = "protocol")]
mod grant;
#[cfg(feature = "protocol")]
mod guest;
#[cfg(feature = "protocol")]
mod host;
pub mod impl_for;
#[cfg(feature = "protocol")]
mod plant;
pub mod prim_lists;
pub mod types;
#[cfg(feature = "protocol")]
pub mod wire;

#[cfg(all(test, feature = "protocol"))]
mod tests;

// Protocol widths and type keys use fixed-size integers even on 32-bit hosts.
fn wide(n: u32) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

fn len64(n: usize) -> u64 {
    u64::try_from(n).unwrap_or(u64::MAX)
}

#[cfg(feature = "protocol")]
pub use call::{Answer, Call, CallKind, ClockKind, FileKind, Stream, SysError, Want, Words};
#[cfg(feature = "protocol")]
pub use equal::{Difference, Outcome, first_difference};
#[cfg(feature = "protocol")]
pub use grant::{
    BuildScriptOpts, CallKey, Clock, Deadline, EnvGrant, EnvValue, Fuel, Grants, GrantsError, OutputCaps, ProcMacroOpts, RunKind,
    Seed, Spawns,
};
#[cfg(feature = "protocol")]
pub use guest::{Guest, GuestEffect, GuestError, GuestEvent, GuestOpts, GuestState, fits};
#[cfg(feature = "protocol")]
pub use host::{
    Crash, Done, Effect, Ended, Event, EventKind, Fact, FactKind, Facts, Finding, Findings, Found, Grant, Host, HostError, HostOpts,
    HostState, Nanos, OutFile, RunOutput,
};
pub use impl_for::{
    AssocItemKind, AssocItemTemplate, ExistingAssocItem, ExpandedAssocItem, ExpandedAssocList,
    FieldInterpProp, IMPL_FOR_EXPANSION_DOMAIN, IdentSegment, ImplForError, MAX_EXPANDED_ITEMS,
    MAX_TEMPLATE_SEGMENTS, expand_impl_for, expand_impl_for_into, interpolate_and_validate_ident,
    parse_ident_template, recompute_expansion_digest,
};
#[cfg(feature = "protocol")]
pub use plant::HostPlant;
pub use types::{
    ComptimeType, ComptimeTypeArena, DocumentedFieldDesc, EnumDesc, EnumRepr, EnumVariantDesc,
    FieldDesc, FieldVis, IdentError, KeyOfFieldMeta, MAX_CYCLE_DEPTH, MAX_CYCLE_VISITS,
    MAX_GENERIC_ARGS, MAX_SYNTHESIZED_FIELDS, MAX_SYNTHESIZED_VARIANTS, PrimType,
    SYNTHESIZED_ENUM_DOMAIN, SYNTHESIZED_STRUCT_DOMAIN, SourceStructEntry, StructDesc, StructRepr,
    SynthesizedEnumEntry, SynthesizedEnumKey, SynthesizedEnumVariant, SynthesizedField,
    SynthesizedStructEntry, SynthesizedStructKey, TYPE_KEY_DOMAIN, TextSpan, Type, TypeExprKind,
    TypeKey, TypeSynthesisError, archived_fn_key, borrowed_except_fn_key, borrowed_fn_key,
    diff_fn_key, is_rust_keyword, key_of_fn_key, omit_fn_key, partial_fn_key, pick_fn_key,
    required_fn_key, soa_columns_fn_key, strip_raw_ident, synthesize_archived, synthesize_borrowed,
    synthesize_borrowed_except, synthesize_diff, synthesize_key_of, synthesize_mapped_fields,
    synthesize_omit, synthesize_partial, synthesize_pick, synthesize_required,
    synthesize_soa_columns, validate_ident, validate_lifetime,
};
#[cfg(feature = "protocol")]
pub use wire::{WireError, WireLimits};

/// The protocol's version: the guest's `Hello` names it, and the host refuses another. Every
/// change to call.rs or wire.rs is a new version.
#[cfg(feature = "protocol")]
pub const PROTOCOL: u32 = 3;
