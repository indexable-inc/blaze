//! Comptime structural type evaluation (`comptime fn(T: Type) -> Type`) integrated with
//! `blaze-consteval`'s content-addressed [`RecordKey`] cache (Rule 21, Rule 65).
//!
//! Keys are computed from `(comptime_fn_key, arg_type_keys)` BEFORE evaluation runs so repeated
//! calls hit the memoized record table in O(1) without re-synthesizing descriptors.

use blaze_comptime::{
    ComptimeType, ComptimeTypeArena, StructDesc, SynthesizedStructKey, TypeKey, TypeSynthesisError,
    diff_fn_key, partial_fn_key, soa_columns_fn_key, synthesize_diff, synthesize_partial,
    synthesize_soa_columns,
};
use blaze_ids::Hasher;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::record::RecordKey;

/// Domain separator for [`comptime_type_record_key`].
pub const COMPTIME_TYPE_RECORD_DOMAIN: &str = "blaze-consteval comptime-type 1";

/// Computes the deterministic [`RecordKey`] for a `comptime fn(T: Type) -> Type` invocation from
/// its function key and argument type keys before evaluation runs (Rule 65).
pub fn comptime_type_record_key(fn_key: TypeKey, arg_keys: &[TypeKey]) -> RecordKey {
    let mut h = Hasher::new(COMPTIME_TYPE_RECORD_DOMAIN);
    h.update(&fn_key.0);
    h.update(&(arg_keys.len() as u64).to_le_bytes());
    for arg in arg_keys {
        h.update(&arg.0);
    }
    RecordKey(h.finish())
}

/// Deterministic output of evaluating a `comptime fn(T: Type) -> Type` call in `blaze-consteval`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ConstTypeEvalResult {
    /// Pre-evaluation [`RecordKey`] keying this comptime type call.
    pub record_key: RecordKey,
    /// Post-validation content-addressed [`SynthesizedStructKey`] covering fields and repr.
    pub struct_key: SynthesizedStructKey,
    /// Interned comptime type handle in [`ComptimeTypeEvaluator::arena`].
    pub ty: ComptimeType,
    /// Deterministic 128-bit `TypeId` fingerprint (low 16 bytes of [`SynthesizedStructKey`]).
    pub type_id_bits: u128,
    /// Number of synthesized fields.
    pub field_count: usize,
    /// `true` iff this evaluation was served directly from the [`RecordKey`] cache.
    pub cache_hit: bool,
}

/// Sans-IO, zero-stored-allocator comptime type evaluator over [`ComptimeTypeArena`] with
/// [`RecordKey`]-level memoization.
pub struct ComptimeTypeEvaluator {
    pub arena: ComptimeTypeArena,
    records: CapVec<ConstTypeEvalResult>,
    record_cache_hits: u64,
}

impl ComptimeTypeEvaluator {
    /// Creates an empty evaluator with zero allocations.
    #[inline]
    pub const fn new() -> Self {
        Self {
            arena: ComptimeTypeArena::new(),
            records: CapVec::new(),
            record_cache_hits: 0,
        }
    }

    /// Number of [`RecordKey`] memoization hits (Rule 23: directly testable).
    #[inline]
    pub const fn record_cache_hits(&self) -> u64 {
        self.record_cache_hits
    }

    /// Number of cached comptime type evaluation records stored.
    #[inline]
    pub fn record_count(&self) -> usize {
        self.records.len()
    }

    /// Looks up a previously evaluated result by its pre-computed [`RecordKey`].
    #[inline]
    pub fn get_record(&self, key: RecordKey) -> Option<ConstTypeEvalResult> {
        self.records.as_slice().iter().copied().find(|r| r.record_key == key)
    }

    /// Evaluates `Partial(target)` with pre-evaluation [`RecordKey`] caching.
    pub fn eval_partial(
        &mut self,
        target: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let arg_key = self
            .arena
            .key_of(target)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: target })?;
        let rec_key = comptime_type_record_key(partial_fn_key(), &[arg_key]);
        if let Some(mut hit) = self.get_record(rec_key) {
            self.record_cache_hits = self.record_cache_hits.saturating_add(1);
            hit.cache_hit = true;
            return Ok(hit);
        }
        let synth_ty = synthesize_partial(&mut self.arena, target)?;
        self.record_synthesized(rec_key, synth_ty)
    }

    /// Evaluates `Diff(target)` with pre-evaluation [`RecordKey`] caching.
    pub fn eval_diff(
        &mut self,
        target: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let arg_key = self
            .arena
            .key_of(target)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: target })?;
        let rec_key = comptime_type_record_key(diff_fn_key(), &[arg_key]);
        if let Some(mut hit) = self.get_record(rec_key) {
            self.record_cache_hits = self.record_cache_hits.saturating_add(1);
            hit.cache_hit = true;
            return Ok(hit);
        }
        let synth_ty = synthesize_diff(&mut self.arena, target)?;
        self.record_synthesized(rec_key, synth_ty)
    }

    /// Evaluates `SoaColumns(target)` with pre-evaluation [`RecordKey`] caching.
    pub fn eval_soa_columns(
        &mut self,
        target: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let arg_key = self
            .arena
            .key_of(target)
            .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: 0, handle: target })?;
        let rec_key = comptime_type_record_key(soa_columns_fn_key(), &[arg_key]);
        if let Some(mut hit) = self.get_record(rec_key) {
            self.record_cache_hits = self.record_cache_hits.saturating_add(1);
            hit.cache_hit = true;
            return Ok(hit);
        }
        let synth_ty = synthesize_soa_columns(&mut self.arena, target)?;
        self.record_synthesized(rec_key, synth_ty)
    }

    /// Evaluates an explicit `Type::struct_from(desc)` call directly under `(fn_key, arg_types)`.
    ///
    /// Derives the [`RecordKey`] from `(fn_key, arg_types, synth_key)` so distinct descriptors
    /// under the same `(fn_key, arg_types)` never share a record key or alias in [`Self::get_record`].
    pub fn eval_struct_from(
        &mut self,
        fn_key: TypeKey,
        arg_types: &[ComptimeType],
        desc: StructDesc<'_>,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let mut arg_keys = LinearGuard::new(
            CapVec::<TypeKey>::new(),
            move |v: CapVec<TypeKey>| with alloc = alloc { v.free() },
        );
        for (i, &arg) in arg_types.iter().enumerate() {
            let k = self
                .arena
                .key_of(arg)
                .ok_or(TypeSynthesisError::UnknownTypeHandle { field_index: i, handle: arg })?;
            arg_keys.try_push(k).map_err(|_| TypeSynthesisError::AllocFailed)?;
        }
        let hits_before = self.arena.cache_hits();
        let synth_ty = self.arena.struct_from(fn_key, arg_types, desc)?;
        let cache_hit = self.arena.cache_hits() > hits_before;

        let entry = self
            .arena
            .get_synthesized_by_ty(synth_ty)
            .ok_or(TypeSynthesisError::NotAStruct { ty: synth_ty })?;
        let mut h = Hasher::new(COMPTIME_TYPE_RECORD_DOMAIN);
        h.update(&fn_key.0);
        h.update(&(arg_keys.len() as u64).to_le_bytes());
        for arg in arg_keys.as_slice() {
            h.update(&arg.0);
        }
        h.update(&entry.key.0);

        let rec_key = RecordKey(h.finish());
        if let Some(mut hit) = self.get_record(rec_key) {
            if cache_hit {
                self.record_cache_hits = self.record_cache_hits.saturating_add(1);
            }
            hit.cache_hit = cache_hit;
            return Ok(hit);
        }
        self.record_synthesized(rec_key, synth_ty)
    }

    fn record_synthesized(
        &mut self,
        record_key: RecordKey,
        synth_ty: ComptimeType,
    ) -> Result<ConstTypeEvalResult, TypeSynthesisError> using alloc: Alloc<'_> {
        let entry = self
            .arena
            .get_synthesized_by_ty(synth_ty)
            .ok_or(TypeSynthesisError::NotAStruct { ty: synth_ty })?;
        let res = ConstTypeEvalResult {
            record_key,
            struct_key: entry.key,
            ty: synth_ty,
            type_id_bits: entry.key.type_id_u128(),
            field_count: entry.fields_len as usize,
            cache_hit: false,
        };
        if self.get_record(record_key).is_none() {
            self.records.try_push(res).map_err(|_| TypeSynthesisError::AllocFailed)?;
        }
        Ok(res)
    }
}

impl Default for ComptimeTypeEvaluator {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl DropWith<Alloc<'_>> for ComptimeTypeEvaluator {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.arena.drop_with(alloc);
        self.records.drop_with(alloc);
    }
}

#[cfg(test)]
mod tests {
    use blaze_comptime::{FieldDesc, PrimType, StructRepr};

    use super::*;

    #[test]
    fn consteval_caches_partial_and_soa_columns_by_record_key() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut eval = ComptimeTypeEvaluator::new();
            let u64_ty = eval.arena.prim(PrimType::U64).unwrap();
            let f32_ty = eval.arena.prim(PrimType::F32).unwrap();
            let user_ty = eval
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("id", u64_ty),
                        FieldDesc::pub_field("score", f32_ty),
                    ],
                )
                .unwrap();

            let first = eval.eval_partial(user_ty).unwrap();
            assert!(!first.cache_hit);
            assert_eq!(first.field_count, 2);
            assert_eq!(eval.record_cache_hits(), 0);

            // Second call hits RecordKey cache directly (Rule 23).
            let second = eval.eval_partial(user_ty).unwrap();
            assert!(second.cache_hit);
            assert_eq!(second.record_key, first.record_key);
            assert_eq!(second.struct_key, first.struct_key);
            assert_eq!(second.type_id_bits, first.type_id_bits);
            assert_eq!(eval.record_cache_hits(), 1);

            // SoaColumns(User) produces a distinct RecordKey & SynthesizedStructKey.
            let soa = eval.eval_soa_columns(user_ty).unwrap();
            assert!(!soa.cache_hit);
            assert_ne!(soa.record_key, first.record_key);
            assert_ne!(soa.struct_key, first.struct_key);
            assert_eq!(soa.field_count, 2);

            // Distinct explicit `StructDesc`s under the same `(fn_key, &[])` get distinct RecordKeys.
            let custom_fn = TypeKey::of_named("app::MakeStruct");
            let s1 = eval
                .eval_struct_from(
                    custom_fn,
                    &[],
                    StructDesc::rust(&[FieldDesc::pub_field("a", u64_ty)]),
                )
                .unwrap();
            let s2 = eval
                .eval_struct_from(
                    custom_fn,
                    &[],
                    StructDesc::rust(&[FieldDesc::pub_field("b", f32_ty)]),
                )
                .unwrap();
            assert_ne!(s1.record_key, s2.record_key);
            assert_ne!(s1.struct_key, s2.struct_key);
            assert_eq!(eval.get_record(s1.record_key), Some(s1));
            assert_eq!(eval.get_record(s2.record_key), Some(s2));

            eval.drop_with(alloc);
        }
    }
}
