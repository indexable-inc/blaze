//! Project one set of synthesized definitions into the builder's fact queries.

use alloc::alloc::Global;
use core::fmt::Write;

use blaze_own::FixedString;
use blaze_typeck::{
    Adt, AdtKind, AliasDef, BlazeEdition, ExprId, FmtTrait, ItemKey, LangItem, Mutbl, Name,
    PNode, PTy, PTys, PatId, PortableTys, RecordSchema, comptime_types::ComptimeAlias,
};

use super::{ComptimeTypes, Entry};
use crate::layout::{ClosureFacts, LayoutFacts, Missing, ReprAttrs, ValidRange};
use crate::schema_hash::{
    AdtSchemaInfo, FieldSchemaInfo, SchemaFacts, SchemaHashError, VariantSchemaInfo,
};
use crate::{
    Abi, Adts, AsyncItems, BuildError, CallerSite, CoroutineFacts, FmtPiece, FnSigMeta, FnTrait,
    Instance, InstanceKey, Intrinsic, NormStep, OverflowChecks, Panic, SiteGap, StateNiche,
    StateShape, StaticItem, UbChecks, UsingCapQuery, WitnessBuiltin, data, type_name,
    u32_to_usize, vtable,
};

impl ComptimeTypes<'_> {
    /// Answer World::comptime_type_nominal after the world resolves its alias
    /// to a published item. The portable root may use either known identity.
    pub fn nominal_alias<'a>(
        &'a self,
        item: ItemKey,
        edition: BlazeEdition,
        ty: PTy,
        types: PTys<'a>,
    ) -> Option<ComptimeAlias<'a>> {
        let entry = self.get(item)?;
        let PNode::Adt(head, args) = types.get(ty)? else { return None };
        if args.len != 0 || !core::ptr::eq(entry, self.get(*head)?) {
            return None;
        }
        Some(ComptimeAlias {
            table: &self.nominal,
            key: entry.key,
            edition: edition.rust(),
            extensions: edition.default_extensions(),
            definition: AliasDef { generics: 0, defaults: &[], ty, types },
        })
    }
}

impl Entry {
    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        match self.kind {
            AdtKind::Struct | AdtKind::Union => Ok(None),
            AdtKind::Enum => self.discriminants.as_slice().get(u32_to_usize(variant))
                .copied().map(Some).ok_or(Missing { item: key }),
        }
    }
}

/// Layout queries for synthesized types, including those nested in ordinary types.
pub struct ComptimeLayoutFacts<'a, F: LayoutFacts + ?Sized> {
    inner: &'a F,
    types: &'a ComptimeTypes<'a>,
}

impl<'a, F: LayoutFacts + ?Sized> ComptimeLayoutFacts<'a, F> {
    pub fn new(inner: &'a F, types: &'a ComptimeTypes<'a>) -> Self {
        Self { inner, types }
    }
}

impl<F: LayoutFacts + ?Sized> LayoutFacts for ComptimeLayoutFacts<'_, F> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.types.adt(key).or_else(|| self.inner.adt(key))
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        match self.types.get(key) {
            Some(entry) => Ok(entry.repr),
            None => self.inner.repr(key),
        }
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        match self.types.get(key) {
            Some(entry) => entry.discriminant(key, variant),
            None => self.inner.discriminant(key, variant),
        }
    }

    fn discriminant_for_target(&self, key: ItemKey, variant: u32, ptr_bytes: u64) -> Result<Option<i128>, Missing> {
        match self.types.get(key) {
            Some(entry) => entry.discriminant(key, variant),
            None => self.inner.discriminant_for_target(key, variant, ptr_bytes),
        }
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        match self.types.get(key) {
            Some(_) => Ok(ValidRange::default()),
            None => self.inner.valid_range(key),
        }
    }

    fn normalize(
        &self,
        trait_: ItemKey,
        name: Name,
        args: &[PTy],
        ground: &mut PortableTys<'_>,
    ) -> Result<NormStep, BuildError> {
        self.inner.normalize(trait_, name, args, ground)
    }

    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<ClosureFacts<'_>> {
        self.inner.closure(owner, ordinal)
    }

    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<CoroutineFacts<'_>> {
        self.inner.coroutine(owner, ordinal)
    }

    fn coroutine_state(
        &self,
        owner: ItemKey,
        ordinal: u32,
        args: &[PTy],
        ground: PTys<'_>,
    ) -> Result<Option<StateShape>, Missing> {
        self.inner.coroutine_state(owner, ordinal, args, ground)
    }

    fn coroutine_niche(
        &self,
        owner: ItemKey,
        ordinal: u32,
        args: &[PTy],
        ground: PTys<'_>,
    ) -> Result<Option<StateNiche>, Missing> {
        self.inner.coroutine_niche(owner, ordinal, args, ground)
    }

    fn opaque_hidden(
        &self,
        opaque: ItemKey,
        args: &[PTy],
        ground: &mut PortableTys<'_>,
    ) -> Result<PTy, BuildError> {
        self.inner.opaque_hidden(opaque, args, ground)
    }
}

/// Pass this view to [`crate::build_checked_stage_b`] so body queries and layout
/// queries agree on synthesized heads. The inner world's two ADT lookups may
/// record different dependencies, so ordinary keys retain their original paths.
pub struct ComptimeAdts<'a, A: Adts + ?Sized> {
    inner: &'a A,
    facts: ComptimeLayoutFacts<'a, dyn LayoutFacts + 'a>,
}

impl<'a, A: Adts + ?Sized> ComptimeAdts<'a, A> {
    pub fn new(inner: &'a A, types: &'a ComptimeTypes<'a>) -> Self {
        Self { inner, facts: ComptimeLayoutFacts::new(inner.facts(), types) }
    }
}

impl<A: Adts + ?Sized> Adts for ComptimeAdts<'_, A> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.facts.types.adt(key).or_else(|| self.inner.adt(key))
    }

    fn facts(&self) -> &dyn LayoutFacts {
        &self.facts
    }

    fn target_layout(&self) -> crate::layout::TargetLayout {
        self.inner.target_layout()
    }

    fn symbolic_air(&self) -> bool {
        self.inner.symbolic_air()
    }

    fn opaque_of(&self, opaque: ItemKey) -> Option<(ItemKey, u32)> {
        self.inner.opaque_of(opaque)
    }

    fn int_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        self.inner.int_lit(owner, expr)
    }

    fn int_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        self.inner.int_pat(owner, pat)
    }

    fn float_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        self.inner.float_pat(owner, pat)
    }

    fn str_pat(&self, owner: ItemKey, pat: PatId) -> Option<&[u8]> {
        self.inner.str_pat(owner, pat)
    }

    fn float_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        self.inner.float_lit(owner, expr)
    }

    fn byte_str(&self, owner: ItemKey, expr: ExprId) -> Option<&[u8]> {
        self.inner.byte_str(owner, expr)
    }

    fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        self.inner.lang_fn(name)
    }

    fn type_names(&self) -> Option<&dyn type_name::TypeNames> {
        self.inner.type_names()
    }

    fn panic(&self) -> Panic {
        self.inner.panic()
    }

    fn nounwind(&self, owner: ItemKey) -> Option<bool> {
        self.inner.nounwind(owner)
    }

    fn fn_attrs(&self, owner: ItemKey) -> blaze_lir::func::FnAttrs {
        self.inner.fn_attrs(owner)
    }

    fn pure_proof(&self, owner: ItemKey) -> Option<blaze_typeck::pure_inline::PureProof> {
        self.inner.pure_proof(owner)
    }

    fn overflow_checks(&self) -> OverflowChecks {
        self.inner.overflow_checks()
    }

    fn ub_checks(&self) -> UbChecks {
        self.inner.ub_checks()
    }

    fn fn_trait_method(&self, which: FnTrait) -> Option<ItemKey> {
        self.inner.fn_trait_method(which)
    }

    fn future_poll(&self) -> Option<ItemKey> {
        self.inner.future_poll()
    }

    fn async_items(&self) -> Option<AsyncItems> {
        self.inner.async_items()
    }

    fn deref_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        self.inner.deref_fn(mutbl)
    }

    fn index_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        self.inner.index_fn(mutbl)
    }

    fn lang_adt(&self, item: LangItem) -> Option<ItemKey> {
        self.inner.lang_adt(item)
    }

    fn object_trait(&self, t: ItemKey) -> Option<vtable::ObjectTrait<'_>> {
        self.inner.object_trait(t)
    }

    fn drop_impl(
        &self,
        ty: PTy,
        ground: &mut PortableTys<'_>,
    ) -> Result<Option<ItemKey>, BuildError> {
        self.inner.drop_impl(ty, ground)
    }

    fn drop_with_impl(
        &self,
        ty: PTy,
        context: PTy,
        ground: &mut PortableTys<'_>,
    ) -> Result<Instance, BuildError> {
        self.inner.drop_with_impl(ty, context, ground)
    }

    fn drop_with_alloc(
        &self,
        ty: PTy,
        context: Option<PTy>,
        ground: &mut PortableTys<'_>,
    ) -> Result<bool, BuildError> {
        self.inner.drop_with_alloc(ty, context, ground)
    }

    fn is_bump_alloc(&self, context: PTy, ground: &PortableTys<'_>) -> bool {
        self.inner.is_bump_alloc(context, ground)
    }

    fn abi(&self, item: ItemKey) -> Option<Abi> {
        self.inner.abi(item)
    }

    fn fn_sig_meta(&self, item: ItemKey) -> FnSigMeta<'_> {
        self.inner.fn_sig_meta(item)
    }

    fn fn_call_sig(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
        self.inner.fn_call_sig(item)
    }

    fn call_arg_binding(&self, owner: ItemKey, call: ExprId) -> Option<&blaze_typeck::ArgBindingPlan> {
        self.inner.call_arg_binding(owner, call)
    }

    fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<crate::ParamDefault> {
        self.inner.fn_param_default(item, slot)
    }

    fn c_variadic(&self, item: ItemKey) -> Option<u32> {
        self.inner.c_variadic(item)
    }

    fn legacy_const_generics(&self, item: ItemKey) -> &[u32] {
        self.inner.legacy_const_generics(item)
    }

    fn str_lit(&self, owner: ItemKey, expr: ExprId) -> Option<&str> {
        self.inner.str_lit(owner, expr)
    }

    fn intrinsic(&self, item: ItemKey) -> Option<Intrinsic> {
        self.inner.intrinsic(item)
    }

    fn witness_builtin(&self, item: ItemKey) -> Option<WitnessBuiltin> {
        self.inner.witness_builtin(item)
    }

    fn static_item(&self, item: ItemKey) -> Option<StaticItem> {
        self.inner.static_item(item)
    }

    fn const_value(&self, item: ItemKey, args: &[PTy]) -> Option<&data::DataRecord<Global>> {
        self.inner.const_value(item, args)
    }

    fn const_block_value(
        &self,
        owner: ItemKey,
        block: ExprId,
        args: &[PTy],
    ) -> Option<&data::DataRecord<Global>> {
        self.inner.const_block_value(owner, block, args)
    }

    fn promoted_value(
        &self,
        owner: ItemKey,
        borrow: ExprId,
        args: &[PTy],
    ) -> Option<&data::DataRecord<Global>> {
        self.inner.promoted_value(owner, borrow, args)
    }

    fn const_record(&self, item: ItemKey, args: &[PTy]) -> Option<&dyn data::DataRead> {
        self.inner.const_record(item, args)
    }

    fn const_block_record(
        &self,
        owner: ItemKey,
        block: ExprId,
        args: &[PTy],
    ) -> Option<&dyn data::DataRead> {
        self.inner.const_block_record(owner, block, args)
    }

    fn promoted_record(
        &self,
        owner: ItemKey,
        borrow: ExprId,
        args: &[PTy],
    ) -> Option<&dyn data::DataRead> {
        self.inner.promoted_record(owner, borrow, args)
    }

    fn const_fn_instance(
        &self,
        key: InstanceKey,
        ground: &mut PortableTys<'_>,
    ) -> Option<Instance> {
        self.inner.const_fn_instance(key, ground)
    }

    fn const_vtable_ref(
        &self,
        key: vtable::VtableKey,
        ground: &mut PortableTys<'_>,
    ) -> Option<vtable::VtableRef> {
        self.inner.const_vtable_ref(key, ground)
    }

    fn format_template(&self, owner: ItemKey, expr: ExprId) -> Option<&[FmtPiece<'_>]> {
        self.inner.format_template(owner, expr)
    }

    fn fmt_argument_new(&self, trait_: FmtTrait) -> Option<ItemKey> {
        self.inner.fmt_argument_new(trait_)
    }

    fn fmt_argument_adt(&self) -> Option<ItemKey> {
        self.inner.fmt_argument_adt()
    }

    fn track_caller(
        &self,
        instance: Instance,
        ground: &mut PortableTys<'_>,
    ) -> Result<Option<bool>, BuildError> {
        self.inner.track_caller(instance, ground)
    }

    fn using_params(&self, item: ItemKey) -> Option<&[blaze_typeck::UsingParam]> {
        self.inner.using_params(item)
    }

    fn using_caps(
        &self,
        instance: Instance,
        ground: &mut PortableTys<'_>,
    ) -> Result<UsingCapQuery, BuildError> {
        self.inner.using_caps(instance, ground)
    }

    fn item_track_caller(&self, item: ItemKey) -> Option<bool> {
        self.inner.item_track_caller(item)
    }

    fn caller_site(&self, owner: ItemKey, expr: ExprId) -> Result<CallerSite<'_>, SiteGap> {
        self.inner.caller_site(owner, expr)
    }

    fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<CallerSite<'_>, SiteGap> {
        self.inner.caller_site_at(owner, offset)
    }

    fn def_site(&self, item: ItemKey) -> Result<CallerSite<'_>, SiteGap> {
        self.inner.def_site(item)
    }

    fn expr_site(&self, owner: ItemKey, expr: ExprId) -> Option<u32> {
        self.inner.expr_site(owner, expr)
    }

    fn location_adt(&self) -> Option<ItemKey> {
        self.inner.location_adt()
    }

    #[cfg(test)]
    fn planted(&self) -> crate::Planted {
        self.inner.planted()
    }
}

/// Hash synthesized types in the same ground table used to resolve their fields.
/// The nominal path includes the entire AIR digest, independent of the local
/// registration order. Physical offsets are unknown before target layout.
pub struct ComptimeSchemaFacts<'a, S: SchemaFacts + ?Sized> {
    inner: &'a S,
    types: &'a ComptimeTypes<'a>,
}

impl<'a, S: SchemaFacts + ?Sized> ComptimeSchemaFacts<'a, S> {
    pub fn new(inner: &'a S, types: &'a ComptimeTypes<'a>) -> Self {
        Self { inner, types }
    }

    fn lookup(&self, key: ItemKey, args: &[PTy]) -> Result<Option<&Entry>, SchemaHashError> {
        let entry = self.types.get(key);
        if entry.is_some() && !args.is_empty() {
            return Err(SchemaHashError::FactsFailed { what: "arguments on a ground comptime type" });
        }
        Ok(entry)
    }
}

impl<S: SchemaFacts + ?Sized> SchemaFacts for ComptimeSchemaFacts<'_, S> {
    fn adt_info(&self, adt: ItemKey, args: &[PTy]) -> Result<AdtSchemaInfo, SchemaHashError> {
        let Some(entry) = self.lookup(adt, args)? else {
            return self.inner.adt_info(adt, args);
        };
        Ok(AdtSchemaInfo {
            kind: entry.kind,
            repr: entry.repr,
            variant_count: u32::try_from(entry.variants.as_slice().len()).map_err(|_| {
                SchemaHashError::FactsFailed { what: "comptime variant count exceeds u32" }
            })?,
        })
    }

    fn item_path(&self, adt: ItemKey, out: &mut dyn FnMut(&str)) -> Result<(), SchemaHashError> {
        let Some(entry) = self.types.get(adt) else {
            return self.inner.item_path(adt, out);
        };
        let mut hex = FixedString::<64>::new();
        write!(&mut hex, "{:x}", entry.digest).map_err(|_| {
            SchemaHashError::FactsFailed { what: "formatting the comptime type digest" }
        })?;
        out("comptime::");
        out(hex.as_str());
        Ok(())
    }

    fn variant_info(
        &self,
        adt: ItemKey,
        args: &[PTy],
        variant: u32,
    ) -> Result<VariantSchemaInfo, SchemaHashError> {
        let Some(entry) = self.lookup(adt, args)? else {
            return self.inner.variant_info(adt, args, variant);
        };
        let row = entry.variants.as_slice().get(u32_to_usize(variant))
            .ok_or(SchemaHashError::FactsFailed { what: "missing comptime variant" })?;
        Ok(VariantSchemaInfo {
            name: row.name,
            ctor: row.ctor,
            discriminant: entry.discriminant(adt, variant).map_err(|_| {
                SchemaHashError::FactsFailed { what: "missing comptime discriminant" }
            })?,
            field_count: row.fields.len,
        })
    }

    fn field_info(
        &self,
        adt: ItemKey,
        args: &[PTy],
        variant: u32,
        field: u32,
    ) -> Result<FieldSchemaInfo, SchemaHashError> {
        let Some(entry) = self.lookup(adt, args)? else {
            return self.inner.field_info(adt, args, variant, field);
        };
        let row = entry.variants.as_slice().get(u32_to_usize(variant))
            .filter(|v| field < v.fields.len)
            .and_then(|v| v.fields.start.checked_add(field))
            .and_then(|i| entry.fields.as_slice().get(u32_to_usize(i)))
            .ok_or(SchemaHashError::FactsFailed { what: "missing comptime field" })?;
        Ok(FieldSchemaInfo { name: row.name, offset: None, ty: row.ty })
    }

    fn record_fields<'a>(
        &'a self,
        schema: RecordSchema,
        tys: PTys<'a>,
    ) -> Result<&'a [Name], SchemaHashError> {
        self.inner.record_fields(schema, tys)
    }

    fn eval_const_len(&self, len: PTy, tys: PTys<'_>) -> Result<u64, SchemaHashError> {
        self.inner.eval_const_len(len, tys)
    }
}
