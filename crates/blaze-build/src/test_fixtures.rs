//! Test worlds supply data and override only the queries they answer.
//! Function pointers borrow the fixture so returned views cannot outlive its data.

use blaze_typeck::{
    Adt, ExprId, FmtTrait, ItemKey, LangItem, Mutbl, Name, PTy, PTys, PatId, PortableTys,
};

use crate::layout::{ClosureFacts, LayoutFacts, Missing, ReprAttrs, ValidRange};
use crate::{
    Abi, Adts, AsyncItems, BuildError, CallerSite, FmtPiece, FnSigMeta, FnTrait, Instance,
    InstanceKey, Intrinsic, NormStep, OverflowChecks, Panic, Planted, SiteGap, StaticItem,
    UbChecks, data, type_name, vtable,
};

pub(crate) struct Fixture<T = ()> {
    pub(crate) data: T,
    pub(crate) target_layout: crate::layout::TargetLayout,
    pub(crate) adt: fn(&Self, ItemKey) -> Option<Adt<'_>>,
    pub(crate) repr: fn(&Self, ItemKey) -> Result<ReprAttrs, Missing>,
    pub(crate) discriminant: fn(&Self, ItemKey, u32) -> Result<Option<i128>, Missing>,
    pub(crate) valid_range: fn(&Self, ItemKey) -> Result<ValidRange, Missing>,
    pub(crate) normalize: fn(&Self, ItemKey, Name, &[PTy], &mut PortableTys<'_>) -> Result<NormStep, BuildError>,
    pub(crate) closure: fn(&Self, ItemKey, u32) -> Option<ClosureFacts<'_>>,
    pub(crate) coroutine: fn(&Self, ItemKey, u32) -> Option<crate::CoroutineFacts<'_>>,
    pub(crate) coroutine_state: fn(&Self, ItemKey, u32, &[PTy], PTys<'_>) -> Result<Option<crate::StateShape>, Missing>,
    pub(crate) coroutine_niche: fn(&Self, ItemKey, u32, &[PTy], PTys<'_>) -> Result<Option<crate::StateNiche>, Missing>,
    pub(crate) opaque_hidden: fn(&Self, ItemKey, &[PTy], &mut PortableTys<'_>) -> Result<PTy, BuildError>,
    pub(crate) int_lit: fn(&Self, ItemKey, ExprId) -> Option<u128>,
    pub(crate) int_pat: fn(&Self, ItemKey, PatId) -> Option<u128>,
    pub(crate) float_pat: fn(&Self, ItemKey, PatId) -> Option<u128>,
    pub(crate) str_pat: fn(&Self, ItemKey, PatId) -> Option<&[u8]>,
    pub(crate) float_lit: fn(&Self, ItemKey, ExprId) -> Option<u128>,
    pub(crate) byte_str: fn(&Self, ItemKey, ExprId) -> Option<&[u8]>,
    pub(crate) lang_fn: fn(&Self, &str) -> Option<ItemKey>,
    pub(crate) type_names: fn(&Self) -> Option<&dyn type_name::TypeNames>,
    pub(crate) panic: fn(&Self) -> Panic,
    pub(crate) nounwind: fn(&Self, ItemKey) -> Option<bool>,
    pub(crate) fn_attrs: fn(&Self, ItemKey) -> blaze_lir::func::FnAttrs,
    pub(crate) overflow_checks: fn(&Self) -> OverflowChecks,
    pub(crate) ub_checks: fn(&Self) -> UbChecks,
    pub(crate) fn_trait_method: fn(&Self, FnTrait) -> Option<ItemKey>,
    pub(crate) future_poll: fn(&Self) -> Option<ItemKey>,
    pub(crate) async_items: fn(&Self) -> Option<AsyncItems>,
    pub(crate) deref_fn: fn(&Self, Mutbl) -> Option<ItemKey>,
    pub(crate) index_fn: fn(&Self, Mutbl) -> Option<ItemKey>,
    pub(crate) lang_adt: fn(&Self, LangItem) -> Option<ItemKey>,
    pub(crate) object_trait: fn(&Self, ItemKey) -> Option<vtable::ObjectTrait<'_>>,
    pub(crate) drop_impl: fn(&Self, PTy, &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError>,
    pub(crate) drop_with_impl: fn(&Self, PTy, PTy, &mut PortableTys<'_>) -> Result<Instance, BuildError>,
    pub(crate) drop_with_alloc: fn(&Self, PTy, Option<PTy>, &mut PortableTys<'_>) -> Result<bool, BuildError>,
    pub(crate) abi: fn(&Self, ItemKey) -> Option<Abi>,
    pub(crate) fn_sig_meta: fn(&Self, ItemKey) -> FnSigMeta<'_>,
    pub(crate) fn_call_sig: fn(&Self, ItemKey) -> Option<blaze_typeck::FnSig<'_>>,
    pub(crate) call_arg_binding: fn(&Self, ItemKey, ExprId) -> Option<&blaze_typeck::ArgBindingPlan>,
    pub(crate) fn_param_default: fn(&Self, ItemKey, usize) -> Option<crate::ParamDefault>,
    pub(crate) pattern_boolean: Option<ExprId>,
    pub(crate) str_lit: fn(&Self, ItemKey, ExprId) -> Option<&str>,
    pub(crate) intrinsic: fn(&Self, ItemKey) -> Option<Intrinsic>,
    pub(crate) facts: fn(&Self) -> &dyn LayoutFacts,
    pub(crate) static_item: fn(&Self, ItemKey) -> Option<StaticItem>,
    pub(crate) const_record: for<'a> fn(&'a Self, ItemKey, &[PTy]) -> Option<&'a dyn data::DataRead>,
    pub(crate) const_block_record: for<'a> fn(&'a Self, ItemKey, ExprId, &[PTy]) -> Option<&'a dyn data::DataRead>,
    pub(crate) promoted_record: for<'a> fn(&'a Self, ItemKey, ExprId, &[PTy]) -> Option<&'a dyn data::DataRead>,
    pub(crate) const_fn_instance: fn(&Self, InstanceKey, &mut PortableTys<'_>) -> Option<Instance>,
    pub(crate) format_template: fn(&Self, ItemKey, ExprId) -> Option<&[FmtPiece<'_>]>,
    pub(crate) fmt_argument_new: fn(&Self, FmtTrait) -> Option<ItemKey>,
    pub(crate) fmt_argument_adt: fn(&Self) -> Option<ItemKey>,
    pub(crate) track_caller: fn(&Self, Instance, &mut PortableTys<'_>) -> Result<Option<bool>, BuildError>,
    pub(crate) using_params: fn(&Self, ItemKey) -> Option<&[blaze_typeck::UsingParam]>,
    pub(crate) item_track_caller: fn(&Self, ItemKey) -> Option<bool>,
    pub(crate) caller_site: fn(&Self, ItemKey, ExprId) -> Result<CallerSite<'_>, SiteGap>,
    pub(crate) caller_site_at: fn(&Self, ItemKey, u32) -> Result<CallerSite<'_>, SiteGap>,
    pub(crate) def_site: fn(&Self, ItemKey) -> Result<CallerSite<'_>, SiteGap>,
    pub(crate) location_adt: fn(&Self) -> Option<ItemKey>,
    pub(crate) planted: fn(&Self) -> Planted,
}

impl Default for Fixture<()> {
    fn default() -> Self {
        Self::new(())
    }
}

impl<T> Fixture<T> {
    pub(crate) fn new(data: T) -> Self {
        Self {
            data,
            target_layout: crate::layout::TargetLayout::new(crate::layout::PtrBytes::B8),
            adt: |_, _| None,
            repr: |_, _| Ok(ReprAttrs::RUST),
            discriminant: |_, _, _| Ok(None),
            valid_range: |_, _| Ok(ValidRange::default()),
            normalize: |_, trait_, name, _, _| Err(BuildError::Projection { trait_, name }),
            closure: |_, _, _| None,
            coroutine: |_, _, _| None,
            coroutine_state: |_, _, _, _, _| Ok(None),
            coroutine_niche: |_, _, _, _, _| Ok(None),
            opaque_hidden: |_, _, _, _| Err(BuildError::UnsupportedSig {
                what: "an `impl Trait` type in an instance (the world's `opaque_hidden` did not answer)",
            }),
            int_lit: |_, _, _| None,
            int_pat: |_, _, _| None,
            float_pat: |_, _, _| None,
            str_pat: |_, _, _| None,
            float_lit: |_, _, _| None,
            byte_str: |_, _, _| None,
            lang_fn: |_, _| None,
            type_names: |_| None,
            panic: |_| Panic::Abort,
            nounwind: |_, _| None,
            fn_attrs: |_, _| Default::default(),
            overflow_checks: |_| OverflowChecks::Off,
            ub_checks: |_| UbChecks::Off,
            fn_trait_method: |_, _| None,
            future_poll: |_| None,
            async_items: |_| None,
            deref_fn: |_, _| None,
            index_fn: |_, _| None,
            lang_adt: |_, _| None,
            object_trait: |_, _| None,
            drop_impl: |_, _, _| Ok(None),
            drop_with_impl: |_, _, _, _| Err(BuildError::NoLangFn { expr: None, name: "drop_with" }),
            drop_with_alloc: crate::default_drop_with_alloc,
            abi: |_, _| None,
            fn_sig_meta: |_, _| FnSigMeta::default(),
            fn_call_sig: |_, _| None,
            call_arg_binding: |_, _, _| None,
            fn_param_default: |_, _, _| None,
            pattern_boolean: None,
            str_lit: |_, _, _| None,
            intrinsic: |_, _| None,
            facts: |f| f,
            static_item: |_, _| None,
            const_record: |_, _, _| None,
            const_block_record: |_, _, _, _| None,
            promoted_record: |_, _, _, _| None,
            const_fn_instance: |_, _, _| None,
            format_template: |_, _, _| None,
            fmt_argument_new: |_, _| None,
            fmt_argument_adt: |_| None,
            track_caller: |_, _, _| Ok(None),
            using_params: |_, _| None,
            item_track_caller: |_, _| None,
            caller_site: |_, _, _| Err(SiteGap::Unanswered),
            caller_site_at: |f, owner, offset| Ok(CallerSite { offset, ..f.def_site(owner)? }),
            def_site: |_, _| Err(SiteGap::Unanswered),
            location_adt: |_| None,
            planted: |_| Planted::Nothing,
        }
    }

    /// Missing heads must refuse layout instead of supplying ordinary Rust defaults.
    pub(crate) fn missing(data: T) -> Self {
        Self {
            repr: |_, item| Err(Missing { item }),
            discriminant: |_, item, _| Err(Missing { item }),
            valid_range: |_, item| Err(Missing { item }),
            ..Self::new(data)
        }
    }

    /// Both query traits use the same definition, even when both are in scope.
    pub(crate) fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        (self.adt)(self, key)
    }
}

impl<T> LayoutFacts for Fixture<T> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        (self.adt)(self, key)
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        (self.repr)(self, key)
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        (self.discriminant)(self, key, variant)
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        (self.valid_range)(self, key)
    }

    fn normalize(
        &self, trait_: ItemKey, name: Name, args: &[PTy], ground: &mut PortableTys<'_>,
    ) -> Result<NormStep, BuildError> {
        (self.normalize)(self, trait_, name, args, ground)
    }

    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<ClosureFacts<'_>> {
        (self.closure)(self, owner, ordinal)
    }

    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<crate::CoroutineFacts<'_>> {
        (self.coroutine)(self, owner, ordinal)
    }

    fn coroutine_state(
        &self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: PTys<'_>,
    ) -> Result<Option<crate::StateShape>, Missing> {
        (self.coroutine_state)(self, owner, ordinal, args, ground)
    }

    fn coroutine_niche(
        &self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: PTys<'_>,
    ) -> Result<Option<crate::StateNiche>, Missing> {
        (self.coroutine_niche)(self, owner, ordinal, args, ground)
    }

    fn opaque_hidden(
        &self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>,
    ) -> Result<PTy, BuildError> {
        (self.opaque_hidden)(self, opaque, args, ground)
    }
}

impl<T> Adts for Fixture<T> {
    fn fixture_pattern_boolean(&self) -> Option<ExprId> {
        self.pattern_boolean
    }

    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        (self.adt)(self, key)
    }

    fn int_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        (self.int_lit)(self, owner, expr)
    }

    fn int_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        (self.int_pat)(self, owner, pat)
    }

    fn float_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        (self.float_pat)(self, owner, pat)
    }

    fn str_pat(&self, owner: ItemKey, pat: PatId) -> Option<&[u8]> {
        (self.str_pat)(self, owner, pat)
    }

    fn float_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        (self.float_lit)(self, owner, expr)
    }

    fn byte_str(&self, owner: ItemKey, expr: ExprId) -> Option<&[u8]> {
        (self.byte_str)(self, owner, expr)
    }

    fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        (self.lang_fn)(self, name)
    }

    fn type_names(&self) -> Option<&dyn type_name::TypeNames> {
        (self.type_names)(self)
    }

    fn panic(&self) -> Panic {
        (self.panic)(self)
    }

    fn nounwind(&self, owner: ItemKey) -> Option<bool> {
        (self.nounwind)(self, owner)
    }

    fn fn_attrs(&self, owner: ItemKey) -> blaze_lir::func::FnAttrs {
        (self.fn_attrs)(self, owner)
    }

    fn overflow_checks(&self) -> OverflowChecks {
        (self.overflow_checks)(self)
    }

    fn ub_checks(&self) -> UbChecks {
        (self.ub_checks)(self)
    }

    fn fn_trait_method(&self, which: FnTrait) -> Option<ItemKey> {
        (self.fn_trait_method)(self, which)
    }

    fn future_poll(&self) -> Option<ItemKey> {
        (self.future_poll)(self)
    }

    fn async_items(&self) -> Option<AsyncItems> {
        (self.async_items)(self)
    }

    fn deref_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        (self.deref_fn)(self, mutbl)
    }

    fn index_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        (self.index_fn)(self, mutbl)
    }

    fn lang_adt(&self, item: LangItem) -> Option<ItemKey> {
        (self.lang_adt)(self, item)
    }

    fn object_trait(&self, t: ItemKey) -> Option<vtable::ObjectTrait<'_>> {
        (self.object_trait)(self, t)
    }

    fn drop_impl(&self, ty: PTy, ground: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
        (self.drop_impl)(self, ty, ground)
    }

    fn drop_with_impl(&self, ty: PTy, context: PTy, ground: &mut PortableTys<'_>) -> Result<Instance, BuildError> {
        (self.drop_with_impl)(self, ty, context, ground)
    }

    fn drop_with_alloc(
        &self, ty: PTy, context: Option<PTy>, ground: &mut PortableTys<'_>,
    ) -> Result<bool, BuildError> {
        (self.drop_with_alloc)(self, ty, context, ground)
    }

    fn abi(&self, item: ItemKey) -> Option<Abi> {
        (self.abi)(self, item)
    }

    fn fn_sig_meta(&self, item: ItemKey) -> FnSigMeta<'_> {
        (self.fn_sig_meta)(self, item)
    }

    fn fn_call_sig(&self, item: ItemKey) -> Option<blaze_typeck::FnSig<'_>> {
        (self.fn_call_sig)(self, item)
    }

    fn call_arg_binding(&self, owner: ItemKey, call: ExprId) -> Option<&blaze_typeck::ArgBindingPlan> {
        (self.call_arg_binding)(self, owner, call)
    }

    fn fn_param_default(&self, item: ItemKey, slot: usize) -> Option<crate::ParamDefault> {
        (self.fn_param_default)(self, item, slot)
    }

    fn str_lit(&self, owner: ItemKey, expr: ExprId) -> Option<&str> {
        (self.str_lit)(self, owner, expr)
    }

    fn intrinsic(&self, item: ItemKey) -> Option<Intrinsic> {
        (self.intrinsic)(self, item)
    }

    fn facts(&self) -> &dyn LayoutFacts {
        (self.facts)(self)
    }

    fn target_layout(&self) -> crate::layout::TargetLayout {
        self.target_layout
    }

    fn static_item(&self, item: ItemKey) -> Option<StaticItem> {
        (self.static_item)(self, item)
    }

    fn const_record(&self, item: ItemKey, args: &[PTy]) -> Option<&dyn data::DataRead> {
        (self.const_record)(self, item, args)
    }

    fn const_block_record(&self, owner: ItemKey, block: ExprId, args: &[PTy]) -> Option<&dyn data::DataRead> {
        (self.const_block_record)(self, owner, block, args)
    }

    fn promoted_record(&self, owner: ItemKey, borrow: ExprId, args: &[PTy]) -> Option<&dyn data::DataRead> {
        (self.promoted_record)(self, owner, borrow, args)
    }

    fn const_fn_instance(&self, key: InstanceKey, ground: &mut PortableTys<'_>) -> Option<Instance> {
        (self.const_fn_instance)(self, key, ground)
    }

    fn format_template(&self, owner: ItemKey, expr: ExprId) -> Option<&[FmtPiece<'_>]> {
        (self.format_template)(self, owner, expr)
    }

    fn fmt_argument_new(&self, trait_: FmtTrait) -> Option<ItemKey> {
        (self.fmt_argument_new)(self, trait_)
    }

    fn fmt_argument_adt(&self) -> Option<ItemKey> {
        (self.fmt_argument_adt)(self)
    }

    fn track_caller(&self, instance: Instance, ground: &mut PortableTys<'_>) -> Result<Option<bool>, BuildError> {
        (self.track_caller)(self, instance, ground)
    }

    fn using_params(&self, item: ItemKey) -> Option<&[blaze_typeck::UsingParam]> {
        (self.using_params)(self, item)
    }

    fn item_track_caller(&self, item: ItemKey) -> Option<bool> {
        (self.item_track_caller)(self, item)
    }

    fn caller_site(&self, owner: ItemKey, expr: ExprId) -> Result<CallerSite<'_>, SiteGap> {
        (self.caller_site)(self, owner, expr)
    }

    fn caller_site_at(&self, owner: ItemKey, offset: u32) -> Result<CallerSite<'_>, SiteGap> {
        (self.caller_site_at)(self, owner, offset)
    }

    fn def_site(&self, item: ItemKey) -> Result<CallerSite<'_>, SiteGap> {
        (self.def_site)(self, item)
    }

    fn location_adt(&self) -> Option<ItemKey> {
        (self.location_adt)(self)
    }

    fn planted(&self) -> Planted {
        (self.planted)(self)
    }
}
