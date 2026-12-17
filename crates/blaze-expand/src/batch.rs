//! Indexed execution of independent, prepared macro calls.

#![blaze::sans_io]

use blaze_own::Alloc;
use blaze_own::cap::Vec;

use crate::guarded::{GuardedVec, guard};
use crate::{Call, ExpandCx, ExpandError, Expanded, Prepared, expand_prepared};

/// Evaluate each index exactly once and append its result in index order.
///
/// Like the scope driver's map, this interface permits allocator-bound values.
/// A driver may use threads only when it can establish that the specific work,
/// its allocators, and the transfer of its results are safe across workers.
pub trait BatchPar {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut Vec<T>) using alloc: Alloc<'_>;
}

pub struct SerialPar;

impl BatchPar for SerialPar {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut Vec<T>) using alloc: Alloc<'_> {
        out.extend_from_iter((0..n).map(f));
    }
}

pub struct BatchCall<'c> {
    pub prepared: &'c Prepared<'c>,
    pub call: &'c Call<'c>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchPlant {
    None,
    ReverseOutput,
}

/// Ordered expansion results.
pub type BatchResults<'a> = GuardedVec<'a, Result<Expanded<'a>, ExpandError>>;

pub fn expand_batch_prepared<'a, C: ExpandCx + Sync, P: BatchPar, A: Fn(usize) -> Alloc<'a> + Sync>(
    calls: &[BatchCall<'_>],
    cx: &C,
    par: &P,
    item_alloc: A,
) -> BatchResults<'a> using alloc: Alloc<'a> {
    expand_batch_prepared_with_plant(calls, cx, par, item_alloc, BatchPlant::None)
}

pub fn expand_batch_prepared_with_plant<'a, C: ExpandCx + Sync, P: BatchPar, A: Fn(usize) -> Alloc<'a> + Sync>(
    calls: &[BatchCall<'_>],
    cx: &C,
    par: &P,
    item_alloc: A,
    plant: BatchPlant,
) -> BatchResults<'a> using alloc: Alloc<'a> {
    let mut out = guard(Vec::<Result<Expanded<'a>, ExpandError>>::with_capacity(calls.len().min(4096)), alloc);
    par.map(calls.len(), |index| {
        let call = calls.get(index).ok_or(crate::StreamError::TooLarge { table: crate::error::Table::Tokens })?;
        expand_prepared(call.prepared, call.call, cx, item_alloc(index))
    }, &mut out.0);
    if plant == BatchPlant::ReverseOutput {
        out.0.reverse();
    }
    GuardedVec::new(out)
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, BatchCall, BatchPar, BatchPlant, Call, ExpandCx, Expanded, SerialPar, Vec,
        expand_batch_prepared, expand_batch_prepared_with_plant, guard,
    };
    use crate::{
        BuiltinDerive, BuiltinFn, CallSite, DefAt, DefSite, Edition, Export,
        HostError, IncludeAs, Included, ItemAttrs, LocalInner, MacroDefinition, Place, PlaceOf,
        ProcCall, Produced, TokenStream, lex, lex_inside, prepare,
    };
    use blaze_id::{ContentId, CrateItemKey};
    use blaze_sim::{Config, Tape, Verdict, check, search};

    struct Cx;

    impl ExpandCx for Cx {
        fn env(&self, _: &str) -> Result<Option<&str>, HostError> { Ok(None) }
        fn cfg(&self, _: &TokenStream<'_>) -> Result<bool, HostError> { Ok(false) }
        fn include(&self, _: &str, _: IncludeAs) -> Result<Included<'_>, HostError> { Ok(Included::Missing) }
        fn place(&self, _: PlaceOf) -> Result<Place<'_>, HostError> { Ok(Place::Number(1)) }
        fn run_proc_macro<'a>(&self, _: &MacroDefinition<'_>, _: ProcCall<'_>, _: Alloc<'a>) -> Result<Produced<'a>, HostError> {
            panic!("the fixture has no proc macros")
        }
    }

    struct Shuffled<'a>(&'a Tape);

    impl BatchPar for Shuffled<'_> {
        fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut Vec<T>) using alloc: Alloc<'_> {
            let mut order = guard(Vec::<usize>::with_capacity(n), alloc);
            order.0.extend_from_iter(0..n);
            let mut slots = guard(Vec::<Option<T>>::with_capacity(n), alloc);
            slots.0.extend_from_iter((0..n).map(|_| None));
            for remaining in (1..=n).rev() {
                let bound = crate::ok(u64::try_from(remaining));
                let selected = crate::ok(usize::try_from(self.0.below(bound, "next worker index")));
                order.0.swap(selected, remaining - 1);
                let index = order.0[remaining - 1];
                slots.0[index] = Some(f(index));
            }
            for slot in slots.0.iter_mut() {
                out.push(crate::some(blaze_own::take_option(slot)));
            }
        }
    }

    fn agrees(par: &impl BatchPar, plant: BatchPlant) -> bool {
        let alloc = blaze_own::testing::heap().alloc();
        let edition = Edition::E2021;
        let at = DefAt {
            site: DefSite { krate: CrateItemKey(ContentId([1; 32])), module: None },
            edition,
            export: Export::Local,
            local_inner: LocalInner::No,
            transparency: None,
        };
        let source = "#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)] struct Value(u8);";
        let mut derives = crate::some(crate::ok(ItemAttrs::new(crate::ok(lex(source, edition, alloc)))
            .derives(&mut |_, _| Ok::<_, core::convert::Infallible>(false))));
        let rules = crate::ok(lex("{ ($name:ident) => { struct $name; }; }", edition, alloc));
        let rule_input = crate::ok(lex_inside("Made", edition, alloc));
        let builtin_input = crate::ok(lex_inside(r#""hello", " world""#, edition, alloc));
        let defs = [
            MacroDefinition::builtin_derive(BuiltinDerive::Debug, at, alloc),
            MacroDefinition::builtin_derive(BuiltinDerive::Clone, at, alloc),
            MacroDefinition::builtin_derive(BuiltinDerive::Copy, at, alloc),
            MacroDefinition::builtin_derive(BuiltinDerive::PartialEq, at, alloc),
            MacroDefinition::builtin_derive(BuiltinDerive::Eq, at, alloc),
            MacroDefinition::builtin_derive(BuiltinDerive::PartialOrd, at, alloc),
            MacroDefinition::builtin_derive(BuiltinDerive::Ord, at, alloc),
            MacroDefinition::builtin_derive(BuiltinDerive::Hash, at, alloc),
            MacroDefinition::builtin_derive(BuiltinDerive::Default, at, alloc),
            MacroDefinition::rules(rules, at),
            MacroDefinition::builtin_fn(BuiltinFn::Concat, at, alloc),
        ];
        let prepared: [_; 11] = core::array::from_fn(|i| crate::ok(prepare(&defs[i])));
        let sites: [CallSite; 9] = core::array::from_fn(|i| crate::ok(derives.call_site(i, edition)));
        let calls: [Call<'_>; 11] = core::array::from_fn(|i| match i {
            9 => Call::fn_like(&rule_input, CallSite::root(edition)),
            10 => Call::fn_like(&builtin_input, CallSite::root(edition)),
            _ => Call::derive(&derives.input, derives.facts(&derives.uses[i]), sites[i]),
        });
        let batch: [BatchCall<'_>; 11] = core::array::from_fn(|i| BatchCall { prepared: &prepared[i], call: &calls[i] });
        let serial = with alloc = alloc {
            expand_batch_prepared(&batch, &Cx, &SerialPar, |_| blaze_own::testing::heap().alloc())
        };
        let actual = with alloc = alloc {
            expand_batch_prepared_with_plant(&batch, &Cx, par, |_| blaze_own::testing::heap().alloc(), plant)
        };
        assert!(serial.iter().all(|result| matches!(result, Ok(Expanded::Expansion(exp))
            if !exp.tokens.is_empty() && !exp.diagnostics.iter().any(|diag| diag.is_error()))));
        actual.len() == serial.len() && serial.iter().zip(actual.iter()).all(|(expected, got)| {
            match (expected, got) {
                (Ok(Expanded::Expansion(a)), Ok(Expanded::Expansion(b))) => a == b,
                (Err(_) | Ok(Expanded::NeedsExpanded(_)), _)
                | (Ok(Expanded::Expansion(_)), Err(_) | Ok(Expanded::NeedsExpanded(_))) => false,
            }
        })
    }

    #[test]
    fn serial_batch_preserves_index_order() {
        assert!(agrees(&SerialPar, BatchPlant::None));
        assert!(!agrees(&SerialPar, BatchPlant::ReverseOutput));
    }

    #[test]
    fn shuffled_batch_matches_serial_and_the_oracle_detects_reversed_slots() {
        check(Config::cases(32), |tape| assert!(agrees(&Shuffled(tape), BatchPlant::None)));
        let verdict = search(Config::cases(32), |tape| assert!(agrees(&Shuffled(tape), BatchPlant::ReverseOutput)));
        assert!(matches!(verdict, Verdict::Failed(_)));
    }
}
