//! Offline coroutine instances. Stage 1 keeps checked bodies, ground types and
//! code in one walk. Split on the first layout demand and use that same split
//! for every poll, resume and drop reference, including vtable entries.

use blaze_build::{BuiltCoroutine, CoroutineOf, build_coroutine, coroutine_of};

use super::{
    Buffer, Alloc, BodyBuildAdts, BootstrapError, BootstrapWorld, BuildError, Built, Codes,
    FixedState, Instance, ItemKey, LangItem, LayoutMissing, Layouts, MAX_INSTANCE_RECURSION,
    Map, MapOpts, PTy, PTys, PortableTys, Subst, WorldLayoutFacts, fmt_msg, pre_evaluate_body_consts,
};

#[derive(PartialEq, Eq)]
pub(super) struct Request<'a> {
    owner: ItemKey,
    ordinal: u32,
    args: Buffer<'a, PTy>,
}

impl<'a> Request<'a> {
    pub(super) fn new(owner: ItemKey, ordinal: u32, args: &[PTy], alloc: Alloc<'a>) -> Self {
        let mut owned = Buffer::with_capacity_in(args.len(), alloc);
        owned.extend_from_slice(args);
        Self { owner, ordinal, args: owned }
    }
}

impl<'w, 'n, 's> WorldLayoutFacts<'w, 'n, 's> {
    pub(super) fn new(world: &'w BootstrapWorld<'w, 'n>, scratch: Alloc<'s>) -> Self {
        Self {
            world, scratch, pending: core::cell::Cell::new(None),
            failed_unit: core::cell::Cell::new(None), body_root: None,
        }
    }

    // LayoutMissing carries only an item. Keep the ordinal and substitution
    // scoped to this build so its driver can satisfy precisely the missing row.
    pub(super) fn split(&self, owner: ItemKey, ordinal: u32, args: &[PTy])
        -> Result<&BuiltCoroutine<Alloc<'n>>, LayoutMissing>
    {
        let split = self.world.checked_bodies.get(&owner)
            .and_then(|e| e.coroutines.get(&ordinal))
            .and_then(|row| row.instances.get(args));
        split.ok_or_else(|| {
            // The request's arguments become the cached split's key.
            if self.world.frozen_heads.is_none() {
                self.pending.set(Some(Request::new(owner, ordinal, args, self.world.alloc)));
            }
            LayoutMissing { item: owner }
        })
    }
}

impl<'n> BootstrapWorld<'_, 'n> {
    /// A nested await can itself need a split. Complete those dependencies
    /// first, rejecting a by-value cycle instead of recursing on the host stack.
    pub(super) fn ensure_split(
        &mut self,
        root: Request<'n>,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
    ) -> Result<(), BootstrapError<'n>> {
        let alloc = self.alloc;
        let mut stack = Buffer::new_in(alloc);
        let mut arena = blaze_own::HeapArena::new();
        stack.push(root);
        while let Some(request) = stack.pop() {
            let Request { owner, ordinal, ref args } = request;
            self.ensure_body_checked(owner, ground, layouts, codes)?;
            let row = self.checked_bodies.get(&owner).and_then(|entry| entry.coroutines.get(&ordinal))
                .ok_or_else(|| BootstrapError::Build(fmt_msg(
                    format_args!("no coroutine #{ordinal} in {owner:?}"), alloc,
                )))?;
            if row.instances.get(args.as_slice()).is_some() {
                continue;
            }
            arena.reset();
            let scratch = arena.alloc();
            let mut pre_eval = Map::new(MapOpts { hasher: FixedState, alloc: scratch, capacity: None });
            pre_evaluate_body_consts(
                self, owner, args, ground, layouts, codes, &mut pre_eval, alloc, scratch,
            )?;
            let entry = self.checked_bodies.get(&owner).ok_or_else(|| BootstrapError::Build(fmt_msg(
                format_args!("missing checked coroutine owner {owner:?}"), alloc,
            )))?;
            let zir = entry.zir.view();
            let adts = BodyBuildAdts::new(self, owner, Some(&zir), &pre_eval, arena.bump());
            let mut subst = Subst { args, ground, scratch };
            // No persisted layout contract in the offline build. Stage B assigns
            // slots from liveness and returns the physical state with its code.
            let result = build_coroutine(
                &entry.body_view(), &entry.checked, ordinal, &mut subst, &adts, None, scratch,
            );
            if result.is_err() {
                if let Some(child) = adts.facts.pending.take() {
                    if child == request || stack.contains(&child) || stack.len() >= MAX_INSTANCE_RECURSION {
                        return Err(BootstrapError::Build(fmt_msg(
                            format_args!("recursive coroutine state at {:?} #{}", child.owner, child.ordinal), alloc,
                        )));
                    }
                    stack.push(request);
                    stack.push(child);
                    continue;
                }
            }
            if let Err(BuildError::OpaqueOwnerUnchecked { owner: other, .. }
                | BuildError::CoroutineOwnerUnchecked { owner: other, .. }) = &result {
                if self.checked_bodies.get(other).is_none()
                    && self.fn_sigs.get(other).map_or(false, |sig| sig.has_body) {
                    self.ensure_body_checked(*other, ground, layouts, codes)?;
                    stack.push(request);
                    continue;
                }
            }
            let split = result.map_err(|err| {
                let name = self.items.get(&owner).and_then(|i| i.name).unwrap_or("<anonymous>");
                BootstrapError::Build(fmt_msg(
                    format_args!("AIR/LIR coroutine #{ordinal} in `{name}`: {err:?}"), alloc,
                ))
            })?;
            let row = self.checked_bodies.get_mut(&owner).and_then(|entry| entry.coroutines.get_mut(&ordinal))
                .ok_or_else(|| BootstrapError::Build(fmt_msg(
                    format_args!("missing coroutine #{ordinal} in {owner:?} after lowering"), alloc,
                )))?;
            row.instances.insert(request.args, BuiltCoroutine {
                state: split.state, niche: split.niche,
                poll: split.poll.copy_in(alloc), resume: split.resume.copy_in(alloc), drop: split.drop.copy_in(alloc),
            });
        }
        Ok(())
    }
}

pub(super) enum Part { Poll, Resume, Drop }

impl Part {
    pub(super) fn body<'s>(self, split: &BuiltCoroutine<Alloc<'_>>, scratch: Alloc<'s>)
        -> (&'static str, Built<Alloc<'s>>)
    {
        match self {
            Self::Poll => ("Future::poll", split.poll.copy_in(scratch)),
            Self::Resume => ("coroutine resume", split.resume.copy_in(scratch)),
            Self::Drop => ("coroutine drop", split.drop.copy_in(scratch)),
        }
    }
}

pub(super) fn part(world: &BootstrapWorld<'_, '_>, instance: Instance, ground: PTys<'_>)
    -> Option<(CoroutineOf, Part)>
{
    let &[ty] = ground.list(instance.args).ok()? else { return None };
    let co = coroutine_of(ground, ty)?;
    let part = if world.lang_item_raw(LangItem::FuturePoll) == Some(instance.item) {
        Part::Poll
    } else if world.langs_by_name.get("coroutine_resume") == Some(&instance.item) {
        Part::Resume
    } else if world.langs_by_name.get("drop_in_place") == Some(&instance.item) {
        Part::Drop
    } else {
        return None;
    };
    Some((co, part))
}
