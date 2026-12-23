//! Applies a timeline (`harness_native_ui_timeline_api::Cue`s) at one time. The host calls [`apply`] with the frame clock's
//! time before each `progress`, so layout and draw see the cued values in the same frame. It keeps no state: the values
//! at a time depend on that time and the cues alone, so any frame can be drawn first (a still at 4.2 s, a video from 0).
//!
//! A pure-Blaze driver over `harness-native-flecs`'s recipe reflection (zero C FFI, zero unsafe code). What it gathers
//! and the errors it gives are made in the allocator the caller hands [`apply`] (a frame's scratch).
#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap, replace_linear};
use blaze_text::{Put, PutDisplay, Show, Shown, Writes};
use harness_native_flecs::MemberError;
use harness_native_flecs::prelude::*;
use harness_native_ui_node_api::{Node, narrow_f32};
use harness_native_ui_timeline_api::Cue;

/// One cue as found: the node it moves and its member, split at `dot` into the component and the path inside it.
struct Found {
    cue: u64,
    node: u64,
    /// Where the member's first `.` is (checked when the cue was found).
    dot: usize,
    c: Cue,
}

impl Found {
    /// The member as `(component, path inside it)`.
    fn parts(&self) -> Option<(&str, &str)> {
        let member = self.c.member.as_str();
        Some((member.get(..self.dot)?, member.get(self.dot.checked_add(1)?..)?))
    }
}

/// Why a cue could not be applied: the rule that refused it.
#[derive(Clone, Copy, PartialEq)]
pub enum Refused {
    /// No `Node` above it (a Cue is a child of the node it moves).
    NoNode,
    /// Its member is not `Component.member`.
    NotDotted,
    /// Its `dur` is below 0.
    NegativeDur { dur: f32 },
    /// The component's name holds a NUL byte, which flecs' C API cannot take.
    NulInName,
    /// The member's path holds a NUL byte.
    NulInPath,
    /// No component by that name in the world.
    NoComponent,
    /// The name is a tag, not a component with data.
    NoData,
    /// Reflection could not reach the member.
    NoMember,
    /// The member is not numeric or the animation value is not finite.
    NotANumber,
}

/// A cue [`apply`] refused: its entity's path, its member as written, and the rule.
pub struct CueError {
    pub cue: cap::String,
    pub member: cap::String,
    pub refused: Refused,
}

impl<'a> DropWith<Alloc<'a>> for CueError {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.cue.drop_with(alloc);
        self.member.drop_with(alloc);
    }
}

impl Show for CueError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("cue ").str(self.cue.as_str()).str(": ");
        let member = self.member.as_str();
        match self.refused {
            Refused::NoNode => _ = out.str("no Node above it to animate (a Cue is a child of the node it moves)"),
            Refused::NotDotted => _ = out.str("member ").debug(member).str(" is not `Component.member`"),
            Refused::NegativeDur { dur } => _ = out.str("dur ").float(dur).str(" is negative or non-finite"),
            Refused::NulInName => _ = out.str(member).str(": a NUL in the component's name"),
            Refused::NulInPath => _ = out.str(member).str(": a NUL in the member's path"),
            Refused::NoComponent => _ = out.str(member).str(": no component by that name"),
            Refused::NoData => _ = out.str(member).str(": not a component with data"),
            Refused::NoMember => _ = out.str(member).str(": no such member (reflection could not reach it)"),
            Refused::NotANumber => _ = out.str(member).str(": not a number or non-finite animation value"),
        }
    }
}

/// Every cue [`apply`] refused, in the order found (cues that are malformed first, then by node and member), one a line.
pub struct CueErrors<'a> {
    items: cap::Vec<CueError>,
    alloc: Alloc<'a>,
    failure: Option<AllocFailure>,
}

impl CueErrors<'_> {
    fn record(&mut self, entity: EntityView<'_>, member: &str, refused: Refused) {
        struct Path<'s, 'a> {
            text: &'s mut cap::String,
            alloc: Alloc<'a>,
            failure: Option<AllocFailure>,
        }
        impl Put for Path<'_, '_> {
            fn put_str(&mut self, text: &str) {
                if self.failure.is_none() {
                    self.failure = with alloc = self.alloc { self.text.try_push_str(text).err() };
                }
            }
        }

        let alloc = self.alloc;
        let mut cue = LinearGuard::new(cap::String::new(), |s: cap::String| s.drop_with(alloc));
        let mut path = Path { text: &mut *cue, alloc, failure: None };
        entity.path_into(&mut path);
        if let Some(error) = path.failure {
            self.failure = Some(error);
            return;
        }
        with alloc = alloc {
            let member = match cap::String::try_from_str(member) {
                Ok(text) => text,
                Err(error) => {
                    self.failure = Some(error);
                    return;
                }
            };
            let item = CueError { cue: LinearGuard::dismiss(cue), member, refused };
            if let Err(rejected) = self.items.try_push(item) {
                rejected.value.drop_with(alloc);
                self.failure = Some(rejected.why);
            }
        }
    }
}

impl Drop for CueErrors<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.items, cap::Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

impl Show for CueErrors<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        for (i, e) in self.items.iter().enumerate() {
            if i > 0 {
                out.byte(b'\n');
            }
            out.show(e);
        }
        if let Some(error) = self.failure {
            if !self.items.is_empty() {
                out.byte(b'\n');
            }
            out.str("collecting timeline cues failed: ").put_display(&error);
        }
    }
}

/// The bridge `?` into an error that still holds `Display` text needs: the text is `Show`'s.
impl core::fmt::Display for CueErrors<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&Shown(self), f)
    }
}

/// Set every cued member to its value at `time` seconds. Err names each cue that cannot be applied (no node above it, a
/// component or member that does not exist or is not a number) and the rule that refused it; nothing is skipped quietly.
/// What it gathers, and the errors, are made in `alloc`.
pub fn apply<'a>(world: WorldRef<'_>, time: f32, alloc: Alloc<'a>) -> Result<(), CueErrors<'a>> {
    let mut found = LinearGuard::new(cap::Vec::new(), |v: cap::Vec<Found>| v.drop_with(alloc));
    let mut errors = CueErrors { items: cap::Vec::new(), alloc, failure: None };
    world.new_query::<&Cue>().each_entity(|e, c| {
        if errors.failure.is_some() {
            return;
        }
        let member = c.member.as_str();
        let node = core::iter::successors(e.parent(), |p| p.parent()).find(|p| p.has(Node::id()));
        let Some(node) = node else {
            errors.record(e, member, Refused::NoNode);
            return;
        };
        let Some(dot) = member.find('.') else {
            errors.record(e, member, Refused::NotDotted);
            return;
        };
        if !(c.dur >= 0.0 && c.dur.is_finite()) {
            errors.record(e, member, Refused::NegativeDur { dur: c.dur });
            return;
        }
        if !time.is_finite() || !c.at.is_finite() || !c.from.is_finite() || !c.to.is_finite() {
            errors.record(e, member, Refused::NotANumber);
            return;
        }
        // clone: the component's value (its member a flecs string), out of the query's borrow.
        with alloc = alloc {
            if let Err(rejected) = found.try_push(Found { cue: e.id().0, node: node.id().0, dot, c: c.clone() }) {
                errors.failure = Some(rejected.why);
            }
        }
    });
    if errors.failure.is_some() {
        return Err(errors);
    }
    // Each (node, member) in turn, its cues by start, then by entity id: ids are unique, so the order is total and equal
    // starts settle the same way every run.
    found.as_mut_slice().sort_unstable_by(|a, b| {
        a.node.cmp(&b.node).then_with(|| a.parts().cmp(&b.parts())).then(a.c.at.total_cmp(&b.c.at)).then(a.cue.cmp(&b.cue))
    });
    let mut cues = found.as_slice().iter().peekable();
    while let Some(first) = cues.next() {
        let mut active = (first.c.at <= time).then_some(first);
        while let Some(next) = cues.next_if(|f| f.node == first.node && f.c.member.as_str() == first.c.member.as_str()) {
            if next.c.at <= time {
                active = Some(next);
            }
        }
        let value = match active {
            Some(f) => {
                let k = if f.c.dur <= 0.0 { 1.0 } else { f.c.ease.at((time - f.c.at) / f.c.dur) };
                // Opposite finite endpoints can overflow an f32 subtraction.
                // Weight both endpoints so k == 1 lands exactly on the target.
                let k = f64::from(k);
                narrow_f32(f64::from(f.c.from) * (1.0 - k) + f64::from(f.c.to) * k)
            }
            None => first.c.from,
        };
        let result = first.parts().ok_or(Refused::NotDotted)
            .and_then(|(component, path)| set(world, first.node, component, path, value));
        if let Err(refused) = result {
            errors.record(world.entity_from_id(first.cue), first.c.member.as_str(), refused);
            if errors.failure.is_some() {
                return Err(errors);
            }
        }
    }
    if errors.items.is_empty() { Ok(()) } else { Err(errors) }
}

/// Write `value` into member `path` of `component` on `node` via pure-Blaze recipe reflection.
fn set(world: WorldRef<'_>, node: u64, component: &str, path: &str, value: f32) -> Result<(), Refused> {
    if !value.is_finite() {
        return Err(Refused::NotANumber);
    }
    world.set_numeric_member(node, component, path, value).map_err(|e| match e {
        MemberError::NulInName => Refused::NulInName,
        MemberError::NulInPath => Refused::NulInPath,
        MemberError::NoComponent => Refused::NoComponent,
        MemberError::NoData => Refused::NoData,
        MemberError::NoMember => Refused::NoMember,
        MemberError::NotANumber => Refused::NotANumber,
    })
}
