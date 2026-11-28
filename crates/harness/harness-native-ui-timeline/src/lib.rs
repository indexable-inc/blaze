//! Applies a timeline (`harness_native_ui_timeline_api::Cue`s) at one time. The host calls [`apply`] with the frame clock's
//! time before each `progress`, so layout and draw see the cued values in the same frame. It keeps no state: the values
//! at a time depend on that time and the cues alone, so any frame can be drawn first (a still at 4.2 s, a video from 0).
//!
//! A driver over the flecs C API (reflection's meta cursor writes the members). What it gathers and the errors it gives are
//! made in the allocator the caller hands [`apply`] (a frame's scratch).
#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

use core::ffi::CStr;

use blaze_own::{Alloc, String, Vec};
use blaze_text::{Put, Show, Shown, Writes};
use harness_native_flecs::prelude::*;
use harness_native_ui_node_api::Node;
use harness_native_ui_timeline_api::Cue;
use hyperion_ecs::sys;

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
    fn parts(&self) -> (&str, &str) {
        let member = self.c.member.as_str();
        (&member[..self.dot], &member[self.dot + 1..])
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
    /// The member is not a number.
    NotANumber,
}

/// A cue [`apply`] refused: its entity's path, its member as written, and the rule.
pub struct CueError<'a> {
    pub cue: String<Alloc<'a>>,
    pub member: String<Alloc<'a>>,
    pub refused: Refused,
}

impl Show for CueError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("cue ").str(self.cue.as_str()).str(": ");
        let member = self.member.as_str();
        match self.refused {
            Refused::NoNode => _ = out.str("no Node above it to animate (a Cue is a child of the node it moves)"),
            Refused::NotDotted => _ = out.str("member ").debug(member).str(" is not `Component.member`"),
            Refused::NegativeDur { dur } => _ = out.str("dur ").float(dur).str(" is negative"),
            Refused::NulInName => _ = out.str(member).str(": a NUL in the component's name"),
            Refused::NulInPath => _ = out.str(member).str(": a NUL in the member's path"),
            Refused::NoComponent => _ = out.str(member).str(": no component by that name"),
            Refused::NoData => _ = out.str(member).str(": not a component with data"),
            Refused::NoMember => _ = out.str(member).str(": no such member (reflection could not reach it)"),
            Refused::NotANumber => _ = out.str(member).str(": not a number"),
        }
    }
}

/// Every cue [`apply`] refused, in the order found (cues that are malformed first, then by node and member), one a line.
pub struct CueErrors<'a>(pub Vec<CueError<'a>, Alloc<'a>>);

impl Show for CueErrors<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        for (i, e) in self.0.iter().enumerate() {
            if i > 0 {
                out.byte(b'\n');
            }
            out.show(e);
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
    let mut found: Vec<Found, Alloc<'a>> = Vec::new_in(alloc);
    let mut errors: Vec<CueError<'a>, Alloc<'a>> = Vec::new_in(alloc);
    world.new_query::<&Cue>().each_entity(|e, c| {
        let refused = |refused| CueError {
            cue: blaze_text::text_in(alloc, |o| o.show(&e.path())),
            member: String::from_str_in(c.member.as_str(), alloc),
            refused,
        };
        let node = core::iter::successors(e.parent(), |p| p.parent()).find(|p| p.has(Node::id()));
        let Some(node) = node else {
            errors.push(refused(Refused::NoNode));
            return;
        };
        let Some(dot) = c.member.as_str().find('.') else {
            errors.push(refused(Refused::NotDotted));
            return;
        };
        if c.dur < 0.0 {
            errors.push(refused(Refused::NegativeDur { dur: c.dur }));
            return;
        }
        // clone: the component's value (its member a flecs string), out of the query's borrow.
        found.push(Found { cue: *e.id(), node: *node.id(), dot, c: c.clone() });
    });
    // Each (node, member) in turn, its cues by start, then by entity id: ids are unique, so the order is total and equal
    // starts settle the same way every run.
    found.sort_unstable_by(|a, b| {
        a.node.cmp(&b.node).then_with(|| a.parts().cmp(&b.parts())).then(a.c.at.total_cmp(&b.c.at)).then(a.cue.cmp(&b.cue))
    });
    let mut i = 0;
    while i < found.len() {
        let first = &found[i];
        let end = i + found[i..].iter().take_while(|f| f.node == first.node && f.parts() == first.parts()).count();
        let cues = &found[i..end];
        let value = match cues.iter().rev().find(|f| f.c.at <= time) {
            Some(f) => {
                let k = if f.c.dur <= 0.0 { 1.0 } else { f.c.ease.at((time - f.c.at) / f.c.dur) };
                f.c.from + (f.c.to - f.c.from) * k
            }
            None => first.c.from,
        };
        let (component, path) = first.parts();
        if let Err(refused) = set(world, first.node, component, path, value, alloc) {
            errors.push(CueError {
                cue: blaze_text::text_in(alloc, |o| o.show(&world.entity_from_id(first.cue).path())),
                member: String::from_str_in(first.c.member.as_str(), alloc),
                refused,
            });
        }
        i = end;
    }
    if errors.is_empty() { Ok(()) } else { Err(CueErrors(errors)) }
}

/// `text` and a NUL after it, for flecs' C API, in `alloc`; None when `text` holds a NUL of its own.
fn c_text<'a>(text: &str, alloc: Alloc<'a>) -> Option<Vec<u8, Alloc<'a>>> {
    let mut bytes = Vec::with_capacity_in(text.len() + 1, alloc);
    bytes.extend_from_slice(text.as_bytes());
    bytes.push(0);
    CStr::from_bytes_with_nul(&bytes).is_ok().then_some(bytes)
}

/// Write `value` into member `path` of `component` on `node`, through flecs reflection, and tell flecs it changed.
fn set(world: WorldRef<'_>, node: u64, component: &str, path: &str, value: f32, alloc: Alloc<'_>) -> Result<(), Refused> {
    let w = world.raw().as_ptr();
    let name = c_text(component, alloc).ok_or(Refused::NulInName)?;
    let dotted = c_text(path, alloc).ok_or(Refused::NulInPath)?;
    // SAFETY: a live world outside progress; both byte strings end in their one NUL (checked by `c_text`) and outlive the
    // calls; the cursor points into the component's storage on `node`, which nothing else touches until ecs_modified_id
    // below.
    unsafe {
        let comp = sys::ecs_lookup(w, name.as_ptr().cast());
        if comp == 0 {
            return Err(Refused::NoComponent);
        }
        let size = sys::ecs_get_type_info(w, comp).as_ref().map_or(0, |ti| ti.size);
        if size <= 0 {
            return Err(Refused::NoData);
        }
        let ptr = sys::ecs_ensure_id(w, node, comp, size as usize);
        let mut cur = sys::ecs_meta_cursor(w, comp, ptr);
        if sys::ecs_meta_push(&mut cur) != 0 || sys::ecs_meta_dotmember(&mut cur, dotted.as_ptr().cast()) != 0 {
            return Err(Refused::NoMember);
        }
        if sys::ecs_meta_set_float(&mut cur, f64::from(value)) != 0 {
            return Err(Refused::NotANumber);
        }
        sys::ecs_modified_id(w, node, comp);
    }
    Ok(())
}
