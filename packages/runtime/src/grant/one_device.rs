//! Device grants narrowed to one device: `main` takes [`AudioOut`], [`AudioIn`], [`Camera`],
//! [`Bluetooth`], [`Usb`] or [`Serial`], and its grant is either the capability whole
//! (`--grant mic=whole`) or one device of it (`--grant mic=device:<name>`, the spec's
//! `{"whole": {"capability": "audio_in", "device": "<name>"}}`). A device grant is the
//! capability's own `only(device)` applied before `main` runs, so it never widens and `main`
//! cannot reach another device: a call naming one is refused with `NotAllowed`.
//!
//! Each kind is its root capability's name in [`crate::io::Offers`]: playing is `audio` (the
//! flag that means playing; [`crate::audio::Audio`], which can also ask for input, is `audio`
//! too, and takes only the whole grant), recording is `audio_in`, a host's own entry because a
//! microphone is as sensitive as the file system.
//!
//! **Which device capabilities have a narrower half.**
//!
//! | Type          | Grant kind   | Narrower by the grant | The type's own narrowing          |
//! |---------------|--------------|-----------------------|-----------------------------------|
//! | `AudioOut`    | `audio`      | one device            | `only(&DeviceName)`               |
//! | `AudioIn`     | `audio_in`   | one device            | `only(&DeviceName)`               |
//! | `Camera`      | `camera`     | one device            | `only(&DeviceName)`               |
//! | `Bluetooth`   | `bluetooth`  | one device            | `only`, and `only_service`        |
//! | `Usb`         | `usb`        | one device            | `only(&DeviceName)`               |
//! | `Serial`      | `serial`     | one device            | `only(&DeviceName)`               |
//! | `Screen`      | `screen`     | whole only            | `only(&Target)`, a display/window |
//! | `Location`    | `location`   | whole only            | `coarser(Precision)`              |
//! | `Clipboard`   | `clipboard`  | whole only            | `read_only()`, `write_only()`     |
//! | `Notify`      | `notify`     | whole only            | none: it only posts               |
//! | `Gpu`         | `gpu`        | whole only            | none yet (gpu.rs, a placeholder)  |
//!
//! The four "whole only" rows narrow by something that is not a device name; each wants its own
//! scope spelling (`clipboard:read`, `location:city`, a display) before a grant can say it.
//! Until then `main` narrows them itself, after the start, with the type's own method.
//!
//! **Simulation only.** A real machine offers none of these yet ([`crate::io::Offers::NATIVE`]
//! has no sound or device flag: blaze-core has no effect for them; the `Gpu` is the native
//! macOS world's only), so on one a program that asks for one is refused before `main`, by the
//! capability's name: "this host offers no `audio_in`". The simulation offers each.

use super::{Grant, Granting, Kind, Want};
use blaze_name::DeviceName;
use crate::{
    audio::{AudioIn, AudioOut},
    device::{Bluetooth, Camera, Serial, Usb},
    spec::Scope,
};

/// The root capabilities a grant may narrow to one device, by their names in
/// [`crate::io::Offers::NAMES`]. The spec's reader and `--grant`'s refuse a device for any other.
pub const ONE_DEVICE: [&str; 6] = ["audio", "audio_in", "camera", "bluetooth", "usb", "serial"];

/// The whole capabilities a world has or lacks by its machine, not by a host's offer, so they
/// are not [`crate::io::Offers`] flags (whose accessor is `Some` exactly when the flag is set):
/// a `Gpu` is had on a native macOS world and nowhere else yet ([`crate::io::Io::gpu`]); a
/// `Hermetic` ([`crate::procs::hermetic::Hermetic`], D177) wherever the host's spawner is, made
/// from it and the clock, and narrower than either: it starts only confined children.
pub const BY_MACHINE: [&str; 2] = ["gpu", "hermetic"];

/// Whether `name` is a capability a whole grant may name: an [`crate::io::Offers::NAMES`] name
/// or one of [`BY_MACHINE`]. The spec's reader asks it.
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub fn is_whole_capability(name: &str) -> bool {
    crate::io::Offers::NAMES.contains(&name) || BY_MACHINE.contains(&name)
}

/// Whether `capability` (an [`crate::io::Offers::NAMES`] name) is narrowed to one device by a
/// grant: one of [`ONE_DEVICE`].
#[blaze::pure]
#[blaze::nopanic]
#[blaze::noalloc]
#[blaze::nonblocking]
pub const fn narrows_to_device(capability: &str) -> bool {
    let mut rest: &[&str] = &ONE_DEVICE;
    while let Some((&entry, tail)) = rest.split_first() {
        if super::same(entry, capability) {
            return true;
        }
        rest = tail;
    }
    false
}

/// A grant without a device gives the capability whole. Apply any explicit
/// device selection even on ordinary starts (including attribute defaults).
fn grant_one<T: Grant>(
    from: &Granting<'_>,
    whole: impl FnOnce(&crate::io::Io) -> Result<T, crate::io::Missing>,
    only: impl FnOnce(&T, &DeviceName) -> T,
) -> Result<T, Want> {
    if from.started() == super::Started::Ordinary && from.granted().is_none() {
        return whole(from.process()).map_err(Want::NotOffered);
    }
    let (scope, io) = from.scope("whole")?;
    let Scope::Whole { capability, device } = scope else { return Err(Want::WrongKind { given: scope.kind_name() }) };
    if !matches!(T::KIND, Kind::Whole(name) if capability.as_str() == name) {
        return Err(Want::WrongKind { given: scope.kind_name() });
    }
    let cap = whole(io).map_err(Want::NotOffered)?;
    let Some(device) = device else { return Ok(cap) };
    let device = DeviceName::new(device.as_str()).map_err(|why| from.failed(&why))?;
    Ok(only(&cap, &device))
}

impl Grant for AudioOut {
    const KIND: Kind = Kind::Whole("audio");

    fn grant(from: &Granting<'_>) -> Result<Self, Want> {
        grant_one(from, |io| io.need_audio().map(|audio| audio.out()), Self::only)
    }
}

impl Grant for AudioIn {
    const KIND: Kind = Kind::Whole("audio_in");

    fn grant(from: &Granting<'_>) -> Result<Self, Want> {
        grant_one(from, |io| io.need_audio().and_then(|audio| audio.need_input()), Self::only)
    }
}

impl Grant for Camera {
    const KIND: Kind = Kind::Whole("camera");

    fn grant(from: &Granting<'_>) -> Result<Self, Want> {
        grant_one(from, crate::io::Io::need_camera, Self::only)
    }
}

impl Grant for Bluetooth {
    const KIND: Kind = Kind::Whole("bluetooth");

    fn grant(from: &Granting<'_>) -> Result<Self, Want> {
        grant_one(from, crate::io::Io::need_bluetooth, Self::only)
    }
}

impl Grant for Usb {
    const KIND: Kind = Kind::Whole("usb");

    fn grant(from: &Granting<'_>) -> Result<Self, Want> {
        grant_one(from, crate::io::Io::need_usb, Self::only)
    }
}

impl Grant for Serial {
    const KIND: Kind = Kind::Whole("serial");

    fn grant(from: &Granting<'_>) -> Result<Self, Want> {
        grant_one(from, crate::io::Io::need_serial, Self::only)
    }
}

#[cfg(test)]
mod tests;
