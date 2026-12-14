//! The run wire's [`super::run::Down::Personality`]: the parent names the slot of the program's
//! `#[lang = "eh_personality"]` fn (port27/tempo-run/UNWIND.md, 3.3; piece P3).
//!
//! Sent once, after the `Declare` naming that fn and before any `Publish`.
//! Both variants contain a single slot number. For `Personality` the guest
//! thunk is callable. `RustArm64SehV1` uses that address only as a cookie.

use crate::sink::Bytes;

use super::cbor::{Reader, Writer};
use super::{WireError, variant};
use crate::Slot;

/// The variant's name in a body.
pub(super) const NAME: &str = "Personality";
pub(super) const RUST_ARM64_SEH_V1: &str = "RustArm64SehV1";

/// Write the single slot field for this dispatch ABI.
pub(super) fn write<O: Bytes>(to: &mut Writer<'_, O>, name: &'static str, slot: Slot) {
    variant(to, name, 1);
    to.text("slot");
    to.uint(u64::from(slot.0));
}

/// Reads the variant's fields, the reader just past its name.
pub(super) fn read(from: &mut Reader<'_>) -> Result<Slot, WireError> {
    from.map(1, "Personality, a map of 1")?;
    from.key("slot")?;
    Ok(Slot(from.uint32("a slot past the 32 bits a table has")?))
}

#[cfg(test)]
mod tests {
    use super::super::WireError;
    use super::super::run::Down;
    use crate::Slot;

    #[test]
    fn rust_arm64_seh_v1_never_decodes_as_an_ordinary_personality() {
        let mut out = std::vec::Vec::new();
        let message = Down::RustArm64SehV1 { slot: Slot(300) };
        message.encode(7, &mut out).expect("SEH v1 encodes");
        let (item, took) = super::super::split(&out).expect("frame").expect("whole frame");
        assert_eq!(took, out.len());
        assert_eq!(Down::decode(item), Ok((7, message)));
        for cut in 0..item.len() {
            assert!(Down::decode(&item[..cut]).is_err());
        }
        let mut unknown = item.to_vec();
        let at = unknown.windows(super::RUST_ARM64_SEH_V1.len())
            .position(|w| w == super::RUST_ARM64_SEH_V1.as_bytes()).expect("ABI tag");
        unknown[at + super::RUST_ARM64_SEH_V1.len() - 1] = b'2';
        assert!(matches!(Down::decode(&unknown), Err(WireError::Variant { .. })));
    }

    /// The message the parent sends once per run reads back as written, from its own frame (the
    /// envelope's four-byte length stripped by `split`); a frame cut anywhere is refused, never
    /// read as another message; and a `Personality` whose map holds a second key is refused at
    /// the map's head. Prints "run wire: Personality round-trips; every cut and a two-key body
    /// refused".
    #[test]
    fn personality_round_trips_and_a_cut_is_refused() {
        let mut out = std::vec::Vec::new();
        Down::Personality { slot: Slot(300) }.encode(9, &mut out).expect("Personality encodes");
        let (item, took) = super::super::split(&out).expect("a frame").expect("a whole frame");
        assert_eq!(took, out.len(), "one frame");
        let (id, down) = Down::decode(item).expect("Personality decodes");
        assert_eq!(id, 9);
        assert_eq!(down, Down::Personality { slot: Slot(300) });
        for cut in 0..item.len() {
            assert!(Down::decode(&item[..cut]).is_err(), "a Personality cut to {cut} bytes was read");
        }

        // The same envelope with a body `{"Personality": {"slot": 1, "tier": 0}}`: a second key
        // the schema does not have.
        let mut bad: std::vec::Vec<u8> = std::vec::Vec::new();
        {
            let mut to = super::super::cbor::Writer::new(&mut bad);
            to.map(3);
            to.text("id");
            to.uint(1);
            to.text("run");
            to.uint(u64::from(super::super::run::RUN_SCHEMA));
            to.text("body");
            super::super::variant(&mut to, super::NAME, 2);
            to.text("slot");
            to.uint(1);
            to.text("tier");
            to.uint(0);
        }
        assert!(
            matches!(Down::decode(&bad), Err(WireError::Type { want: "Personality, a map of 1", .. })),
            "a two-key Personality was not refused at its map's head: {:?}",
            Down::decode(&bad)
        );
        println!("run wire: Personality round-trips; every cut and a two-key body refused");
    }
}
