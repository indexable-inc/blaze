//! Ordered capability ABI metadata with no heap or standard library dependencies.

pub use blaze_typeck::UsingCap;

use blaze_typeck::FnSig;

use crate::BuildError;

const CAPACITY: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UsingCapList {
    entries: [UsingCap; CAPACITY],
    len: u8,
}

impl UsingCapList {
    pub const EMPTY: Self = Self { entries: [UsingCap::Alloc; CAPACITY], len: 0 };
    pub const CALLER_LOCATION: Self = {
        let mut caps = Self::EMPTY;
        let [first, ..] = &mut caps.entries;
        *first = UsingCap::CallerLocation;
        caps.len = 1;
        caps
    };

    pub fn push(&mut self, cap: UsingCap) -> Result<(), BuildError> {
        let slot = self.entries.get_mut(usize::from(self.len)).ok_or(BuildError::UnsupportedSig {
            what: "more than 16 using capabilities",
        })?;
        *slot = cap;
        self.len += 1;
        Ok(())
    }

    pub fn as_slice(&self) -> &[UsingCap] {
        // Only push grows len, after acquiring a slot in entries.
        self.entries.split_at(usize::from(self.len)).0
    }

    pub fn contains(&self, cap: UsingCap) -> bool {
        self.as_slice().contains(&cap)
    }

    pub fn tracks_caller(&self) -> bool {
        self.contains(UsingCap::CallerLocation)
    }

    pub fn witness_count(&self) -> u32 {
        self.as_slice().iter().map(|&cap| u32::from(cap == UsingCap::Witness)).sum()
    }

    pub fn alloc_count(&self) -> u32 {
        self.as_slice().iter().map(|&cap| u32::from(cap == UsingCap::Alloc)).sum()
    }

    /// Hidden entry operands declared in the signature. Written capabilities
    /// already have ordinary AIR parameter slots, and witness slots are added
    /// when converting a body to its witness ABI.
    pub(crate) fn from_sig(sig: &FnSig<'_>) -> Self {
        if sig.tracks_caller() {
            Self::CALLER_LOCATION
        } else {
            Self::EMPTY
        }
    }

    pub fn with_caller_location(mut self) -> Result<Self, BuildError> {
        if !self.tracks_caller() {
            let first_witness = self.as_slice().iter().position(|&cap| cap == UsingCap::Witness);
            self.push(UsingCap::CallerLocation)?;
            if let Some(first) = first_witness {
                let tail = self.entries.get_mut(first..usize::from(self.len))
                    .ok_or(BuildError::Malformed { what: "a witness outside the capability list" })?;
                tail.rotate_right(1);
            }
        }
        Ok(self)
    }

    pub fn with_witnesses(mut self, count: usize) -> Result<Self, BuildError> {
        for _ in 0..count {
            self.push(UsingCap::Witness)?;
        }
        Ok(self)
    }

    /// Two bits per ground capability, low slots first. Zero terminates the list.
    pub fn encode_bits(&self) -> Option<u32> {
        let mut bits = 0;
        for (index, cap) in self.as_slice().iter().enumerate() {
            let code = match cap {
                UsingCap::Alloc => 1,
                UsingCap::CallerLocation => 2,
                UsingCap::Witness => 3,
                UsingCap::Custom(_) => return None,
            };
            bits |= code << (2 * index);
        }
        Some(bits)
    }

    pub fn from_bits(mut bits: u32) -> Option<Self> {
        let mut caps = Self::EMPTY;
        while bits != 0 {
            let cap = match bits & 3 {
                1 => UsingCap::Alloc,
                2 => UsingCap::CallerLocation,
                3 => UsingCap::Witness,
                _ => return None,
            };
            caps.push(cap).ok()?;
            bits >>= 2;
        }
        Some(caps)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UsingCapQuery {
    Known(UsingCapList),
    Unknown,
}

impl UsingCapQuery {
    pub fn tracks_caller(self) -> bool {
        matches!(self, Self::Known(caps) if caps.tracks_caller())
    }
}

#[cfg(test)]
mod tests {
    use super::{BuildError, UsingCap, UsingCapList, UsingCapQuery};
    use blaze_typeck::{Mutbl, Name, UsingParam};

    #[test]
    fn capability_names_and_ground_abi_round_trip() -> Result<(), BuildError> {
        let custom = UsingCap::Custom(Name::of("io"));
        for written in ["__caller_location", "__witness"] {
            let name = Name::of(written);
            assert_eq!(UsingCap::from_name(name), UsingCap::Custom(name));
        }
        for cap in [UsingCap::Alloc, UsingCap::CallerLocation, UsingCap::Witness, custom] {
            assert_eq!(UsingCap::from_name(cap.name()), cap);
            assert_eq!(UsingParam::from_cap(cap, Mutbl::Not, 4).cap(), cap);
        }
        let mut caps = UsingCapList::EMPTY;
        caps.push(UsingCap::Alloc)?;
        let caps = caps.with_caller_location()?.with_witnesses(2)?;
        assert_eq!(caps.alloc_count(), 1);
        assert_eq!(caps.witness_count(), 2);
        assert_eq!(caps.with_caller_location()?, caps);
        assert_eq!(
            UsingCapList::EMPTY.with_witnesses(2)?.with_caller_location()?.as_slice(),
            &[UsingCap::CallerLocation, UsingCap::Witness, UsingCap::Witness],
        );
        assert!(crate::hot_sig::FnAbiFlags::default().with_using_caps(caps).track_caller);
        assert!(UsingCapQuery::Known(caps).tracks_caller());
        assert!(!UsingCapQuery::Unknown.tracks_caller());
        assert_eq!(caps.encode_bits().and_then(UsingCapList::from_bits), Some(caps));
        assert_eq!(UsingCapList::from_bits(4), None);
        let full = UsingCapList::EMPTY.with_witnesses(16)?;
        assert_eq!(UsingCapList::from_bits(u32::MAX), Some(full));
        assert!(full.with_witnesses(1).is_err());
        let mut mixed = caps;
        mixed.push(custom)?;
        assert_eq!(mixed.encode_bits(), None);
        Ok(())
    }
}
