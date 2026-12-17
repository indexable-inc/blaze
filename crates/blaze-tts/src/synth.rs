//! Zero-weight Parallel Klatt Formant + LF Glottal-Pulse + Fricative Synthesizer.
//!
//! Runs 100% offline with 0 MB of neural weights, producing deterministic `24,000 Hz` mono `f32`
//! speech directly from [`ProsodyFrame`] sequences:
//! - Calibrated acoustic formant targets (`F1, F2, F3`, bandwidths `B1, B2, B3`, parallel gains,
//!   diphthong trajectories, nasal murmur, plosive closure + release burst, and fricative noise
//!   band) for every English [`Phoneme`].
//! - Smooth cosine coarticulation interpolation across phoneme boundaries.
//! - Differentiated LF-style glottal excitation with explicit seeded PRNG micro-aspiration
//!   (Rule 75 `nothing-ambient`).
//! - Second-order unity-peak biquad resonator bank (`F1`, `F2`, `F3`, nasal `FN`, fricative `FF`)
//!   followed by a deterministic smooth `tanh` soft limiter guaranteeing `|sample| <= 1.0` and
//!   zero NaN/Inf.

use bstd::math::{cosf, expf, sinf, sqrtf};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::CompactVec};

use crate::{
    TtsError,
    frontend::{FRAME_HOP_SAMPLES, Phoneme, ProsodyFrame, SAMPLE_RATE_HZ, UtterancePlan},
    num::{
        DeterministicRng, PI_F32, TAU_F32, f32_clamp, f32_sanitize, tanh_f32, u32_to_f32,
        usize_to_f32,
    },
};

/// Maximum output audio length in samples (~10 minutes @ 24 kHz).
pub const MAX_SYNTH_SAMPLES: usize = 24_000 * 600;

/// Acoustic formant and excitation parameters for one English [`Phoneme`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct FormantTarget {
    /// Onset formant center frequencies `(F1, F2, F3)` in Hz.
    pub f1_hz: f32,
    pub f2_hz: f32,
    pub f3_hz: f32,
    /// Offset formant frequencies for diphthongs (equal to onset for monophthongs/consonants).
    pub f1_end_hz: f32,
    pub f2_end_hz: f32,
    pub f3_end_hz: f32,
    /// Formant bandwidths `(B1, B2, B3)` in Hz.
    pub b1_hz: f32,
    pub b2_hz: f32,
    pub b3_hz: f32,
    /// Parallel formant resonator gains `(A1, A2, A3)`.
    pub a1: f32,
    pub a2: f32,
    pub a3: f32,
    /// Voicing excitation level (`0.0..=1.0`).
    pub voicing: f32,
    /// Glottal aspiration noise level (`0.0..=1.0`).
    pub aspiration: f32,
    /// Fricative / burst noise level (`0.0..=1.0`).
    pub frication: f32,
    /// Fricative noise bandpass center frequency in Hz.
    pub fric_hz: f32,
    /// Fricative noise bandpass bandwidth in Hz.
    pub fric_bw_hz: f32,
    /// Nasal murmur gain (`0.0..=1.0`, resonator fixed near `270 Hz`).
    pub nasal: f32,
    /// Fraction of phoneme duration spent in stop closure (`0.0` for non-plosives).
    pub closure_frac: f32,
}

// Public targets can have opposite-sign endpoints whose difference overflows.
// Preserve the table's usual interpolation order for same-sign endpoints.
#[inline]
fn interpolate_formant(a: f32, b: f32, weight: f32) -> f32 {
    let a = f32_sanitize(a);
    let b = f32_sanitize(b);
    if weight == 0.0 {
        a
    } else if weight == 1.0 {
        b
    } else if (a < 0.0) != (b < 0.0) {
        f32_sanitize(a * (1.0 - weight) + b * weight)
    } else {
        f32_sanitize(a + (b - a) * weight)
    }
}

impl FormantTarget {
    const fn vowel(
        f1: f32,
        f2: f32,
        f3: f32,
        b1: f32,
        b2: f32,
        b3: f32,
    ) -> Self {
        Self {
            f1_hz: f1,
            f2_hz: f2,
            f3_hz: f3,
            f1_end_hz: f1,
            f2_end_hz: f2,
            f3_end_hz: f3,
            b1_hz: b1,
            b2_hz: b2,
            b3_hz: b3,
            a1: 0.95,
            a2: 0.65,
            a3: 0.35,
            voicing: 1.0,
            aspiration: 0.03,
            frication: 0.0,
            fric_hz: 3000.0,
            fric_bw_hz: 800.0,
            nasal: 0.0,
            closure_frac: 0.0,
        }
    }

    const fn diphthong(
        f1a: f32,
        f2a: f32,
        f3a: f32,
        f1b: f32,
        f2b: f32,
        f3b: f32,
    ) -> Self {
        Self {
            f1_hz: f1a,
            f2_hz: f2a,
            f3_hz: f3a,
            f1_end_hz: f1b,
            f2_end_hz: f2b,
            f3_end_hz: f3b,
            b1_hz: 75.0,
            b2_hz: 105.0,
            b3_hz: 150.0,
            a1: 0.95,
            a2: 0.65,
            a3: 0.35,
            voicing: 1.0,
            aspiration: 0.03,
            frication: 0.0,
            fric_hz: 3000.0,
            fric_bw_hz: 800.0,
            nasal: 0.0,
            closure_frac: 0.0,
        }
    }

    /// Evaluates the formant target at intra-phoneme `progress` (`0.0..=1.0`), smoothly gliding
    /// diphthongs from onset to offset.
    #[inline]
    pub fn at_progress(mut self, progress: f32) -> Self {
        let t = f32_sanitize(f32_clamp(progress, 0.0, 1.0));
        // Raised-cosine glide concentrated in the middle 70% of the phoneme.
        let glide = 0.5 * (1.0 - cosf(PI_F32 * t));
        self.f1_hz = interpolate_formant(self.f1_hz, self.f1_end_hz, glide);
        self.f2_hz = interpolate_formant(self.f2_hz, self.f2_end_hz, glide);
        self.f3_hz = interpolate_formant(self.f3_hz, self.f3_end_hz, glide);
        self
    }

    /// Linearly blends `self` toward `other` by `w` (`0.0..=1.0`) for smooth coarticulation.
    #[inline]
    pub fn blend(self, other: Self, w: f32) -> Self {
        let w = f32_sanitize(f32_clamp(w, 0.0, 1.0));
        let lerp = |a: f32, b: f32| interpolate_formant(a, b, w);
        Self {
            f1_hz: lerp(self.f1_hz, other.f1_hz),
            f2_hz: lerp(self.f2_hz, other.f2_hz),
            f3_hz: lerp(self.f3_hz, other.f3_hz),
            f1_end_hz: lerp(self.f1_end_hz, other.f1_end_hz),
            f2_end_hz: lerp(self.f2_end_hz, other.f2_end_hz),
            f3_end_hz: lerp(self.f3_end_hz, other.f3_end_hz),
            b1_hz: lerp(self.b1_hz, other.b1_hz),
            b2_hz: lerp(self.b2_hz, other.b2_hz),
            b3_hz: lerp(self.b3_hz, other.b3_hz),
            a1: lerp(self.a1, other.a1),
            a2: lerp(self.a2, other.a2),
            a3: lerp(self.a3, other.a3),
            voicing: lerp(self.voicing, other.voicing),
            aspiration: lerp(self.aspiration, other.aspiration),
            frication: lerp(self.frication, other.frication),
            fric_hz: lerp(self.fric_hz, other.fric_hz),
            fric_bw_hz: lerp(self.fric_bw_hz, other.fric_bw_hz),
            nasal: lerp(self.nasal, other.nasal),
            closure_frac: f32_sanitize(self.closure_frac),
        }
    }
}

/// Exact Klatt / Peterson-Barney acoustic formant table for every English [`Phoneme`].
pub const fn formant_target(phoneme: Phoneme) -> FormantTarget {
    match phoneme {
        Phoneme::Sil => FormantTarget {
            f1_hz: 500.0,
            f2_hz: 1500.0,
            f3_hz: 2500.0,
            f1_end_hz: 500.0,
            f2_end_hz: 1500.0,
            f3_end_hz: 2500.0,
            b1_hz: 120.0,
            b2_hz: 160.0,
            b3_hz: 220.0,
            a1: 0.0,
            a2: 0.0,
            a3: 0.0,
            voicing: 0.0,
            aspiration: 0.0,
            frication: 0.0,
            fric_hz: 3000.0,
            fric_bw_hz: 800.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        // Monophthong vowels (Peterson-Barney canonical F1, F2, F3 with realistic lip-rounding gains)
        Phoneme::AA => FormantTarget::vowel(730.0, 1090.0, 2440.0, 80.0, 100.0, 140.0),
        Phoneme::AE => FormantTarget::vowel(660.0, 1720.0, 2410.0, 75.0, 100.0, 140.0),
        Phoneme::AH => FormantTarget::vowel(640.0, 1190.0, 2390.0, 80.0, 105.0, 145.0),
        Phoneme::AO => FormantTarget {
            a3: 0.12,
            ..FormantTarget::vowel(570.0, 840.0, 2410.0, 75.0, 95.0, 140.0)
        },
        Phoneme::EH => FormantTarget::vowel(530.0, 1840.0, 2480.0, 70.0, 100.0, 145.0),
        Phoneme::ER => FormantTarget::vowel(490.0, 1350.0, 1690.0, 70.0, 100.0, 130.0),
        Phoneme::IH => FormantTarget::vowel(390.0, 1990.0, 2550.0, 65.0, 100.0, 150.0),
        Phoneme::IY => FormantTarget {
            a1: 0.85,
            a2: 0.85,
            a3: 0.35,
            ..FormantTarget::vowel(270.0, 2290.0, 3010.0, 60.0, 95.0, 150.0)
        },
        Phoneme::UH => FormantTarget {
            a3: 0.12,
            ..FormantTarget::vowel(440.0, 1020.0, 2400.0, 70.0, 95.0, 140.0)
        },
        Phoneme::UW => FormantTarget {
            a1: 1.0,
            a2: 0.72,
            a3: 0.08,
            ..FormantTarget::vowel(300.0, 870.0, 2550.0, 60.0, 90.0, 160.0)
        },
        // Diphthongs
        Phoneme::AY => FormantTarget::diphthong(730.0, 1100.0, 2450.0, 350.0, 2150.0, 2750.0),
        Phoneme::AW => FormantTarget::diphthong(720.0, 1150.0, 2420.0, 350.0, 900.0, 2260.0),
        Phoneme::EY => FormantTarget::diphthong(500.0, 1850.0, 2500.0, 310.0, 2220.0, 2850.0),
        Phoneme::OW => FormantTarget::diphthong(520.0, 950.0, 2400.0, 330.0, 850.0, 2250.0),
        Phoneme::OY => FormantTarget::diphthong(560.0, 880.0, 2400.0, 340.0, 2120.0, 2700.0),
        // Nasals
        Phoneme::M => FormantTarget {
            f1_hz: 280.0,
            f2_hz: 1100.0,
            f3_hz: 2200.0,
            f1_end_hz: 280.0,
            f2_end_hz: 1100.0,
            f3_end_hz: 2200.0,
            b1_hz: 90.0,
            b2_hz: 180.0,
            b3_hz: 220.0,
            a1: 0.45,
            a2: 0.22,
            a3: 0.12,
            voicing: 0.90,
            aspiration: 0.02,
            frication: 0.0,
            fric_hz: 2400.0,
            fric_bw_hz: 900.0,
            nasal: 0.85,
            closure_frac: 0.0,
        },
        Phoneme::N => FormantTarget {
            f1_hz: 290.0,
            f2_hz: 1450.0,
            f3_hz: 2400.0,
            f1_end_hz: 290.0,
            f2_end_hz: 1450.0,
            f3_end_hz: 2400.0,
            b1_hz: 90.0,
            b2_hz: 180.0,
            b3_hz: 220.0,
            a1: 0.45,
            a2: 0.25,
            a3: 0.15,
            voicing: 0.90,
            aspiration: 0.02,
            frication: 0.0,
            fric_hz: 2800.0,
            fric_bw_hz: 900.0,
            nasal: 0.85,
            closure_frac: 0.0,
        },
        Phoneme::NG => FormantTarget {
            f1_hz: 290.0,
            f2_hz: 1950.0,
            f3_hz: 2600.0,
            f1_end_hz: 290.0,
            f2_end_hz: 1950.0,
            f3_end_hz: 2600.0,
            b1_hz: 95.0,
            b2_hz: 190.0,
            b3_hz: 230.0,
            a1: 0.42,
            a2: 0.22,
            a3: 0.12,
            voicing: 0.88,
            aspiration: 0.02,
            frication: 0.0,
            fric_hz: 2800.0,
            fric_bw_hz: 900.0,
            nasal: 0.88,
            closure_frac: 0.0,
        },
        // Liquids & glides
        Phoneme::L => FormantTarget {
            f1_hz: 360.0,
            f2_hz: 1050.0,
            f3_hz: 2750.0,
            f1_end_hz: 360.0,
            f2_end_hz: 1050.0,
            f3_end_hz: 2750.0,
            b1_hz: 75.0,
            b2_hz: 120.0,
            b3_hz: 180.0,
            a1: 0.80,
            a2: 0.50,
            a3: 0.28,
            voicing: 0.95,
            aspiration: 0.02,
            frication: 0.0,
            fric_hz: 3000.0,
            fric_bw_hz: 800.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::R => FormantTarget {
            f1_hz: 380.0,
            f2_hz: 1280.0,
            f3_hz: 1620.0,
            f1_end_hz: 380.0,
            f2_end_hz: 1280.0,
            f3_end_hz: 1620.0,
            b1_hz: 75.0,
            b2_hz: 115.0,
            b3_hz: 140.0,
            a1: 0.80,
            a2: 0.55,
            a3: 0.42,
            voicing: 0.95,
            aspiration: 0.02,
            frication: 0.0,
            fric_hz: 2600.0,
            fric_bw_hz: 700.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::W => FormantTarget::diphthong(310.0, 680.0, 2200.0, 380.0, 980.0, 2320.0),
        Phoneme::Y => FormantTarget::diphthong(280.0, 2240.0, 2950.0, 380.0, 1900.0, 2600.0),
        Phoneme::HH => FormantTarget {
            f1_hz: 520.0,
            f2_hz: 1500.0,
            f3_hz: 2500.0,
            f1_end_hz: 520.0,
            f2_end_hz: 1500.0,
            f3_end_hz: 2500.0,
            b1_hz: 140.0,
            b2_hz: 200.0,
            b3_hz: 260.0,
            a1: 0.45,
            a2: 0.45,
            a3: 0.30,
            voicing: 0.0,
            aspiration: 0.85,
            frication: 0.15,
            fric_hz: 1800.0,
            fric_bw_hz: 1200.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        // Voiced fricatives & affricate
        Phoneme::V => FormantTarget {
            f1_hz: 320.0,
            f2_hz: 1150.0,
            f3_hz: 2300.0,
            f1_end_hz: 320.0,
            f2_end_hz: 1150.0,
            f3_end_hz: 2300.0,
            b1_hz: 110.0,
            b2_hz: 180.0,
            b3_hz: 240.0,
            a1: 0.45,
            a2: 0.25,
            a3: 0.15,
            voicing: 0.65,
            aspiration: 0.05,
            frication: 0.42,
            fric_hz: 3600.0,
            fric_bw_hz: 1600.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::DH => FormantTarget {
            f1_hz: 340.0,
            f2_hz: 1450.0,
            f3_hz: 2500.0,
            f1_end_hz: 340.0,
            f2_end_hz: 1450.0,
            f3_end_hz: 2500.0,
            b1_hz: 110.0,
            b2_hz: 180.0,
            b3_hz: 240.0,
            a1: 0.48,
            a2: 0.28,
            a3: 0.15,
            voicing: 0.70,
            aspiration: 0.05,
            frication: 0.35,
            fric_hz: 4000.0,
            fric_bw_hz: 1700.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::Z => FormantTarget {
            f1_hz: 320.0,
            f2_hz: 1600.0,
            f3_hz: 2650.0,
            f1_end_hz: 320.0,
            f2_end_hz: 1600.0,
            f3_end_hz: 2650.0,
            b1_hz: 100.0,
            b2_hz: 160.0,
            b3_hz: 220.0,
            a1: 0.45,
            a2: 0.25,
            a3: 0.15,
            voicing: 0.65,
            aspiration: 0.03,
            frication: 0.62,
            fric_hz: 5600.0,
            fric_bw_hz: 1100.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::ZH => FormantTarget {
            f1_hz: 330.0,
            f2_hz: 1750.0,
            f3_hz: 2500.0,
            f1_end_hz: 330.0,
            f2_end_hz: 1750.0,
            f3_end_hz: 2500.0,
            b1_hz: 100.0,
            b2_hz: 160.0,
            b3_hz: 220.0,
            a1: 0.45,
            a2: 0.28,
            a3: 0.18,
            voicing: 0.65,
            aspiration: 0.04,
            frication: 0.60,
            fric_hz: 3000.0,
            fric_bw_hz: 900.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::JH => FormantTarget {
            f1_hz: 310.0,
            f2_hz: 1800.0,
            f3_hz: 2550.0,
            f1_end_hz: 310.0,
            f2_end_hz: 1800.0,
            f3_end_hz: 2550.0,
            b1_hz: 100.0,
            b2_hz: 170.0,
            b3_hz: 230.0,
            a1: 0.42,
            a2: 0.28,
            a3: 0.18,
            voicing: 0.60,
            aspiration: 0.08,
            frication: 0.68,
            fric_hz: 3100.0,
            fric_bw_hz: 950.0,
            nasal: 0.0,
            closure_frac: 0.38,
        },
        // Unvoiced fricatives & affricate
        Phoneme::F => FormantTarget {
            f1_hz: 400.0,
            f2_hz: 1200.0,
            f3_hz: 2400.0,
            f1_end_hz: 400.0,
            f2_end_hz: 1200.0,
            f3_end_hz: 2400.0,
            b1_hz: 130.0,
            b2_hz: 200.0,
            b3_hz: 260.0,
            a1: 0.0,
            a2: 0.15,
            a3: 0.15,
            voicing: 0.0,
            aspiration: 0.10,
            frication: 0.62,
            fric_hz: 4200.0,
            fric_bw_hz: 1800.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::TH => FormantTarget {
            f1_hz: 400.0,
            f2_hz: 1500.0,
            f3_hz: 2550.0,
            f1_end_hz: 400.0,
            f2_end_hz: 1500.0,
            f3_end_hz: 2550.0,
            b1_hz: 130.0,
            b2_hz: 200.0,
            b3_hz: 260.0,
            a1: 0.0,
            a2: 0.15,
            a3: 0.15,
            voicing: 0.0,
            aspiration: 0.10,
            frication: 0.56,
            fric_hz: 4800.0,
            fric_bw_hz: 1900.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::S => FormantTarget {
            f1_hz: 400.0,
            f2_hz: 1650.0,
            f3_hz: 2700.0,
            f1_end_hz: 400.0,
            f2_end_hz: 1650.0,
            f3_end_hz: 2700.0,
            b1_hz: 120.0,
            b2_hz: 180.0,
            b3_hz: 240.0,
            a1: 0.0,
            a2: 0.10,
            a3: 0.12,
            voicing: 0.0,
            aspiration: 0.05,
            frication: 0.85,
            fric_hz: 5800.0,
            fric_bw_hz: 1000.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::SH => FormantTarget {
            f1_hz: 400.0,
            f2_hz: 1800.0,
            f3_hz: 2550.0,
            f1_end_hz: 400.0,
            f2_end_hz: 1800.0,
            f3_end_hz: 2550.0,
            b1_hz: 120.0,
            b2_hz: 180.0,
            b3_hz: 240.0,
            a1: 0.0,
            a2: 0.15,
            a3: 0.18,
            voicing: 0.0,
            aspiration: 0.08,
            frication: 0.82,
            fric_hz: 2900.0,
            fric_bw_hz: 850.0,
            nasal: 0.0,
            closure_frac: 0.0,
        },
        Phoneme::CH => FormantTarget {
            f1_hz: 400.0,
            f2_hz: 1850.0,
            f3_hz: 2600.0,
            f1_end_hz: 400.0,
            f2_end_hz: 1850.0,
            f3_end_hz: 2600.0,
            b1_hz: 120.0,
            b2_hz: 180.0,
            b3_hz: 240.0,
            a1: 0.0,
            a2: 0.15,
            a3: 0.18,
            voicing: 0.0,
            aspiration: 0.14,
            frication: 0.86,
            fric_hz: 3200.0,
            fric_bw_hz: 900.0,
            nasal: 0.0,
            closure_frac: 0.42,
        },
        // Voiced plosives (voice-bar closure + crisp release burst)
        Phoneme::B => FormantTarget {
            f1_hz: 240.0,
            f2_hz: 800.0,
            f3_hz: 2100.0,
            f1_end_hz: 360.0,
            f2_end_hz: 1100.0,
            f3_end_hz: 2300.0,
            b1_hz: 100.0,
            b2_hz: 160.0,
            b3_hz: 220.0,
            a1: 0.55,
            a2: 0.35,
            a3: 0.20,
            voicing: 0.72,
            aspiration: 0.10,
            frication: 0.55,
            fric_hz: 1200.0,
            fric_bw_hz: 900.0,
            nasal: 0.0,
            closure_frac: 0.55,
        },
        Phoneme::D => FormantTarget {
            f1_hz: 250.0,
            f2_hz: 1700.0,
            f3_hz: 2600.0,
            f1_end_hz: 380.0,
            f2_end_hz: 1650.0,
            f3_end_hz: 2550.0,
            b1_hz: 100.0,
            b2_hz: 160.0,
            b3_hz: 220.0,
            a1: 0.55,
            a2: 0.38,
            a3: 0.22,
            voicing: 0.72,
            aspiration: 0.12,
            frication: 0.60,
            fric_hz: 3600.0,
            fric_bw_hz: 1100.0,
            nasal: 0.0,
            closure_frac: 0.55,
        },
        Phoneme::G => FormantTarget {
            f1_hz: 250.0,
            f2_hz: 2050.0,
            f3_hz: 2450.0,
            f1_end_hz: 380.0,
            f2_end_hz: 1850.0,
            f3_end_hz: 2450.0,
            b1_hz: 100.0,
            b2_hz: 160.0,
            b3_hz: 220.0,
            a1: 0.55,
            a2: 0.38,
            a3: 0.22,
            voicing: 0.72,
            aspiration: 0.14,
            frication: 0.58,
            fric_hz: 2200.0,
            fric_bw_hz: 900.0,
            nasal: 0.0,
            closure_frac: 0.55,
        },
        // Unvoiced plosives (silent closure + crisp burst + aspiration VOT)
        Phoneme::P => FormantTarget {
            f1_hz: 300.0,
            f2_hz: 850.0,
            f3_hz: 2150.0,
            f1_end_hz: 420.0,
            f2_end_hz: 1150.0,
            f3_end_hz: 2350.0,
            b1_hz: 120.0,
            b2_hz: 180.0,
            b3_hz: 240.0,
            a1: 0.15,
            a2: 0.30,
            a3: 0.22,
            voicing: 0.0,
            aspiration: 0.55,
            frication: 0.75,
            fric_hz: 1400.0,
            fric_bw_hz: 1000.0,
            nasal: 0.0,
            closure_frac: 0.58,
        },
        Phoneme::T => FormantTarget {
            f1_hz: 300.0,
            f2_hz: 1750.0,
            f3_hz: 2650.0,
            f1_end_hz: 420.0,
            f2_end_hz: 1650.0,
            f3_end_hz: 2550.0,
            b1_hz: 120.0,
            b2_hz: 180.0,
            b3_hz: 240.0,
            a1: 0.15,
            a2: 0.32,
            a3: 0.25,
            voicing: 0.0,
            aspiration: 0.60,
            frication: 0.85,
            fric_hz: 4000.0,
            fric_bw_hz: 1200.0,
            nasal: 0.0,
            closure_frac: 0.58,
        },
        Phoneme::K => FormantTarget {
            f1_hz: 300.0,
            f2_hz: 2100.0,
            f3_hz: 2480.0,
            f1_end_hz: 420.0,
            f2_end_hz: 1900.0,
            f3_end_hz: 2480.0,
            b1_hz: 120.0,
            b2_hz: 180.0,
            b3_hz: 240.0,
            a1: 0.15,
            a2: 0.35,
            a3: 0.25,
            voicing: 0.0,
            aspiration: 0.62,
            frication: 0.80,
            fric_hz: 2300.0,
            fric_bw_hz: 950.0,
            nasal: 0.0,
            closure_frac: 0.58,
        },
    }
}

/// Second-order Klatt digital resonator with exact unity (0 dB) peak gain at its resonant
/// frequency `f_hz` and bandwidth `bw_hz`.
#[derive(Clone, Copy, Debug)]
struct KlattResonator {
    a1: f32,
    a2: f32,
    gain: f32,
    y1: f32,
    y2: f32,
}

impl KlattResonator {
    const fn new() -> Self {
        Self {
            a1: 0.0,
            a2: 0.0,
            gain: 0.0,
            y1: 0.0,
            y2: 0.0,
        }
    }

    fn set_params(&mut self, freq_hz: f32, bw_hz: f32, sample_rate_hz: f32) {
        let nyq = 0.46 * sample_rate_hz;
        let f = f32_clamp(freq_hz, 60.0, nyq);
        let bw = f32_clamp(bw_hz, 30.0, nyq);
        let r = expf(-PI_F32 * bw / sample_rate_hz);
        let w = TAU_F32 * f / sample_rate_hz;
        let cos_w = cosf(w);
        let cos_2w = cosf(2.0 * w);
        self.a1 = -2.0 * r * cos_w;
        self.a2 = r * r;
        // Exact peak gain normalization: |(1 - r e^{j0})(1 - r e^{-2jw})|
        let rad = 1.0 - 2.0 * r * cos_2w + r * r;
        let norm = (1.0 - r) * sqrtf(if rad > 1.0e-8 { rad } else { 1.0e-8 });
        self.gain = norm;
    }

    #[inline]
    fn tick(&mut self, x: f32) -> f32 {
        let y = f32_sanitize(self.gain * x - self.a1 * self.y1 - self.a2 * self.y2);
        self.y2 = self.y1;
        self.y1 = y;
        y
    }
}

/// Differentiated Liljencrants-Fant (LF)-style glottal flow derivative pulse over `phase in [0, 1)`.
///
/// Produces a smooth asymmetric opening rise (`0..0.55`), sharp negative excitation peak near
/// glottal closure (`0.55..0.66`), and smooth exponential return phase (`0.66..1.0`) for rich,
/// natural vocal harmonics without harsh aliasing.
#[inline]
fn glottal_lf_derivative(phase: f32) -> f32 {
    let p = f32_clamp(phase, 0.0, 0.999_999);
    const TE: f32 = 0.62; // glottal closure instant
    const TP: f32 = 0.42; // peak flow instant
    if p < TE {
        // Opening + closing derivative: e^(alpha*p) * sin(pi * p / TP) normalized smoothly
        let sin_part = sinf(PI_F32 * p / TP);
        let env = expf(1.8 * (p - TE));
        env * sin_part * 1.15
    } else {
        // Smooth exponential return phase after closure instant
        let dt = (p - TE) / (1.0 - TE);
        let decay = expf(-7.0 * dt);
        -0.55 * decay
    }
}

/// Named options for [`synthesize_klatt`] (`#[blaze::args]`, Rule 83).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SynthOpts {
    /// Explicit PRNG seed for aspiration/fricative noise (Rule 75 `nothing-ambient`).
    pub noise_seed: u32 = 0xB1A2_E775,
    /// Master output gain before soft limiter (`0.1..=2.0`).
    pub master_gain: f32 = 0.88,
    /// Soft-limiter drive controlling saturation headroom (`0.5..=2.5`).
    pub limiter_drive: f32 = 1.25,
}

/// Zero-stored-allocator synthesized audio track (`24,000 Hz` mono `f32`).
#[derive(Debug)]
#[blaze::linear]
pub struct AudioTrack {
    pub sample_rate_hz: u32,
    pub samples: CompactVec<f32>,
}

impl AudioTrack {
    /// Borrowed mono `f32` PCM samples in `[-1.0, 1.0]`.
    #[inline]
    pub fn samples(&self) -> &[f32] {
        self.samples.as_slice()
    }

    /// Peak absolute sample amplitude. Non-finite samples count as silence.
    pub fn peak_abs(&self) -> f32 {
        let mut peak = 0.0_f32;
        for &sample in self.samples.as_slice() {
            let s = f32_sanitize(sample);
            let a = if s < 0.0 { -s } else { s };
            if a > peak {
                peak = a;
            }
        }
        peak
    }

    /// Root-mean-square amplitude. Non-finite samples count as silence.
    pub fn rms(&self) -> f32 {
        let sl = self.samples.as_slice();
        let peak = self.peak_abs();
        if peak == 0.0 {
            return 0.0;
        }
        // Scale before squaring, then compensate for rounding on long tracks.
        let mut sum_sq = 0.0_f32;
        let mut correction = 0.0_f32;
        for &sample in sl {
            let s = f32_sanitize(sample) / peak;
            let term = s * s - correction;
            let next = sum_sq + term;
            correction = (next - sum_sq) - term;
            sum_sq = next;
        }
        f32_sanitize(peak * sqrtf(f32_clamp(sum_sq / usize_to_f32(sl.len()), 0.0, 1.0)))
    }

    /// Releases the sample buffer back into `alloc`.
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.samples.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for AudioTrack {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        with alloc = alloc { self.free() }
    }
}

/// Synthesizes a [`UtterancePlan`] into `24,000 Hz` mono `f32` audio using the built-in
/// zero-weight parallel Klatt formant synthesizer.
pub fn synthesize_klatt(
    plan: &UtterancePlan,
    opts: SynthOpts,
) -> Result<AudioTrack, TtsError> using alloc: Alloc<'_> {
    synthesize_frames(plan.frames(), opts)
}

/// Synthesizes an arbitrary slice of `10 ms` [`ProsodyFrame`]s into `24,000 Hz` mono `f32` audio.
/// Returns [`TtsError::EmptyInput`] for an empty slice. Controls are bounded to the planner's
/// ranges. Pitches above 500 Hz saturate, and non-finite or unvoiced pitches keep the last F0.
pub fn synthesize_frames(
    frames: &[ProsodyFrame],
    opts: SynthOpts,
) -> Result<AudioTrack, TtsError> using alloc: Alloc<'_> {
    if frames.is_empty() {
        return Err(TtsError::EmptyInput);
    }
    let total_samples = frames
        .len()
        .checked_mul(FRAME_HOP_SAMPLES)
        .ok_or(TtsError::OutputLimitExceeded {
            what: "synth_samples",
            limit: MAX_SYNTH_SAMPLES,
        })?;
    if total_samples > MAX_SYNTH_SAMPLES {
        return Err(TtsError::OutputLimitExceeded {
            what: "synth_samples",
            limit: MAX_SYNTH_SAMPLES,
        });
    }

    let samples = CompactVec::try_with_capacity(total_samples).map_err(TtsError::Allocation)?;
    let mut samples = LinearGuard::new(samples, |v| v.drop_with(alloc));

    let fs = u32_to_f32(SAMPLE_RATE_HZ);
    let master_gain = f32_clamp(opts.master_gain, 0.1, 2.0);
    let drive = f32_clamp(opts.limiter_drive, 0.5, 2.5);
    let inv_tanh_drive = 1.0 / tanh_f32(drive);

    let mut rng = DeterministicRng::new(opts.noise_seed);
    let mut r_f1 = KlattResonator::new();
    let mut r_f2 = KlattResonator::new();
    let mut r_f3 = KlattResonator::new();
    let mut r_nasal = KlattResonator::new();
    let mut r_fric = KlattResonator::new();
    r_nasal.set_params(270.0, 95.0, fs);

    let mut glottal_phase = 0.0_f32;
    let mut prev_glottal = 0.0_f32;
    let mut prev_f0 = 130.0_f32;
    let mut prev_energy = 0.0_f32;
    let mut prev_target = formant_target(Phoneme::Sil);

    let hop_f32 = usize_to_f32(FRAME_HOP_SAMPLES);

    for frame in frames {
        // Bound both endpoints before interpolation. Even the largest pitch
        // advances phase by less than one cycle, so a single wrap suffices.
        let frame = frame.bounded();
        let cur_raw = formant_target(frame.phoneme).at_progress(frame.progress);
        let next_raw = formant_target(frame.next_phoneme);
        let mut target = if frame.coart_blend > 0.0 {
            cur_raw.blend(next_raw, frame.coart_blend)
        } else {
            cur_raw
        };

        // Plosive envelope: realistic closure phase followed by short release burst & VOT.
        let mut frame_energy = frame.energy;
        if target.closure_frac > 0.0 {
            if frame.progress < target.closure_frac {
                // Closure: silent for unvoiced stops, soft low voice bar for voiced stops.
                target.frication = 0.0;
                target.aspiration = 0.0;
                target.a2 = 0.0;
                target.a3 = 0.0;
                if target.voicing > 0.0 {
                    frame_energy *= 0.22;
                } else {
                    frame_energy = 0.0;
                }
            } else if frame.progress < target.closure_frac + 0.18 {
                // Crisp release burst spike!
                target.frication = f32_clamp(target.frication * 1.35, 0.0, 1.0);
                frame_energy = f32_clamp(frame_energy * 1.20, 0.0, 1.25);
            } else {
                // Post-burst aspiration / transition into following vowel.
                target.frication *= 0.35;
            }
        }

        let target_f0 = if frame.f0_hz > 40.0 { frame.f0_hz } else { prev_f0 };

        // Smooth formant updates across the frame (update resonator coefficients every 40 samples = 1.67 ms).
        const SUB_BLOCK: usize = 40;
        let sub_blocks = FRAME_HOP_SAMPLES / SUB_BLOCK;
        for sb in 0..sub_blocks {
            let sub_t = (usize_to_f32(sb) + 0.5) / usize_to_f32(sub_blocks);
            let interp = prev_target.blend(target, sub_t);
            r_f1.set_params(interp.f1_hz, interp.b1_hz, fs);
            r_f2.set_params(interp.f2_hz, interp.b2_hz, fs);
            r_f3.set_params(interp.f3_hz, interp.b3_hz, fs);
            r_fric.set_params(interp.fric_hz, interp.fric_bw_hz, fs);

            for s_in_sub in 0..SUB_BLOCK {
                let sample_idx = sb * SUB_BLOCK + s_in_sub;
                let t = usize_to_f32(sample_idx) / hop_f32;
                let f0 = prev_f0 + (target_f0 - prev_f0) * t;
                let energy = prev_energy + (frame_energy - prev_energy) * t;

                let voicing = prev_target.voicing + (target.voicing - prev_target.voicing) * t;
                let aspiration =
                    prev_target.aspiration + (target.aspiration - prev_target.aspiration) * t;
                let frication =
                    prev_target.frication + (target.frication - prev_target.frication) * t;
                let nasal = prev_target.nasal + (target.nasal - prev_target.nasal) * t;

                // Advance glottal phase deterministically.
                glottal_phase += f0 / fs;
                if glottal_phase >= 1.0 {
                    glottal_phase -= 1.0;
                }

                let noise = rng.next_unit_signed();
                let glottal_raw = glottal_lf_derivative(glottal_phase);
                // Mild lip-radiation pre-emphasis on glottal excitation.
                let glottal = glottal_raw - 0.35 * prev_glottal;
                prev_glottal = glottal_raw;

                let voice_exc = glottal * voicing + noise * (aspiration * 0.45);
                let fric_exc = noise * (frication * 0.65);

                // Parallel Klatt resonator bank with alternating polarity (cancels inter-formant zeros).
                let out_f1 = r_f1.tick(voice_exc) * interp.a1;
                let out_f2 = r_f2.tick(voice_exc) * interp.a2;
                let out_f3 = r_f3.tick(voice_exc) * interp.a3;
                let out_nasal = r_nasal.tick(voice_exc) * nasal * 0.55;
                let out_fric = r_fric.tick(fric_exc) * 0.55;

                let raw = (out_f1 - out_f2 + out_f3 + out_nasal + out_fric) * energy * master_gain;
                // Dividing by tanh(drive) restores unity gain at |raw| = 1
                // but permits overshoot above that point.
                let limited = f32_sanitize(0.98 * tanh_f32(raw * drive) * inv_tanh_drive);
                samples.try_push(f32_clamp(limited, -0.98, 0.98))
                    .map_err(|e| TtsError::Allocation(e.why))?;
            }
        }

        prev_target = target;
        prev_f0 = target_f0;
        prev_energy = frame_energy;
    }

    Ok(AudioTrack {
        sample_rate_hz: SAMPLE_RATE_HZ,
        samples: LinearGuard::dismiss(samples),
    })
}

/// Synthesizes a sustained single vowel/phoneme for acoustic formant verification and calibration.
/// Uses the same pitch bounds as [`synthesize_frames`].
pub fn synthesize_sustained_phoneme(
    phoneme: Phoneme,
    f0_hz: f32,
    duration_frames: u16,
    opts: SynthOpts,
) -> Result<AudioTrack, TtsError> using alloc: Alloc<'_> {
    let n = usize::from(duration_frames.max(1));
    if n > MAX_SYNTH_SAMPLES / FRAME_HOP_SAMPLES {
        return Err(TtsError::OutputLimitExceeded {
            what: "synth_samples",
            limit: MAX_SYNTH_SAMPLES,
        });
    }
    let frames = CompactVec::try_with_capacity(n).map_err(TtsError::Allocation)?;
    let mut frames = LinearGuard::new(frames, |v| v.drop_with(alloc));
    let denom = usize_to_f32(n);
    for i in 0..n {
        let progress = (usize_to_f32(i) + 0.5) / denom;
        frames.try_push(ProsodyFrame {
            phoneme,
            next_phoneme: phoneme,
            progress,
            coart_blend: 0.0,
            f0_hz,
            energy: 1.0,
            stress: crate::frontend::Stress::Primary,
            tone: crate::frontend::BoundaryTone::Continuation,
        }).map_err(|e| TtsError::Allocation(e.why))?;
    }
    synthesize_frames(frames.as_slice(), opts)
}
