cfg_select! {
    all(
        feature = "blaze-sys", target_os = "macos", target_pointer_width = "64",
        any(target_arch = "aarch64", target_arch = "x86_64")
    ) => {
        #[allow(dead_code)] // The continuous clock has its own deadline conversion.
        mod unix;
        use continuous as imp;
    }
    all(
        feature = "blaze-sys", target_os = "windows", target_pointer_width = "64",
        any(target_arch = "aarch64", target_arch = "x86_64")
    ) => {
        #[allow(dead_code)] // Reuse FILETIME arithmetic without its host clock reads.
        mod windows;
        use performance as imp;
    }
    target_os = "motor" => {
        use moto_rt::time as imp;
    }
    all(target_vendor = "fortanix", target_env = "sgx") => {
        mod sgx;
        use sgx as imp;
    }
    target_os = "solid_asp3" => {
        mod solid;
        use solid as imp;
    }
    target_os = "uefi" => {
        mod uefi;
        use uefi as imp;
    }
    any(target_os = "hermit", target_os = "teeos", target_family = "unix", target_os = "wasi") => {
        mod unix;
        use unix as imp;
    }
    target_os = "vexos" => {
        mod vexos;
        #[expect(unused)]
        mod unsupported;

        mod imp {
            pub use super::unsupported::{SystemTime, UNIX_EPOCH};
            pub use super::vexos::Instant;
        }
    }
    target_os = "windows" => {
        mod windows;
        use windows as imp;
    }
    target_os = "xous" => {
        mod xous;
        use xous as imp;
    }
    target_os = "exo" => {
        mod exo;
        use exo as imp;
    }
    _ => {
        mod unsupported;
        use unsupported as imp;
    }
}

pub use imp::{Instant, SystemTime, UNIX_EPOCH};

#[cfg(all(
    feature = "blaze-sys", target_os = "macos", target_pointer_width = "64",
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
mod continuous {
    use super::unix;
    use crate::time::Duration;
    pub use unix::{SystemTime, UNIX_EPOCH};

    #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
    pub struct Instant(unix::Instant);

    impl Instant {
        pub fn now() -> Self {
            Self(unix::Instant::now())
        }

        pub fn checked_sub_instant(&self, other: &Self) -> Option<Duration> {
            self.0.checked_sub_instant(&other.0)
        }

        pub fn checked_add_duration(&self, d: &Duration) -> Option<Self> {
            self.0.checked_add_duration(d).map(Self)
        }

        pub fn checked_sub_duration(&self, d: &Duration) -> Option<Self> {
            self.0.checked_sub_duration(d).map(Self)
        }

        pub fn into_mach_absolute_time_ceil(self) -> Option<u128> {
            // mach_wait_until excludes sleep. Translate the remaining interval at
            // the point of the wait, since the offset changes after every wake.
            let remaining = self.checked_sub_instant(&Self::now())?;
            Some(crate::sys::blaze_sys_pal::mach_deadline(remaining))
        }
    }
}

#[cfg(all(
    feature = "blaze-sys", target_os = "windows", target_pointer_width = "64",
    any(target_arch = "aarch64", target_arch = "x86_64")
))]
mod performance {
    use super::windows;
    use crate::sys::{IntoInner, blaze_sys_pal, c};
    use crate::time::Duration;

    #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
    pub struct Instant(Duration);

    impl Instant {
        pub fn now() -> Self {
            // Keep the same headroom for subtraction as the Windows PAL.
            Self(
                Duration::from_nanos(blaze_sys_pal::monotonic_nanos())
                    + Duration::from_nanos(u64::MAX / 4),
            )
        }

        pub fn checked_sub_instant(&self, other: &Self) -> Option<Duration> {
            self.0.checked_sub(other.0).or_else(|| {
                let epsilon =
                    Duration::from_nanos(1_000_000_000 / blaze_sys_pal::counter_frequency());
                (other.0 - self.0 <= epsilon).then_some(Duration::ZERO)
            })
        }

        pub fn checked_add_duration(&self, d: &Duration) -> Option<Self> {
            self.0.checked_add(*d).map(Self)
        }

        pub fn checked_sub_duration(&self, d: &Duration) -> Option<Self> {
            self.0.checked_sub(*d).map(Self)
        }
    }

    #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
    pub struct SystemTime(windows::SystemTime);

    pub const UNIX_EPOCH: SystemTime = SystemTime(windows::UNIX_EPOCH);

    impl SystemTime {
        pub const MAX: Self = Self(windows::SystemTime::MAX);
        pub const MIN: Self = Self(windows::SystemTime::MIN);

        pub fn now() -> Self {
            Self::from(blaze_sys_pal::wall_time())
        }

        pub fn sub_time(&self, other: &Self) -> Result<Duration, Duration> {
            self.0.sub_time(&other.0)
        }

        pub fn checked_add_duration(&self, d: &Duration) -> Option<Self> {
            self.0.checked_add_duration(d).map(Self)
        }

        pub fn checked_sub_duration(&self, d: &Duration) -> Option<Self> {
            self.0.checked_sub_duration(d).map(Self)
        }
    }

    impl From<c::FILETIME> for SystemTime {
        fn from(t: c::FILETIME) -> Self {
            Self(t.into())
        }
    }

    impl IntoInner<c::FILETIME> for SystemTime {
        fn into_inner(self) -> c::FILETIME {
            self.0.into_inner()
        }
    }
}
