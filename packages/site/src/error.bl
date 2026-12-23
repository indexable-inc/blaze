//! Typed error enum for `blaze-site` (zero untyped string errors).

use blaze_ecs::EcsError;
use blaze_own::AllocFailure;
use blaze_ui::UiError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SiteError {
    Ui(UiError),
    Ecs(EcsError),
    Alloc(AllocFailure),
    Format(core::fmt::Error),
    Json(blaze_json::Error),
    Integer(core::num::TryFromIntError),
    JsonParse,
    InvalidModel,
}

impl From<core::fmt::Error> for SiteError {
    fn from(e: core::fmt::Error) -> Self {
        Self::Format(e)
    }
}

impl From<UiError> for SiteError {
    #[inline]
    fn from(e: UiError) -> Self {
        Self::Ui(e)
    }
}

impl From<EcsError> for SiteError {
    #[inline]
    fn from(e: EcsError) -> Self {
        Self::Ecs(e)
    }
}

impl From<AllocFailure> for SiteError {
    #[inline]
    fn from(e: AllocFailure) -> Self {
        Self::Alloc(e)
    }
}
