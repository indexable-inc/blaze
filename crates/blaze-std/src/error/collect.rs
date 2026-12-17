//! Keep typed errors even when their cold diagnostic storage is exhausted.

use super::{ErrorTrail, TrailError, TrailField, TrailId};

/// An application failure with independent context. If recording failed,
/// the application error survives alongside the reason context is missing.
#[derive(Debug, PartialEq, Eq)]
pub struct Traced<E, C = ()> {
    pub error: E,
    pub cause: C,
    pub trail_id: TrailId,
    pub trail_error: Option<TrailError>,
}

impl<E> Traced<E> {
    /// Translate by reference so even a non-Clone leaf survives the boundary.
    pub fn into_domain<D>(self, translate: impl FnOnce(&E) -> D) -> Traced<D, E> {
        Traced {
            error: translate(&self.error),
            cause: self.error,
            trail_id: self.trail_id,
            trail_error: self.trail_error,
        }
    }
}

pub trait TrailResultExt<T, E> {
    /// Record a leaf only on failure. The caller location is the call site.
    #[track_caller]
    fn with_trail<const N: usize>(
        self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: &[TrailField],
    ) -> Result<T, Traced<E>>;
}

impl<T, E> TrailResultExt<T, E> for Result<T, E> {
    fn with_trail<const N: usize>(
        self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: &[TrailField],
    ) -> Result<T, Traced<E>> {
        match self {
            Ok(value) => Ok(value),
            Err(error) => {
                let (trail_id, trail_error) = match trail.push(TrailId::NONE, operation, fields, &[]) {
                    Ok(id) => (id, None),
                    Err(reason) => (TrailId::NONE, Some(reason)),
                };
                Err(Traced { error, cause: (), trail_id, trail_error })
            }
        }
    }
}

/// One slot per input, in input order. Successes occupy empty slots.
/// Even if the join fails every individual failure and ID remains available.
#[derive(Debug, PartialEq, Eq)]
pub struct ErrorBag<E, const M: usize, C = ()> {
    pub errors: [Option<Traced<E, C>>; M],
    pub trail_id: Result<TrailId, TrailError>,
}

/// Run every independent check. The bag retains every failure in input order.
/// The join links only the failures that recorded context.
#[track_caller]
pub fn collect_all<T, E, C, const M: usize, const N: usize>(
    trail: &mut ErrorTrail<N>,
    operation: &'static str,
    inputs: [T; M],
    mut check: impl FnMut(T, &mut ErrorTrail<N>) -> Result<(), Traced<E, C>>,
) -> Result<(), ErrorBag<E, M, C>> {
    let errors = inputs.map(|input| match check(input, trail) {
        Ok(()) => None,
        Err(error) => Some(error),
    });
    if errors.iter().all(Option::is_none) {
        return Ok(());
    }
    let links = errors.iter().flatten().map(|error| error.trail_id);
    let trail_id = trail.push_links(TrailId::NONE, operation, &[], links);
    Err(ErrorBag { errors, trail_id })
}
