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

impl<E, C> Traced<E, C> {
    // Forward the original caller through push to Location::caller() in push_links.
    #[cold]
    #[track_caller]
    fn append<const N: usize, A: AsRef<[TrailField]>>(
        mut self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: impl FnOnce() -> A,
    ) -> Self {
        match trail.push(self.trail_id, operation, fields().as_ref(), &[]) {
            Ok(id) => self.trail_id = id,
            Err(reason) => self.trail_error = self.trail_error.or(Some(reason)),
        }
        self
    }
}

/// Share one context across all `?` exits from `body`. Only a failure builds
/// fields and appends a frame. The original cause and first recording error survive.
#[inline]
#[track_caller]
pub fn with_scope<T, E, C, const N: usize, const K: usize>(
    trail: &mut ErrorTrail<N>,
    operation: &'static str,
    fields: impl FnOnce() -> [TrailField; K],
    body: impl FnOnce(&mut ErrorTrail<N>) -> Result<T, Traced<E, C>>,
) -> Result<T, Traced<E, C>> {
    body(trail).note(trail, operation, fields)
}

impl<const N: usize> ErrorTrail<N> {
    /// Run [`with_scope`] using this trail.
    #[inline]
    #[track_caller]
    pub fn with_scope<T, E, C, const K: usize>(
        &mut self,
        operation: &'static str,
        fields: impl FnOnce() -> [TrailField; K],
        body: impl FnOnce(&mut Self) -> Result<T, Traced<E, C>>,
    ) -> Result<T, Traced<E, C>> {
        with_scope(self, operation, fields, body)
    }
}

/// Start a trail for a raw error. Use [`TracedResultExt::note`] to extend one.
pub trait TrailResultExt<T, E> {
    /// Record a leaf with fields already available at the call site.
    #[track_caller]
    fn with_trail<const N: usize>(
        self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: &[TrailField],
    ) -> Result<T, Traced<E>>;

    /// Build the leaf fields only on failure.
    #[track_caller]
    fn with_trail_lazy<const N: usize, const K: usize>(
        self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: impl FnOnce() -> [TrailField; K],
    ) -> Result<T, Traced<E>>;
}

#[inline]
#[track_caller]
fn record_leaf<T, E, const N: usize, A: AsRef<[TrailField]>>(
    result: Result<T, E>,
    trail: &mut ErrorTrail<N>,
    operation: &'static str,
    fields: impl FnOnce() -> A,
) -> Result<T, Traced<E>> {
    match result {
        Ok(value) => Ok(value),
        Err(error) => {
            let leaf = Traced { error, cause: (), trail_id: TrailId::NONE, trail_error: None };
            Err(leaf.append(trail, operation, fields))
        }
    }
}

impl<T, E> TrailResultExt<T, E> for Result<T, E> {
    #[inline]
    fn with_trail<const N: usize>(
        self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: &[TrailField],
    ) -> Result<T, Traced<E>> {
        record_leaf(self, trail, operation, || fields)
    }

    #[inline]
    fn with_trail_lazy<const N: usize, const K: usize>(
        self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: impl FnOnce() -> [TrailField; K],
    ) -> Result<T, Traced<E>> {
        record_leaf(self, trail, operation, fields)
    }
}

pub trait TracedResultExt {
    /// Append to the existing trail only on failure, retaining the error and cause.
    #[track_caller]
    fn note<const N: usize, const K: usize>(
        self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: impl FnOnce() -> [TrailField; K],
    ) -> Self;
}

impl<T, E, C> TracedResultExt for Result<T, Traced<E, C>> {
    #[inline]
    fn note<const N: usize, const K: usize>(
        self,
        trail: &mut ErrorTrail<N>,
        operation: &'static str,
        fields: impl FnOnce() -> [TrailField; K],
    ) -> Self {
        match self {
            Ok(value) => Ok(value),
            Err(traced) => Err(traced.append(trail, operation, fields)),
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
