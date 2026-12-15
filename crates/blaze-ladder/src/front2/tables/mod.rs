//! The engine's tables as a task reads them (docs/plan/design/end-state.md, D157): a
//! `Copy`, read-only view over every crate's records ([`view::Tables`]), a per-task recorder
//! of each cell a task read ([`recorder::Recorder`]), the body task over them (task.rs), and
//! the frozen heads ([`head`]: one item's heads as a position-independent record with its own
//! type tables, made by a pure function of the item, [`head::freeze`], read into a body's own
//! table, [`head::import`]; [`head::HeadSource`] is the seam the view reads heads through).
//! Workers can retain scratch capacity across tasks. Membership is local to one recorder.

pub mod cost;
mod dense_reads;
#[cfg(test)]
mod dense_reads_tests;
#[cfg(test)]
mod enter_once_tests;
#[cfg(test)]
mod failed_once_tests;
#[cfg(test)]
mod field_default_keys_tests;
#[cfg(test)]
mod fn_text_tests;
pub mod goals;
pub mod head;
#[cfg(test)]
pub(crate) mod head_tests;
#[cfg(test)]
mod local_fns_tests;
pub mod owned_reads;
#[cfg(test)]
mod owned_reads_tests;
pub mod recorder;
#[cfg(test)]
mod recorder_tests;
#[cfg(test)]
mod receiver_freeze_tests;
pub mod seeds;
pub mod task;
pub mod view;
