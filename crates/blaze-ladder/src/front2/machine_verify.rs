//! Front-end driver bridging parsed & lowered `machine Name { ... }` items (`blaze-zir`)
//! to `blaze-typeck::rules::machine_check` -> `blaze-machine::{MachineGraph, myhill_nerode, buchi}`.
//!
//! Pure sans-IO, zero `core::fmt`, zero `as` casts, zero `unsafe`, bounded by
//! `MAX_GRAPH_STATES` and `MAX_MINIMIZE_EDGES` (Rule 18).

#![blaze::sans_io]

use blaze_zir::body::form::BadRow;
use blaze_zir::body::{Cfg, CfgAnswer, Edition, TextAt, ZirBodyView, lower_signature};
use blaze_own::Alloc;
use blaze_typeck::Name;
use blaze_typeck::machine_check::{
    MachineCheckError, MachineFairnessSpec, MachineSpec, MachineStateSpec, MachineTransitionSpec,
    TransitionTarget, VerifiedMachine, check_machine_spec,
};
use blaze_machine::{FixedVec, HandleOp, HandleSlot, MAX_GRAPH_STATES, MAX_MINIMIZE_EDGES};

/// Default bounded cancellation cleanup step budget for lowered `machine` items.
pub const DEFAULT_MACHINE_GRACE_STEPS: u32 = 16;

/// Typed error returned when lowering or verifying a `machine Name { ... }` item in `front2`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum MachineFrontError {
    /// Lowered signature did not contain a `machine` item.
    NotAMachine,
    /// Lowering needed an unanswered `#[cfg]` atom.
    CfgNeeded,
    /// Malformed lowered column row.
    BadRow(BadRow),
    /// Invalid source range while inspecting an attribute or state token.
    TextAt(TextAt),
    /// Invalid handle slot or multiple handle operations on one transition.
    InvalidHandleAttr,
    /// Machine exceeded `MAX_GRAPH_STATES` or `MAX_MINIMIZE_EDGES`.
    BoundExceeded,
    /// Machine failed `MachineGraph` / `myhill_nerode` / `buchi` compile-time verification.
    Verify(MachineCheckError),
}

impl From<BadRow> for MachineFrontError {
    #[inline]
    fn from(err: BadRow) -> Self {
        Self::BadRow(err)
    }
}

impl From<TextAt> for MachineFrontError {
    #[inline]
    fn from(err: TextAt) -> Self {
        Self::TextAt(err)
    }
}

impl From<MachineCheckError> for MachineFrontError {
    #[inline]
    fn from(err: MachineCheckError) -> Self {
        Self::Verify(err)
    }
}

/// Parses a decimal slot index inside attribute arguments like `(0)` or `( 3 )`.
fn parse_slot_arg(raw: &str) -> Option<HandleSlot> {
    let inner = raw.trim().strip_prefix('(')?.strip_suffix(')')?.trim();
    if inner.is_empty() {
        return None;
    }
    let mut val: u16 = 0;
    for &b in inner.as_bytes() {
        if !b.is_ascii_digit() {
            return None;
        }
        val = val.checked_mul(10)?.checked_add(u16::from(b - b'0'))?;
        if val >= u16::from(HandleSlot::MAX_SLOTS) {
            return None;
        }
    }
    u8::try_from(val).ok().map(HandleSlot)
}

/// Strips optional `blaze::` tool prefix from a lowered attribute path.
#[inline]
fn attr_leaf(path: &str) -> &str {
    let trimmed = path.trim();
    match trimmed.split_once("::") {
        Some((tool, rest)) if tool.trim() == "blaze" => rest.trim(),
        Some(_) | None => trimmed,
    }
}

struct LoweredStateMeta {
    name: Name,
    is_entry: bool,
    is_loop: bool,
    is_terminal: bool,
    is_accepting: bool,
    tr_start: usize,
    tr_len: usize,
}

/// Verifies an already-lowered `machine Name { ... }` signature [`ZirBodyView`] via `blaze-typeck` ->
/// `blaze-machine` (`MachineGraph` + `myhill_nerode` + `buchi`), returning a Rule-74
/// [`VerifiedMachine`] proof witness on success.
pub fn verify_lowered_machine(view: &ZirBodyView<'_>) -> Result<VerifiedMachine, MachineFrontError> {
    let Some(item) = view.machine_item()? else {
        return Err(MachineFrontError::NotAMachine);
    };

    let machine_name = match item.name {
        Some(n) => Name(view.name(n)?),
        None => Name::of("Machine"),
    };

    let state_rows = view.rows(item.states)?;
    if state_rows.len() > MAX_GRAPH_STATES {
        return Err(MachineFrontError::BoundExceeded);
    }

    let name_done = Name::of("Done");
    let name_fail = Name::of("Fail");
    let name_abandon = Name::of("Abandon");

    let mut metas: FixedVec<LoweredStateMeta, MAX_GRAPH_STATES> = FixedVec::new();
    let mut all_transitions: FixedVec<MachineTransitionSpec, MAX_MINIMIZE_EDGES> = FixedVec::new();

    for (idx, &row) in state_rows.iter().enumerate() {
        let st = view.machine_state(row)?;
        let st_name = Name(view.name(st.name)?);

        let mut is_entry = false;
        let mut is_loop = false;
        let mut is_accepting = false;
        let mut explicit_terminal = false;

        for &attr_row in view.rows(st.attrs)? {
            let attr = view.attr(attr_row)?;
            let path = view.text_at(attr.path)?;
            match attr_leaf(path) {
                "entry" => is_entry = true,
                "loop" => is_loop = true,
                "accept" => is_accepting = true,
                "terminal" => explicit_terminal = true,
                _ => {}
            }
        }

        // Distinguish `state Closed;` (declared absorbing terminal) from `state Stuck {}`
        // (non-terminal dead state with empty braces, which must be refused at compile time).
        let offset = u32::try_from(idx).map_err(|_| MachineFrontError::BoundExceeded)?;
        let row_idx = item.states.start.checked_add(offset).ok_or(MachineFrontError::BoundExceeded)?;
        let decl_semicolon_terminal = view.text_at(view.row_range(row_idx)?)?.trim_end().ends_with(';');
        let is_terminal = explicit_terminal || decl_semicolon_terminal;

        let tr_start = all_transitions.len();
        for &tr_row in view.rows(st.transitions)? {
            let tr = view.machine_transition(tr_row)?;
            let event = Name(view.name(tr.event)?);
            let target_raw = Name(view.name(tr.target)?);
            let target = if target_raw == name_done {
                TransitionTarget::Done
            } else if target_raw == name_fail {
                TransitionTarget::Fail
            } else if target_raw == name_abandon {
                TransitionTarget::Abandon
            } else {
                TransitionTarget::State(target_raw)
            };

            let mut is_cancel = false;
            let mut handle_op = HandleOp::None;

            for &attr_row in view.rows(tr.attrs)? {
                let attr = view.attr(attr_row)?;
                let path = view.text_at(attr.path)?;
                let leaf = attr_leaf(path);
                is_cancel |= leaf == "cancel";
                let op: Option<fn(HandleSlot) -> HandleOp> = match leaf {
                    "open" => Some(HandleOp::Open),
                    "close" => Some(HandleOp::Close),
                    "transfer_out" => Some(HandleOp::TransferOut),
                    _ => None,
                };
                if let Some(op) = op {
                    if handle_op != HandleOp::None {
                        return Err(MachineFrontError::InvalidHandleAttr);
                    }
                    let args = view.text_at(attr.args)?;
                    handle_op = op(parse_slot_arg(args).ok_or(MachineFrontError::InvalidHandleAttr)?);
                }
            }

            if all_transitions
                .push(MachineTransitionSpec { event, target, is_cancel, handle_op })
                .is_err()
            {
                return Err(MachineFrontError::BoundExceeded);
            }
        }
        let tr_len = all_transitions.len().saturating_sub(tr_start);

        if metas
            .push(LoweredStateMeta {
                name: st_name,
                is_entry,
                is_loop,
                is_terminal,
                is_accepting,
                tr_start,
                tr_len,
            })
            .is_err()
        {
            return Err(MachineFrontError::BoundExceeded);
        }
    }

    let tr_slice = all_transitions.as_slice();
    let mut state_specs: FixedVec<MachineStateSpec<'_>, MAX_GRAPH_STATES> = FixedVec::new();
    for m in metas.as_slice() {
        let trs = tr_slice
            .get(m.tr_start..m.tr_start.saturating_add(m.tr_len))
            .ok_or(MachineFrontError::BoundExceeded)?;
        if state_specs
            .push(MachineStateSpec {
                name: m.name,
                is_entry: m.is_entry,
                is_loop: m.is_loop,
                is_terminal: m.is_terminal,
                is_accepting: m.is_accepting,
                initial_handles: 0,
                transitions: trs,
            })
            .is_err()
        {
            return Err(MachineFrontError::BoundExceeded);
        }
    }

    let fairness: &[MachineFairnessSpec] = &[];
    let spec = MachineSpec {
        name: machine_name,
        grace_max_steps: DEFAULT_MACHINE_GRACE_STEPS,
        states: state_specs.as_slice(),
        fairness,
    };
    check_machine_spec(&spec).map_err(MachineFrontError::Verify)
}

struct NoCfg;

impl Cfg for NoCfg {
    fn atom(&mut self, _name: &str, _value: Option<&str>) -> CfgAnswer {
        CfgAnswer::No
    }
}

/// Parses, lowers, and verifies a `machine Name { ... }` source item end-to-end through
/// `parser` -> `blaze-zir` -> `front2` -> `blaze-typeck` -> `blaze-machine`.
pub fn verify_machine_source(
    text: &str,
    alloc: Alloc<'_>,
) -> Result<VerifiedMachine, MachineFrontError> {
    let mut cfg = NoCfg;
    let lowered = lower_signature(text, Edition::E2024, &mut cfg, alloc)
        .map_err(|_| MachineFrontError::CfgNeeded)?;
    let view = lowered.view();
    verify_lowered_machine(&view)
}

#[cfg(test)]
mod tests {
    use super::{MachineCheckError, MachineFrontError, Name, verify_machine_source};

    #[test]
    fn front2_verifies_parsed_machine_end_to_end() {
        let h = blaze_own::testing::heap();
        let src = r#"
            machine Transport {
                #[entry]
                state Idle {
                    #[open(0)]
                    on Connect => Open,
                    on Abort => ClosedErr,
                }
                state Open {
                    #[close(0)]
                    on Finish => ClosedOk,
                    #[close(0)]
                    on Reset => ClosedErr,
                }
                state ClosedOk;
                state ClosedErr;
            }
        "#;
        let verified = crate::must_ok(
            verify_machine_source(src, h.alloc()), "valid parsed machine must verify end-to-end",
        );
        assert_eq!(verified.state_count(), 4);
        assert_eq!(verified.terminal_count(), 2);
        assert_eq!(verified.minimality().minimized_states(), 3);
    }

    #[test]
    fn front2_refuses_two_handle_operations_on_one_transition() {
        let h = blaze_own::testing::heap();
        let src = r#"
            machine Duplicate {
                #[entry]
                state Idle {
                    #[open(0)]
                    #[close(0)]
                    on Start => Closed,
                }
                state Closed;
            }
        "#;
        assert_eq!(verify_machine_source(src, h.alloc()), Err(MachineFrontError::InvalidHandleAttr));
    }

    #[test]
    fn front2_refuses_transition_leaving_terminal_state() {
        let h = blaze_own::testing::heap();
        let src = r#"
            machine BadTerminal {
                #[entry]
                state Idle {
                    on Close => Closed,
                }
                #[terminal]
                state Closed {
                    on Reopen => Idle,
                }
            }
        "#;
        assert_eq!(
            verify_machine_source(src, h.alloc()),
            Err(MachineFrontError::Verify(
                MachineCheckError::TransitionLeavingTerminalState { state: Name::of("Closed") }
            ))
        );
    }

    #[test]
    fn front2_refuses_empty_non_terminal_dead_state() {
        let h = blaze_own::testing::heap();
        let src = r#"
            machine DeadNonTerminal {
                #[entry]
                state Idle {
                    on Stall => Stuck,
                    on Finish => Closed,
                }
                state Stuck {}
                state Closed;
            }
        "#;
        assert_eq!(
            verify_machine_source(src, h.alloc()),
            Err(MachineFrontError::Verify(
                MachineCheckError::DeadNonTerminalState { state: Name::of("Stuck") }
            ))
        );
    }
}
