//! Work budgets for runs of consecutive bodies.

/// Threshold in predicted bytes above which a body is always scheduled in its own single-body
/// work item in the dynamic LPT work-stealing queue (so no two medium/heavy bodies can ever
/// serialize on one core).
const SINGLE_BODY_BYTES: u64 = 1024;

/// Maximum number of consecutive tiny bodies (`< SINGLE_BODY_BYTES`) of the same member group
/// grouped into one tiny work-stealing batch, and the predicted byte cap on such a batch.
pub const TINY_BATCH_MAX: usize = 4;
const TINY_BATCH_BYTES: u64 = 1024;

/// Take one run from the prepared order. A batch inherits its first body's demand
/// and member, so neither may change before the next run.
pub fn batch_len(bodies: impl Iterator<Item = (u32, bool, u64)>, limit: usize) -> usize {
    let mut bodies = bodies.take(limit);
    let Some((group, reachable, mut cost)) = bodies.next() else { return 0 };
    let mut len = 1;
    if cost < SINGLE_BODY_BYTES {
        for (member, demand, next) in bodies {
            if member != group || demand != reachable || next >= SINGLE_BODY_BYTES || cost.saturating_add(next) > TINY_BATCH_BYTES {
                break;
            }
            cost += next;
            len += 1;
        }
    }
    len
}

#[cfg(test)]
mod tests {
    use super::{TINY_BATCH_MAX, batch_len};

    #[test]
    fn tiny_batches_do_not_cross_demand_classes() {
        let bodies = [(0, false, 256), (0, false, 256), (0, true, 256), (0, false, 256), (1, false, 256)];
        assert_eq!(batch_len(bodies.iter().copied(), TINY_BATCH_MAX), 2);
        assert_eq!(batch_len(bodies[2..].iter().copied(), TINY_BATCH_MAX), 1);
        assert_eq!(batch_len(bodies[3..].iter().copied(), TINY_BATCH_MAX), 1);
        assert_eq!(batch_len(bodies.iter().copied(), 1), 1);
    }
}
