import Blaze.Auto
import BlazeModel.blaze_core.wait.reaping.a_reaped_child_is_reported
import BlazeModel.blaze_core.world.clock.a_timer_never_fires_early
import BlazeModel.blaze_core.wait.retry.a_retry_waits_what_is_left
import Blaze.VecAuto

-- closed by `blaze_auto`: 32 cases (2 Bool, 3 Option), each closed by `simp`; the opaque `no_child` is never reached.
example : blaze_core.wait.reaping.a_reaped_child_is_reported.spec.statement := by
  blaze_auto

-- closed by `blaze_auto`: vcgen and grind; `Scalar.saturating_add` from the library set.
example : blaze_core.world.clock.a_timer_never_fires_early.spec.statement := by
  blaze_auto

-- closed by `blaze_auto`: split on `deadline`; `vcgen`, then the whole simp set (the `Duration` comparisons) and grind.
example : blaze_core.wait.retry.a_retry_waits_what_is_left.spec.statement := by
  blaze_auto
