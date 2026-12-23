/-
Each operation's derivative rule: `blaze_diff::diff::RULES`.
-/
import BlazeDiff.Template

noncomputable section

namespace BlazeDiff.Rules

/-- Whether the operation has a rule: a float operation but `const` and `var`. -/
def hasRule : Op → Bool
  | .const => false
  | .var => false
  | .bool => false
  | .add => true
  | .sub => true
  | .mul => true
  | .div => true
  | .neg => true
  | .powi => true
  | .powf => true
  | .sqrt => true
  | .exp => true
  | .ln => true
  | .sin => true
  | .cos => true
  | .tan => true
  | .tanh => true
  | .abs => true
  | .min => true
  | .max => true
  | .mulAdd => true
  | .lt => false
  | .le => false
  | .gt => false
  | .ge => false
  | .eq => false
  | .ne => false
  | .and => false
  | .or => false
  | .not => false
  | .select => true

/-- A ruled operation of one argument that is not `powi` (which carries its exponent). -/
def unary : Op → Bool
  | .const => false
  | .var => false
  | .bool => false
  | .add => false
  | .sub => false
  | .mul => false
  | .div => false
  | .neg => true
  | .powi => false
  | .powf => false
  | .sqrt => true
  | .exp => true
  | .ln => true
  | .sin => true
  | .cos => true
  | .tan => true
  | .tanh => true
  | .abs => true
  | .min => false
  | .max => false
  | .mulAdd => false
  | .lt => false
  | .le => false
  | .gt => false
  | .ge => false
  | .eq => false
  | .ne => false
  | .and => false
  | .or => false
  | .not => false
  | .select => false

/-- A ruled operation of two arguments. -/
def binary : Op → Bool
  | .const => false
  | .var => false
  | .bool => false
  | .add => true
  | .sub => true
  | .mul => true
  | .div => true
  | .neg => false
  | .powi => false
  | .powf => true
  | .sqrt => false
  | .exp => false
  | .ln => false
  | .sin => false
  | .cos => false
  | .tan => false
  | .tanh => false
  | .abs => false
  | .min => true
  | .max => true
  | .mulAdd => false
  | .lt => false
  | .le => false
  | .gt => false
  | .ge => false
  | .eq => false
  | .ne => false
  | .and => false
  | .or => false
  | .not => false
  | .select => false

/-- The node's derivative, as a template; `P.lit 0` for an operation without a rule. -/
def tangent : Op → P
  | .const => (P.lit (0 : ℝ))
  | .var => (P.lit (0 : ℝ))
  | .bool => (P.lit (0 : ℝ))
  | .add => (P.add (P.t .s0) (P.t .s1))
  | .sub => (P.sub (P.t .s0) (P.t .s1))
  | .mul => (P.add (P.mul (P.t .s0) (P.a .s1)) (P.mul (P.a .s0) (P.t .s1)))
  | .div => (P.div (P.sub (P.t .s0) (P.mul P.out (P.t .s1))) (P.a .s1))
  | .neg => (P.neg (P.t .s0))
  | .powi => (P.mul (P.t .s0) (P.mul P.exponent P.powiDown))
  | .powf => (P.add (P.mul (P.t .s0) (P.mul (P.a .s1) (P.powf (P.a .s0) (P.sub (P.a .s1) (P.lit (1 : ℝ)))))) (P.mul (P.t .s1) (P.mul P.out (P.call .ln (P.a .s0)))))
  | .sqrt => (P.sel .eq (P.a .s0) (P.lit (0 : ℝ)) (P.mul P.choice (P.t .s0)) (P.div (P.t .s0) (P.mul (P.lit (2 : ℝ)) P.out)))
  | .exp => (P.mul (P.t .s0) P.out)
  | .ln => (P.div (P.t .s0) (P.a .s0))
  | .sin => (P.mul (P.t .s0) (P.call .cos (P.a .s0)))
  | .cos => (P.neg (P.mul (P.t .s0) (P.call .sin (P.a .s0))))
  | .tan => (P.mul (P.t .s0) (P.add (P.lit (1 : ℝ)) (P.mul P.out P.out)))
  | .tanh => (P.mul (P.t .s0) (P.sub (P.lit (1 : ℝ)) (P.mul P.out P.out)))
  | .abs => (P.mul (P.t .s0) (P.sel .gt (P.a .s0) (P.lit (0 : ℝ)) (P.lit (1 : ℝ)) (P.sel .lt (P.a .s0) (P.lit (0 : ℝ)) (P.lit (-1 : ℝ)) P.choice)))
  | .min => (P.sel .lt (P.a .s0) (P.a .s1) (P.t .s0) (P.sel .lt (P.a .s1) (P.a .s0) (P.t .s1) (P.add (P.mul P.choice (P.t .s0)) (P.mul (P.sub (P.lit (1 : ℝ)) P.choice) (P.t .s1)))))
  | .max => (P.sel .gt (P.a .s0) (P.a .s1) (P.t .s0) (P.sel .gt (P.a .s1) (P.a .s0) (P.t .s1) (P.add (P.mul P.choice (P.t .s0)) (P.mul (P.sub (P.lit (1 : ℝ)) P.choice) (P.t .s1)))))
  | .mulAdd => (P.add (P.add (P.mul (P.t .s0) (P.a .s1)) (P.mul (P.a .s0) (P.t .s1))) (P.t .s2))
  | .lt => (P.lit (0 : ℝ))
  | .le => (P.lit (0 : ℝ))
  | .gt => (P.lit (0 : ℝ))
  | .ge => (P.lit (0 : ℝ))
  | .eq => (P.lit (0 : ℝ))
  | .ne => (P.lit (0 : ℝ))
  | .and => (P.lit (0 : ℝ))
  | .or => (P.lit (0 : ℝ))
  | .not => (P.lit (0 : ℝ))
  | .select => (P.selCond (P.t .s1) (P.t .s2))

/-- Where the rule holds; `everywhere` for an operation without a rule. -/
def domain : Op → Domain
  | .const => .everywhere
  | .var => .everywhere
  | .bool => .everywhere
  | .add => .everywhere
  | .sub => .everywhere
  | .mul => .everywhere
  | .div => .divisorNonZero
  | .neg => .everywhere
  | .powi => .powiBase
  | .powf => .argPositive
  | .sqrt => .argPositive
  | .exp => .everywhere
  | .ln => .argPositive
  | .sin => .everywhere
  | .cos => .everywhere
  | .tan => .awayFromPoles
  | .tanh => .everywhere
  | .abs => .argNonZero
  | .min => .argsDiffer
  | .max => .argsDiffer
  | .mulAdd => .everywhere
  | .lt => .everywhere
  | .le => .everywhere
  | .gt => .everywhere
  | .ge => .everywhere
  | .eq => .everywhere
  | .ne => .everywhere
  | .and => .everywhere
  | .or => .everywhere
  | .not => .everywhere
  | .select => .everywhere

/-- Where the operation has no derivative, when it has such a point. -/
def kink : Op → Option KinkAt
  | .const => none
  | .var => none
  | .bool => none
  | .add => none
  | .sub => none
  | .mul => none
  | .div => none
  | .neg => none
  | .powi => none
  | .powf => none
  | .sqrt => some .value
  | .exp => none
  | .ln => none
  | .sin => none
  | .cos => none
  | .tan => none
  | .tanh => none
  | .abs => some .value
  | .min => some .value
  | .max => some .value
  | .mulAdd => none
  | .lt => none
  | .le => none
  | .gt => none
  | .ge => none
  | .eq => none
  | .ne => none
  | .and => none
  | .or => none
  | .not => none
  | .select => some .condition

end BlazeDiff.Rules

end
