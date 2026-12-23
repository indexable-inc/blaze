/-
The operations of `blaze_diff::expr::Op`, in its order.
-/

namespace BlazeDiff

/-- A node's operation: `blaze_diff::expr::Op`. -/
inductive Op where
  | const
  | var
  | bool
  | add
  | sub
  | mul
  | div
  | neg
  | powi
  | powf
  | sqrt
  | exp
  | ln
  | sin
  | cos
  | tan
  | tanh
  | abs
  | min
  | max
  | mulAdd
  | lt
  | le
  | gt
  | ge
  | eq
  | ne
  | and
  | or
  | not
  | select
  deriving DecidableEq, Repr

namespace Op

/-- How many arguments a node of it has. -/
def arity : Op → Nat
  | .const => 0
  | .var => 0
  | .bool => 0
  | .add => 2
  | .sub => 2
  | .mul => 2
  | .div => 2
  | .neg => 1
  | .powi => 1
  | .powf => 2
  | .sqrt => 1
  | .exp => 1
  | .ln => 1
  | .sin => 1
  | .cos => 1
  | .tan => 1
  | .tanh => 1
  | .abs => 1
  | .min => 2
  | .max => 2
  | .mulAdd => 3
  | .lt => 2
  | .le => 2
  | .gt => 2
  | .ge => 2
  | .eq => 2
  | .ne => 2
  | .and => 2
  | .or => 2
  | .not => 1
  | .select => 3

/-- Whether a node of it is a float (a condition otherwise). -/
def isFloat : Op → Bool
  | .const => true
  | .var => true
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

end Op

end BlazeDiff
