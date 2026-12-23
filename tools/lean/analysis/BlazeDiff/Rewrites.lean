/-
Each fast_math rewrite of `blaze_diff::simplify::REWRITES` as a statement over the reals:
wherever the left side matches, the term means what the right side means, under the rewrite's
`requires`. `Rewrite.AllSound` has one field per statement; BlazeDiff/RewriteProofs.lean gives
its one value, so a rewrite added without a proof does not build.

Nothing is stated for the exact rewrites: they claim equal IEEE 754 bits, which is not a claim
about the reals; the crate's bit-exact tests hold them. They are: mul-one, div-one, add-minus-zero, sub-zero, neg-neg, mul-minus-one, div-minus-one, sub-as-add, add-neg-as-sub, neg-out-of-mul, neg-out-of-dividend, neg-out-of-divisor, commute-add, commute-mul, double, abs-neg, abs-abs, select-true, select-false, select-same, not-not.
-/
import BlazeDiff.Expr

namespace BlazeDiff.Rewrite

/-- `add-zero`: `a + 0` is `a` (a value that is not -0.0). -/
def add_zero : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (Expr.bin .add a (Expr.const (0 : ℝ))).eval env = a.eval env

/-- `mul-zero`: `a * 0` is `0` (a finite value). -/
def mul_zero : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (Expr.bin .mul a (Expr.const (0 : ℝ))).eval env = (Expr.const (0 : ℝ)).eval env

/-- `zero-div`: `0 / a` is `0` (finite values, a divisor that is not 0). -/
def zero_div : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    a.eval env ≠ (0 : ℝ) →
    (Expr.bin .div (Expr.const (0 : ℝ)) a).eval env = (Expr.const (0 : ℝ)).eval env

/-- `sub-self`: `a - a` is `0` (a finite value). -/
def sub_self : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (Expr.bin .sub a a).eval env = (Expr.const (0 : ℝ)).eval env

/-- `div-self`: `a / a` is `1` (finite values, a divisor that is not 0). -/
def div_self : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    a.eval env ≠ (0 : ℝ) →
    (Expr.bin .div a a).eval env = (Expr.const (1 : ℝ)).eval env

/-- `mul-div-cancel`: `a * b / b` is `a` (finite values, a divisor that is not 0). -/
def mul_div_cancel : Prop :=
  ∀ (env : ℕ → ℝ) (a b : Expr),
    b.eval env ≠ (0 : ℝ) →
    (Expr.bin .div (Expr.bin .mul a b) b).eval env = a.eval env

/-- `div-mul-cancel`: `a / b * b` is `a` (finite values, a divisor that is not 0). -/
def div_mul_cancel : Prop :=
  ∀ (env : ℕ → ℝ) (a b : Expr),
    b.eval env ≠ (0 : ℝ) →
    (Expr.bin .mul (Expr.bin .div a b) b).eval env = a.eval env

/-- `assoc-add`: `a + b + c` is `a + (b + c)` (finite values, no rounding). -/
def assoc_add : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    (Expr.bin .add (Expr.bin .add a b) c).eval env = (Expr.bin .add a (Expr.bin .add b c)).eval env

/-- `assoc-add-back`: `a + (b + c)` is `a + b + c` (finite values, no rounding). -/
def assoc_add_back : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    (Expr.bin .add a (Expr.bin .add b c)).eval env = (Expr.bin .add (Expr.bin .add a b) c).eval env

/-- `assoc-mul`: `a * b * c` is `a * (b * c)` (finite values, no rounding). -/
def assoc_mul : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    (Expr.bin .mul (Expr.bin .mul a b) c).eval env = (Expr.bin .mul a (Expr.bin .mul b c)).eval env

/-- `assoc-mul-back`: `a * (b * c)` is `a * b * c` (finite values, no rounding). -/
def assoc_mul_back : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    (Expr.bin .mul a (Expr.bin .mul b c)).eval env = (Expr.bin .mul (Expr.bin .mul a b) c).eval env

/-- `factor`: `a * c + b * c` is `(a + b) * c` (finite values, no rounding). -/
def factor : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    (Expr.bin .add (Expr.bin .mul a c) (Expr.bin .mul b c)).eval env = (Expr.bin .mul (Expr.bin .add a b) c).eval env

/-- `factor-sub`: `a * c - b * c` is `(a - b) * c` (finite values, no rounding). -/
def factor_sub : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    (Expr.bin .sub (Expr.bin .mul a c) (Expr.bin .mul b c)).eval env = (Expr.bin .mul (Expr.bin .sub a b) c).eval env

/-- `common-divisor`: `a / c + b / c` is `(a + b) / c` (finite values, a divisor that is not 0). -/
def common_divisor : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    c.eval env ≠ (0 : ℝ) →
    (Expr.bin .add (Expr.bin .div a c) (Expr.bin .div b c)).eval env = (Expr.bin .div (Expr.bin .add a b) c).eval env

/-- `common-divisor-sub`: `a / c - b / c` is `(a - b) / c` (finite values, a divisor that is not 0). -/
def common_divisor_sub : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    c.eval env ≠ (0 : ℝ) →
    (Expr.bin .sub (Expr.bin .div a c) (Expr.bin .div b c)).eval env = (Expr.bin .div (Expr.bin .sub a b) c).eval env

/-- `mul-of-quotient`: `a * (b / c)` is `a * b / c` (finite values, a divisor that is not 0). -/
def mul_of_quotient : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    c.eval env ≠ (0 : ℝ) →
    (Expr.bin .mul a (Expr.bin .div b c)).eval env = (Expr.bin .div (Expr.bin .mul a b) c).eval env

/-- `quotient-of-quotient`: `a / b / c` is `a / (b * c)` (finite values, a divisor that is not 0). -/
def quotient_of_quotient : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    b.eval env ≠ (0 : ℝ) →
    c.eval env ≠ (0 : ℝ) →
    (Expr.bin .div (Expr.bin .div a b) c).eval env = (Expr.bin .div a (Expr.bin .mul b c)).eval env

/-- `sub-of-quotient`: `a - b / c` is `(a * c - b) / c` (finite values, a divisor that is not 0). -/
def sub_of_quotient : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    c.eval env ≠ (0 : ℝ) →
    (Expr.bin .sub a (Expr.bin .div b c)).eval env = (Expr.bin .div (Expr.bin .sub (Expr.bin .mul a c) b) c).eval env

/-- `mul-reciprocal`: `a * (1 / b)` is `a / b` (finite values, a divisor that is not 0). -/
def mul_reciprocal : Prop :=
  ∀ (env : ℕ → ℝ) (a b : Expr),
    b.eval env ≠ (0 : ℝ) →
    (Expr.bin .mul a (Expr.bin .div (Expr.const (1 : ℝ)) b)).eval env = (Expr.bin .div a b).eval env

/-- `pythagoras`: `sin(a) * sin(a) + cos(a) * cos(a)` is `1` (a finite value). -/
def pythagoras : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (Expr.bin .add (Expr.bin .mul (Expr.un .sin a) (Expr.un .sin a)) (Expr.bin .mul (Expr.un .cos a) (Expr.un .cos a))).eval env = (Expr.const (1 : ℝ)).eval env

/-- `ln-exp`: `ln(exp(a))` is `a` (a finite value whose `exp` is finite). -/
def ln_exp : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (Expr.un .ln (Expr.un .exp a)).eval env = a.eval env

/-- `exp-sum`: `exp(a) * exp(b)` is `exp(a + b)` (finite values, no rounding). -/
def exp_sum : Prop :=
  ∀ (env : ℕ → ℝ) (a b : Expr),
    (Expr.bin .mul (Expr.un .exp a) (Expr.un .exp b)).eval env = (Expr.un .exp (Expr.bin .add a b)).eval env

/-- `powi-two`: `powi(a, 2)` is `a * a` (finite values, no rounding). -/
def powi_two : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (Expr.powi (Blaze.Scalar.lit .I32 2) a).eval env = (Expr.bin .mul a a).eval env

/-- `powi-one`: `powi(a, 1)` is `a` (finite values, no rounding). -/
def powi_one : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (Expr.powi (Blaze.Scalar.lit .I32 1) a).eval env = a.eval env

/-- `powi-zero`: `powi(a, 0)` is `1` (a value that is not NaN). -/
def powi_zero : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (Expr.powi (Blaze.Scalar.lit .I32 0) a).eval env = (Expr.const (1 : ℝ)).eval env

/-- `fma`: `a * b + c` is `mul_add(a, b, c)` (finite values: the product is no longer rounded before the sum). -/
def fma : Prop :=
  ∀ (env : ℕ → ℝ) (a b c : Expr),
    (Expr.bin .add (Expr.bin .mul a b) c).eval env = (Expr.ter .mulAdd a b c).eval env

/-- `neg-of-difference`: `-(a - b)` is `b - a` (values that differ, or a zero whose sign does not matter). -/
def neg_of_difference : Prop :=
  ∀ (env : ℕ → ℝ) (a b : Expr),
    (Expr.un .neg (Expr.bin .sub a b)).eval env = (Expr.bin .sub b a).eval env

/-- `sqrt-squared`: `sqrt(a) * sqrt(a)` is `a` (a finite value that is not below 0). -/
def sqrt_squared : Prop :=
  ∀ (env : ℕ → ℝ) (a : Expr),
    (0 : ℝ) ≤ a.eval env →
    (Expr.bin .mul (Expr.un .sqrt a) (Expr.un .sqrt a)).eval env = a.eval env

/-- Every fast_math rewrite preserves the term's meaning over the reals. -/
structure AllSound : Prop where
  add_zero : BlazeDiff.Rewrite.add_zero
  mul_zero : BlazeDiff.Rewrite.mul_zero
  zero_div : BlazeDiff.Rewrite.zero_div
  sub_self : BlazeDiff.Rewrite.sub_self
  div_self : BlazeDiff.Rewrite.div_self
  mul_div_cancel : BlazeDiff.Rewrite.mul_div_cancel
  div_mul_cancel : BlazeDiff.Rewrite.div_mul_cancel
  assoc_add : BlazeDiff.Rewrite.assoc_add
  assoc_add_back : BlazeDiff.Rewrite.assoc_add_back
  assoc_mul : BlazeDiff.Rewrite.assoc_mul
  assoc_mul_back : BlazeDiff.Rewrite.assoc_mul_back
  factor : BlazeDiff.Rewrite.factor
  factor_sub : BlazeDiff.Rewrite.factor_sub
  common_divisor : BlazeDiff.Rewrite.common_divisor
  common_divisor_sub : BlazeDiff.Rewrite.common_divisor_sub
  mul_of_quotient : BlazeDiff.Rewrite.mul_of_quotient
  quotient_of_quotient : BlazeDiff.Rewrite.quotient_of_quotient
  sub_of_quotient : BlazeDiff.Rewrite.sub_of_quotient
  mul_reciprocal : BlazeDiff.Rewrite.mul_reciprocal
  pythagoras : BlazeDiff.Rewrite.pythagoras
  ln_exp : BlazeDiff.Rewrite.ln_exp
  exp_sum : BlazeDiff.Rewrite.exp_sum
  powi_two : BlazeDiff.Rewrite.powi_two
  powi_one : BlazeDiff.Rewrite.powi_one
  powi_zero : BlazeDiff.Rewrite.powi_zero
  fma : BlazeDiff.Rewrite.fma
  neg_of_difference : BlazeDiff.Rewrite.neg_of_difference
  sqrt_squared : BlazeDiff.Rewrite.sqrt_squared

end BlazeDiff.Rewrite
