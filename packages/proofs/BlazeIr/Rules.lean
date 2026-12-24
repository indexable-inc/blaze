import BlazeIr.Commands

/-!
# Every rewrite of words is right for all values

`table` holds the lines of `rules.zig` as the compiler has them. `table_holds` proves each of them at 8, 16, 32
and 64 bits. The compiler applies them to words of 64 bits. A line that is added there without a proof is an
error here, which names the line and, where a search finds one, values that refute it.

`planted_refused` is the other direction: each wrong rule that the test in `rules.zig` plants is refuted here.
-/

namespace BlazeIr

prove_rules table "compiler/src/ir/opt/rules.zig" "pub const table = .{" "};"
refuse_rules planted "compiler/src/ir/opt/rules.zig" "test \"a wrong right side or guard" "}) |bad|"

/-! ### What the matcher relies on -/

/-- The matcher tries both orders of the operands of these. `Compare.lean` checks that `Op.isCommutative` names
no other. -/
def commutative : List Op := [.add, .mul, .umulh, .smulh, .adds_c, .bit_and, .bit_or, .bit_xor, .cmp_eq, .cmp_ne]

theorem commutes : ∀ op ∈ commutative, ∀ {w} (a b : BitVec w), op.eval a b = op.eval b a := by
  intro op h w a b
  simp only [commutative, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Op.eval, Option.some.injEq]
  case _ => exact BitVec.add_comm ..
  case _ => exact BitVec.mul_comm ..
  case _ => rw [BitVec.mul_comm]
  case _ => rw [BitVec.mul_comm]
  case _ =>
    simp only [flag, BitVec.lt_def, BitVec.toNat_add]
    have := a.isLt; have := b.isLt
    by_cases c : a.toNat + b.toNat < 2 ^ w
    · simp [Nat.mod_eq_of_lt c, Nat.add_comm b.toNat, show ¬ a.toNat + b.toNat < a.toNat by omega, show ¬ a.toNat + b.toNat < b.toNat by omega]
    · have cut : (a.toNat + b.toNat) % 2 ^ w = a.toNat + b.toNat - 2 ^ w := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.add_comm b.toNat, cut]
      simp [show a.toNat + b.toNat - 2 ^ w < a.toNat by omega, show a.toNat + b.toNat - 2 ^ w < b.toNat by omega]
  case _ => exact BitVec.and_comm ..
  case _ => exact BitVec.or_comm ..
  case _ => exact BitVec.xor_comm ..
  case _ => simp only [flag, eq_comm]
  case _ => simp only [flag, ne_comm]

/-- `f` in a rule matches the results of these. `Compare.lean` checks that `isBool` in `rules.zig` names no other. -/
def boolean : List Op := [.adds_c, .subs_b, .cmp_eq, .cmp_ne, .cmp_lt, .cmp_le, .cmp_ult, .cmp_ule]

theorem boolean_values : ∀ op ∈ boolean, ∀ {w} (a b v : BitVec w), op.eval a b = some v → v = 0#w ∨ v = 1#w := by
  intro op h w a b v
  simp only [boolean, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Op.eval, flag, Option.some.injEq] <;> intro h <;> subst h <;> split <;> simp

/-- The other values that `isBool` accepts: a mask of one bit, and a choice between two such values. -/
theorem boolean_mask {w} (W : Word w) (a : BitVec w) : a &&& 1#w = 0#w ∨ a &&& 1#w = 1#w := by
  have := W.least
  have small : (1#w).toNat = 1 := by simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : w ≠ 0))]
  have : (a &&& 1#w).toNat = a.toNat % 2 := by rw [BitVec.toNat_and, small, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one a.toNat with h | h
  · exact .inl (BitVec.eq_of_toNat_eq (by simp [this, h]))
  · exact .inr (BitVec.eq_of_toNat_eq (by rw [this, h, small]))

end BlazeIr
