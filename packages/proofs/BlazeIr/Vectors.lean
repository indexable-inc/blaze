import BlazeIr.Commands

/-!
# Every rewrite of vectors is right for all values

The same for `vector_rules.zig`. A rule speaks of one lane, and an operation on vectors does the same to each. The
operations `and`, `or`, `xor` and `not` on 128 bits do the same to lanes of every width (`bitwise_lanes`).

The matcher has two kinds of facts beside the lines: which vectors are masks, and which are constant. The function
`mask` in `vector_rules.zig` follows from `compared`, `masks_closed` and `mask_narrow`.
-/

namespace BlazeIr

prove_rules vectorTable "compiler/src/ir/opt/vector_rules.zig" "pub const table = .{" "};"
prove_rules inverses "compiler/src/ir/opt/vector_rules.zig" "pub const inverses = .{" "};"
refuse_rules vectorPlanted "compiler/src/ir/opt/vector_rules.zig" "const planted = .{" "};"

/-! ### Masks -/

/-- A lane that `m` in a rule stands for. -/
def Mask (a : BitVec w) : Prop := a = 0#w ∨ a = BitVec.allOnes w

/-- A comparison makes a mask. -/
theorem compared (a b v : BitVec w) (h : Op.eq.eval a b = some v ∨ Op.gt.eval a b = some v) : Mask v := by
  simp only [Op.eval, lane, Option.some.injEq] at h
  rcases h with rfl | rfl <;> split <;> simp [Mask]

/-- What `and`, `or` and `xor` make of two masks is one. -/
theorem masks_closed {a b : BitVec w} (ha : Mask a) (hb : Mask b) : Mask (a &&& b) ∧ Mask (a ||| b) ∧ Mask (a ^^^ b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [Mask]

/-- A mask is one for the shorter lanes in each of its lanes too. -/
theorem mask_narrow {a : BitVec w} (h : Mask a) (at_ n : Nat) (inside : at_ + n ≤ w) : Mask (a.extractLsb' at_ n) := by
  rcases h with rfl | rfl
  · exact .inl (by simp)
  · refine .inr ?_
    ext i hi
    simp [show at_ + i < w by omega]

/-- The operations on bits do to each lane what they do to the whole. -/
theorem bitwise_lanes (a b : BitVec w) (at_ n : Nat) (inside : at_ + n ≤ w) :
    (a &&& b).extractLsb' at_ n = a.extractLsb' at_ n &&& b.extractLsb' at_ n ∧
    (a ||| b).extractLsb' at_ n = a.extractLsb' at_ n ||| b.extractLsb' at_ n ∧
    (a ^^^ b).extractLsb' at_ n = a.extractLsb' at_ n ^^^ b.extractLsb' at_ n ∧
    (~~~a).extractLsb' at_ n = ~~~a.extractLsb' at_ n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;> simp [show at_ + i < w by omega]

end BlazeIr
