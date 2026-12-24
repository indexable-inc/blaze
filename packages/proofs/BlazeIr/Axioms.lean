import BlazeIr.Rules
import BlazeIr.Vectors

/-! No axiom beside the three of Lean's library. `bv_decide` would add one that trusts compiled code. -/

namespace BlazeIr

theorem checked :
    (∀ r ∈ table, ∀ w, Word w → r.Holds w) ∧ (∀ r ∈ planted, ∃ w, Word w ∧ ¬ r.Holds w) ∧
    (∀ op ∈ commutative, ∀ {w} (a b : BitVec w), op.eval a b = op.eval b a) ∧
    (∀ op ∈ boolean, ∀ {w} (a b v : BitVec w), op.eval a b = some v → v = 0#w ∨ v = 1#w) :=
  ⟨table_holds, planted_refused, commutes, boolean_values⟩

theorem vectors_checked :
    (∀ r ∈ vectorTable ++ inverses, ∀ w, Word w → r.Holds w) ∧ (∀ r ∈ vectorPlanted, ∃ w, Word w ∧ ¬ r.Holds w) ∧
    (∀ {w} (a b v : BitVec w), Op.eq.eval a b = some v ∨ Op.gt.eval a b = some v → Mask v) ∧
    (∀ {w} {a b : BitVec w}, Mask a → Mask b → Mask (a &&& b) ∧ Mask (a ||| b) ∧ Mask (a ^^^ b)) ∧
    (∀ {w} {a : BitVec w}, Mask a → ∀ at_ n, at_ + n ≤ w → Mask (a.extractLsb' at_ n)) :=
  ⟨fun r h => (List.mem_append.1 h).elim (vectorTable_holds r) (inverses_holds r), vectorPlanted_refused, compared,
    masks_closed, mask_narrow⟩

/-- info: 'BlazeIr.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

/-- info: 'BlazeIr.vectors_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vectors_checked

end BlazeIr
