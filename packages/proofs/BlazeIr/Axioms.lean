import BlazeIr.Rules

/-! No axiom beside the three of Lean's library. `bv_decide` would add one that trusts compiled code. -/

namespace BlazeIr

theorem checked :
    (∀ r ∈ table, ∀ w, Word w → r.Holds w) ∧ (∀ r ∈ planted, ∃ w, Word w ∧ ¬ r.Holds w) ∧
    (∀ op ∈ commutative, ∀ {w} (a b : BitVec w), op.eval a b = op.eval b a) ∧
    (∀ op ∈ boolean, ∀ {w} (a b v : BitVec w), op.eval a b = some v → v = 0#w ∨ v = 1#w) :=
  ⟨table_holds, planted_refused, commutes, boolean_values⟩

/-- info: 'BlazeIr.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

end BlazeIr
