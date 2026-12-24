import BlazeIr.Table
import BlazeIr.Lemmas

/-!
# The commands that prove a table of the compiler, and refute what its tests plant
-/

open Lean Elab Command

namespace BlazeIr

/-! ### Looking for values that refute a rule -/

/-- Words around the ends, the sign and the counts of shifts. -/
def corners (w : Nat) : List (BitVec w) :=
  [0, 1, 2, 3, 5, w / 2, w - 1, w, 2 ^ (w / 2) - 1, 2 ^ (w / 2), 2 ^ (w - 1) - 1, 2 ^ (w - 1), 2 ^ w - 2, 2 ^ w - 1].map (BitVec.ofNat w)

def Term.uses (l : Leaf) : Term → Bool
  | .leaf k => l == k || (l == .x && (k == .f || k == .m))
  | .op _ a b | .address a b => a.uses l || b.uses l
  | .select a b c | .gep a b c => a.uses l || b.uses l || c.uses l
  | .low _ a | .not a => a.uses l

def Rule.refutes (r : Rule) (e : Env w) : Bool :=
  decide (r.applies e) && match r.lhs.eval e with
    | none => false
    | some v => r.rhs.eval e != some v

/-- Values among the corners and those `near` for which the right side is not what the left side was. -/
def Rule.refuted (r : Rule) (w : Nat) (near : List Nat := []) : Option (Env w) := Id.run do
  let of := fun l => if r.lhs.uses l then corners w ++ near.map (BitVec.ofNat w) else [0#w]
  for A in of .A do for B in of .B do for C in of .C do
    for z in of .z do for y in of .y do for x in of .x do
      let e : Env w := ⟨x, y, z, A, B, C⟩
      if r.refutes e then return some e
  return none

def widths := [8, 16, 32, 64]

/-- The width, the values and what they give, for the reader. -/
def Rule.shown (r : Rule) (e : Env w) : String :=
  let value := fun (v : BitVec w) => s!"0x{String.ofList (Nat.toDigits 16 v.toNat)}"
  let result := fun | some v => value v | none => "no value"
  let letters := [("x", Leaf.x, e.x), ("y", .y, e.y), ("z", .z, e.z), ("A", .A, e.A), ("B", .B, e.B), ("C", .C, e.C)]
  let used := letters.filterMap fun (name, l, v) => if r.lhs.uses l then some s!"{name}={value v}" else none
  s!"at {w} bits with {" ".intercalate used} the left side is {result (r.lhs.eval e)} and the right side {result (r.rhs.eval e)}"

theorem word_8 : Word 8 := ⟨⟨3, rfl⟩, by decide, by decide⟩
theorem word_16 : Word 16 := ⟨⟨4, rfl⟩, by decide, by decide⟩
theorem word_32 : Word 32 := ⟨⟨5, rfl⟩, by decide, by decide⟩
theorem word_64 : Word 64 := ⟨⟨6, rfl⟩, by decide, by decide⟩

/-- `Word` is these four widths and no other. -/
theorem Word.cases {w : Nat} (W : Word w) : w ∈ widths := by
  obtain ⟨⟨k, rfl⟩, least, most⟩ := W
  have : k < 7 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (Nat.lt_of_le_of_lt most (by decide))
  match k, this with
  | 0, _ | 1, _ | 2, _ => simp at least
  | 3, _ | 4, _ | 5, _ | 6, _ => decide

theorem Rule.not_holds {r : Rule} (e : Env w) (h : r.refutes e = true) : ¬ r.Holds w := by
  intro holds
  simp only [Rule.refutes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨g, h⟩ := h
  split at h
  · cases h
  · next v l => simp [holds e g v l] at h

/-- Proves `r.Holds 64` where `rule` cannot, because the rule has numbers in it. With the width known `omega` can work
with sums and comparisons, and the facts about two constants are computed. -/
macro "rule_64" : tactic => `(tactic| (
  intro e g v h
  obtain ⟨x, y, z, A, B, C⟩ := e
  simp only [Rule.applies] at g
  try simp only [Term.eval, Leaf.eval, Op.eval, flag, shl_count, lsr_count, asr_count, bind, pure, Option.bind_some,
    Option.getD_some, ne_eq, flag_and, flag_holds word_64, Decidable.not_not] at g
  try simp only [pow2_said, next_said word_64, last_said word_64, sum_said word_64, high_kept, low_kept, below_said] at g
  simp only [Term.eval, Leaf.eval, Op.eval, field, flag, shl_count, lsr_count, asr_count, bind, pure, Option.bind_some,
    Option.bind_eq_some_iff, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some, Option.some.injEq] at h ⊢
  try simp only [and_assoc, exists_and_left, exists_eq_left'] at h
  try obtain ⟨_, h⟩ := h
  first
  | (simp_all [and_lt, and_le, not_lt_and, or_apart, lsr_drops, shl_drops, lsr_lt, lsr_zero _ word_64, asr_lt,
      or_and_apart, xor_and_apart, and_or_whole, shl_twice, lsr_twice, asr_twice]; done)
  | (subst h; bv_omega)
  | (subst h; split <;> split <;> first | rfl | bv_omega)
  | (subst h; simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, shl_twice,
      lsr_twice, asr_twice] at *; congr 1; omega)
  | grind))

/-! ### The commands -/

private def lines (path key : String) : CommandElabM (List Line) := do
  let file := System.FilePath.mk (← getFileName)
  let here ← IO.FS.realPath (file.parent.getD ".")
  match linesOf (← source here path) key with
  | .ok found => return found
  | .error e => throwError "{path}: {e}"

/-- Declares the theorem and gives the first error, if it was not proved. -/
def failure (command : Syntax) : CommandElabM (Option MessageData) := do
  let before := (← get).messages
  modify ({ · with messages := {} })
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) (elabCommand command)
  let error := (← get).messages.toList.find? (·.severity == .error)
  modify ({ · with messages := before })
  return error.map (·.data)

private def after (name : Ident) (part : String) := mkIdent (name.getId.appendAfter part)
def quoted (r : Rule) := liftTermElabM (PrettyPrinter.delab (toExpr r))

/-- `prove_rules NAME PATH KEY`: `def NAME`, the lines of the file that start with the key, and `theorem NAME_holds`. -/
elab "prove_rules" table:ident path:str key:str : command => do
  let found ← lines path.getString key.getString
  let mut holds ← `(fun _ h => nomatch h)
  let mut bad := false
  for (line, i) in found.zipIdx.reverse do
    let name := after table s!"_{i}"
    let proof ← match line.proof with
      | some named => `($(mkIdent (`BlazeIr ++ named.toName)))
      | none => `(by rule)
    let some error ← failure (← `(command| theorem $name : ∀ w, Word w → Rule.Holds $(← quoted line.rule) w := $proof))
      | holds ← `(List.forall_mem_cons.2 ⟨$name, $holds⟩)
        continue
    bad := true
    match widths.findSome? fun w => (line.rule.refuted w).map line.rule.shown with
    | some values => logError m!"WRONG RULE {line.text}\n{values}"
    | none => logError m!"NOT PROVED {line.text}\nNo values were found that refute it. `rule` in Lemmas.lean needs another fact.\n{error}"
  if bad then return
  let rules ← found.toArray.mapM fun line => quoted line.rule
  elabCommand (← `(command| def $table : List Rule := [$rules,*]))
  elabCommand (← `(command| theorem $(after table "_holds") : ∀ r ∈ $table, ∀ w, Word w → r.Holds w := $holds))
  logInfo m!"{found.length} rules hold for all values at {widths} bits"

/-- `refuse_rules NAME PATH KEY`: `def NAME` as above, and `theorem NAME_refused`, that each is wrong. -/
elab "refuse_rules" planted:ident path:str key:str : command => do
  let found ← lines path.getString key.getString
  let mut refused ← `(fun _ h => nomatch h)
  let mut shown := []
  let mut bad := false
  for line in found.reverse do
    let r := line.rule
    let values := widths.findSome? fun w => (r.refuted w).map fun e =>
      (w, [e.x, e.y, e.z, e.A, e.B, e.C].map (·.toNat), r.shown e)
    let some (w, values, text) := values
      | logError m!"NOT REFUSED {line.text}\nNo values were found that refute this planted rule."
        bad := true
        continue
    let values ← values.toArray.mapM fun v => `(BitVec.ofNat $(quote w) $(quote v))
    let word := mkIdent (`BlazeIr ++ Name.mkSimple s!"word_{w}")
    refused ← `(List.forall_mem_cons.2 ⟨⟨_, $word, Rule.not_holds ⟨$values,*⟩ (by decide +kernel)⟩, $refused⟩)
    shown := s!"{line.text}\n  {text}" :: shown
  if bad then return
  let rules ← found.toArray.mapM fun line => quoted line.rule
  elabCommand (← `(command| def $planted : List Rule := [$rules,*]))
  elabCommand (← `(command| theorem $(after planted "_refused") : ∀ r ∈ $planted, ∃ w, Word w ∧ ¬ r.Holds w := $refused))
  logInfo m!"refused, as they should be:\n{"\n".intercalate shown}"

end BlazeIr
