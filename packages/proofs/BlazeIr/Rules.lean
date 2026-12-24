import BlazeIr.Table
import BlazeIr.Lemmas

/-!
# Every rewrite of words is right for all values

`table` holds the lines of `rules.zig` as the compiler has them. `table_holds` proves each of them at 8, 16, 32
and 64 bits. The compiler applies them to words of 64 bits. A line that is added there without a proof is an
error here, which names the line and, where a search finds one, values that refute it.

`planted_refused` is the other direction: each wrong rule that the test in `rules.zig` plants is refuted here.
-/

open Lean Elab Command

namespace BlazeIr

/-! ### Looking for values that refute a rule -/

/-- Words around the ends, the sign and the counts of shifts. -/
def corners (w : Nat) : List (BitVec w) :=
  [0, 1, 2, 3, 5, w / 2, w - 1, w, 2 ^ (w / 2) - 1, 2 ^ (w / 2), 2 ^ (w - 1) - 1, 2 ^ (w - 1), 2 ^ w - 2, 2 ^ w - 1].map (BitVec.ofNat w)

def Term.uses (l : Leaf) : Term → Bool
  | .leaf m => l == m || (l == .x && m == .f)
  | .op _ a b | .address a b => a.uses l || b.uses l
  | .select a b c | .gep a b c => a.uses l || b.uses l || c.uses l
  | .low _ a => a.uses l

def Rule.refutes (r : Rule) (e : Env w) : Bool :=
  decide (r.guard.holds e) && match r.lhs.eval e with
    | none => false
    | some v => r.rhs.eval e != some v

/-- Values among the corners for which the right side is not what the left side was. -/
def Rule.refuted (r : Rule) (w : Nat) : Option (Env w) := Id.run do
  let of := fun l => if r.lhs.uses l then corners w else [0#w]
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

/-! ### The commands -/

private def lines (read : String → Except String (List Line)) : CommandElabM (List Line) := do
  let file := System.FilePath.mk (← getFileName)
  let here ← IO.FS.realPath (file.parent.getD ".")
  match read (← source here rulesPath) with
  | .ok found => return found
  | .error e => throwError "{rulesPath}: {e}"

/-- Declares the theorem and says whether it was proved, without the messages of the attempt. -/
private def proved (command : Syntax) : CommandElabM Bool := do
  let before := (← get).messages
  modify ({ · with messages := {} })
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) (elabCommand command)
  let failed := (← get).messages.hasErrors
  modify ({ · with messages := before })
  return !failed

private def named (part : String) (i : Nat) := mkIdent (Name.mkSimple s!"{part}_{i}")
private def quoted (r : Rule) := liftTermElabM (PrettyPrinter.delab (toExpr r))

/-- `def table` and `theorem table_holds`, from the lines of `rules.zig`. -/
elab "prove_table" : command => do
  let table ← lines tableLines
  let mut holds ← `(fun _ h => nomatch h)
  for (line, i) in table.zipIdx.reverse do
    let name := named "holds" i
    unless ← proved (← `(command| theorem $name : ∀ w, Word w → Rule.Holds $(← quoted line.rule) w := by rule)) do
      let wrong := widths.findSome? fun w => (line.rule.refuted w).map line.rule.shown
      match wrong with
      | some values => logError m!"WRONG RULE {line.text}\n{values}"
      | none => logError m!"NOT PROVED {line.text}\nNo values were found that refute it. `rule` in Lemmas.lean needs another fact."
      continue
    holds ← `(List.forall_mem_cons.2 ⟨$name, $holds⟩)
  if (← get).messages.hasErrors then return
  let rules ← table.toArray.mapM fun line => quoted line.rule
  elabCommand (← `(command| def $(mkIdent `table) : List Rule := [$rules,*]))
  elabCommand (← `(command| theorem $(mkIdent `table_holds) : ∀ r ∈ $(mkIdent `table), ∀ w, Word w → r.Holds w := $holds))
  logInfo m!"{table.length} rules hold for all values at {widths} bits"

/-- `def planted` and `theorem planted_refused`, from the wrong rules of the test in `rules.zig`. -/
elab "refuse_planted" : command => do
  let planted ← lines plantedLines
  let mut refused ← `(fun _ h => nomatch h)
  let mut shown := #[]
  for line in planted.reverse do
    let r := line.rule
    let found := widths.findSome? fun w => (r.refuted w).map fun e =>
      (w, [e.x, e.y, e.z, e.A, e.B, e.C].map (·.toNat), r.shown e)
    let some (w, values, text) := found
      | logError m!"NOT REFUSED {line.text}\nNo values were found that refute this planted rule."
        continue
    let values ← values.toArray.mapM fun v => `(BitVec.ofNat $(quote w) $(quote v))
    let word := mkIdent (`BlazeIr ++ Name.mkSimple s!"word_{w}")
    refused ← `(List.forall_mem_cons.2 ⟨⟨_, $word, Rule.not_holds ⟨$values,*⟩ (by decide +kernel)⟩, $refused⟩)
    shown := shown.push s!"{line.text}\n  {text}"
  if (← get).messages.hasErrors then return
  let rules ← planted.toArray.mapM fun line => quoted line.rule
  elabCommand (← `(command| def $(mkIdent `planted) : List Rule := [$rules,*]))
  elabCommand (← `(command| theorem $(mkIdent `planted_refused) : ∀ r ∈ $(mkIdent `planted), ∃ w, Word w ∧ ¬ r.Holds w := $refused))
  logInfo m!"refused, as they should be:\n{"\n".intercalate shown.reverse.toList}"

prove_table
refuse_planted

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
