/-!
# What the operations of the compiler's IR on words mean

The same as `compiler/src/ir/ssa/meaning.zig`, for any width. An operation on vectors does to each lane what is
written here for one word of the lane's width. `BlazeIr/Compare.lean` runs both on many
values and stops at the first difference.

`none` is what an operation does not allow: a zero divisor, a quotient that does not fit, and a number too
large for its field of the instruction. An operation that never gives `none` is total.
-/

namespace BlazeIr

inductive Op where
  | add | sub | mul | smulh | umulh | adds_c | subs_b | udiv | sdiv | urem
  | bit_and | bit_or | bit_xor | shl | lsr | asr | ror
  | cmp_eq | cmp_ne | cmp_lt | cmp_le | cmp_ult | cmp_ule
  | eq | gt | shli | shri | sari | roli
  deriving Repr, DecidableEq

variable {w : Nat}

/-- The result of a comparison is the word 0 or 1. -/
def flag (p : Prop) [Decidable p] : BitVec w := if p then 1#w else 0#w

/-- Shift counts wrap at the width. -/
def count (b : BitVec w) : BitVec w := b % BitVec.ofNat w w

/-- What a comparison of vectors leaves in a lane. -/
def lane (p : Prop) [Decidable p] : BitVec w := if p then BitVec.allOnes w else 0#w

/-- The number `b` can stand in a shift of vectors by a number. -/
def Turns (b : BitVec w) : Prop := 0 < b.toNat ∧ b.toNat < w

instance (b : BitVec w) : Decidable (Turns b) := by unfold Turns; infer_instance

/-- The only partial operations are `udiv`, `sdiv`, `urem` and those of vectors that take a number. -/
def Op.eval (op : Op) (a b : BitVec w) : Option (BitVec w) :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .smulh => some (((a.signExtend (2 * w) * b.signExtend (2 * w)) >>> w).setWidth w)
  | .umulh => some (((a.setWidth (2 * w) * b.setWidth (2 * w)) >>> w).setWidth w)
  | .adds_c => some (flag (a + b < a))
  | .subs_b => some (flag (a < b))
  | .udiv => if b = 0#w then none else some (a / b)
  | .sdiv => if b = 0#w ∨ (a = BitVec.intMin w ∧ b = BitVec.allOnes w) then none else some (a.sdiv b)
  | .urem => if b = 0#w then none else some (a % b)
  | .bit_and => some (a &&& b)
  | .bit_or => some (a ||| b)
  | .bit_xor => some (a ^^^ b)
  | .shl => some (a <<< count b)
  | .lsr => some (a >>> count b)
  | .asr => some (a.sshiftRight' (count b))
  | .ror => some (a >>> count b ||| a <<< count (-b))
  | .cmp_eq => some (flag (a = b))
  | .cmp_ne => some (flag (a ≠ b))
  | .cmp_lt => some (flag (a.slt b))
  | .cmp_le => some (flag (a.sle b))
  | .cmp_ult => some (flag (a < b))
  | .cmp_ule => some (flag (a ≤ b))
  | .eq => some (lane (a = b))
  | .gt => some (lane (b.slt a))
  | .shli => if Turns b then some (a <<< b) else none
  | .shri => if Turns b then some (a >>> b) else none
  | .sari => if Turns b then some (a.sshiftRight' b) else none
  | .roli => if Turns b then some (a <<< b ||| a >>> (w - b.toNat)) else none

/-- What a rule calls a term of the left or the right side besides the names of its operations. -/
inductive Leaf where
  | x | y | z | f | m | A | B | C
  | ones | sign | smax | log2A | number (n : Nat)
  /-- W, the bits of a word. -/
  | width
  /-- The number that an operation on vectors carries. -/
  | «A%W» | «A+B» | «W-1»
  deriving Repr, DecidableEq

/-- What stands for the letters of a rule. -/
structure Env (w : Nat) where
  (x y z A B C : BitVec w)
  deriving Repr, DecidableEq

/-- `f` stands for a value that is known to be 0 or 1, and `m` for a lane that is known to be 0 or all ones. -/
def Leaf.eval (e : Env w) : Leaf → Option (BitVec w)
  | .x => some e.x
  | .y => some e.y
  | .z => some e.z
  | .f => if e.x = 0#w ∨ e.x = 1#w then some e.x else none
  | .m => if e.x = 0#w ∨ e.x = BitVec.allOnes w then some e.x else none
  | .A => some e.A
  | .B => some e.B
  | .C => some e.C
  | .ones => some (BitVec.allOnes w)
  | .sign => some (BitVec.intMin w)
  | .smax => some (BitVec.intMax w)
  | .log2A => some e.A.ctz
  | .number n => some (BitVec.ofNat w n)
  | .width => some (BitVec.ofNat w w)
  | .«A%W» => some (count e.A)
  | .«A+B» => some (e.A + e.B)
  | .«W-1» => some (BitVec.ofNat w (w - 1))

inductive Term where
  | leaf (l : Leaf)
  | op (op : Op) (a b : Term)
  | select (c a b : Term)
  /-- `p + i * S`, where the scale S is a field. -/
  | gep (p i s : Term)
  /-- Where an access at displacement D goes, which is a field. -/
  | address (p d : Term)
  /-- What a load of n bits reads back after a store. -/
  | low (n : Nat) (a : Term)
  /-- The bits the other way round. -/
  | not (a : Term)
  deriving Repr, DecidableEq

/-- A field of an instruction holds half a word. -/
def field (d : BitVec w) : Option (BitVec w) := if d.toNat < 2 ^ (w / 2) then some d else none

def Term.eval (e : Env w) : Term → Option (BitVec w)
  | .leaf l => l.eval e
  | .op o a b => do o.eval (← a.eval e) (← b.eval e)
  | .select c a b => do
    let (c, a, b) := (← c.eval e, ← a.eval e, ← b.eval e)
    some (if c = 0#w then b else a)
  | .gep p i s => do some ((← p.eval e) + (← i.eval e) * (← field (← s.eval e)))
  | .address p d => do some ((← p.eval e) + (← field (← d.eval e)))
  | .low n a => do some (((← a.eval e).setWidth n).setWidth w)
  | .not a => do some (~~~(← a.eval e))

structure Rule where
  (lhs rhs : Term)
  /-- A term of constants. -/
  condition : Option Term
  deriving Repr, DecidableEq

/-- The condition is not 0. One without a value does not hold. -/
def Rule.applies (r : Rule) (e : Env w) : Prop :=
  match r.condition with
  | none => True
  | some t => (t.eval e).getD 0#w ≠ 0#w

instance (r : Rule) (e : Env w) : Decidable (r.applies e) := by unfold Rule.applies; split <;> infer_instance

/-- The direction of a rewrite: whatever the left side allowed and gave, the right side allows and gives.
Where the left side is `none` the program had no meaning, and the right side may be anything. Between total
sides this is equality. -/
def Rule.Holds (r : Rule) (w : Nat) : Prop :=
  ∀ e : Env w, r.applies e → ∀ v, r.lhs.eval e = some v → r.rhs.eval e = some v

end BlazeIr
