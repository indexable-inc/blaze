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
  | zero | one | ones | sign | smax | low8 | low16 | low32
  | log2A | «A-1» | «A+1» | «A+B» | «A-B» | «~A» | «A&B» | «A|B» | «ones>>A» | «ones<<A» | «B<<A» | «A*B+C» | «A+C»
  | «A%W» | «W-1»
  /-- W, and a number: only rules from a file of trials have them. -/
  | width | number (n : Nat)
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
  | .zero => some 0#w
  | .one => some 1#w
  | .ones => some (BitVec.allOnes w)
  | .sign => some (BitVec.intMin w)
  | .smax => some (BitVec.intMax w)
  | .low8 => some (BitVec.ofNat w 0xff)
  | .low16 => some (BitVec.ofNat w 0xffff)
  | .low32 => some (BitVec.ofNat w 0xffffffff)
  | .log2A => some e.A.ctz
  | .«A-1» => some (e.A - 1#w)
  | .«A+1» => some (e.A + 1#w)
  | .«A+B» => some (e.A + e.B)
  | .«A-B» => some (e.A - e.B)
  | .«~A» => some (~~~e.A)
  | .«A&B» => some (e.A &&& e.B)
  | .«A|B» => some (e.A ||| e.B)
  | .«ones>>A» => some (BitVec.allOnes w >>> e.A.toNat)
  | .«ones<<A» => some (BitVec.allOnes w <<< e.A.toNat)
  | .«B<<A» => some (e.B <<< e.A.toNat)
  | .«A*B+C» => some (e.A * e.B + e.C)
  | .«A+C» => some (e.A + e.C)
  | .«A%W» => some (count e.A)
  | .«W-1» => some (BitVec.ofNat w (w - 1))
  | .width => some (BitVec.ofNat w w)
  | .number n => some (BitVec.ofNat w n)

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

inductive Guard where
  | always | «pow2(A)» | «A+1<W» | «A+B<W» | «A,B<W<=A+B» | «A+B=W» | «A=W-1» | «A<W» | «A<=B<W»
  | «A<B» | «A<=B» | «B<=A» | «A!=0» | «A*B+C<2^(W/2)» | «A+C<2^(W/2)» | «A%W=0» | «A%W!=0» | «A&B=A»
  | «B<W,A>>B=ones>>B» | «B<W,A<<B=ones<<B» | «A<W,B<=ones>>A»
  /-- The term of constants is not 0: only rules from a file of trials have it. -/
  | nonzero (t : Term)
  deriving Repr, DecidableEq

/-- The tests of `allowed` in `rules.zig` and `vector_rules.zig`, each as it stands there: on words, whose sum wraps, and at twice the
width where the compiler computes at twice the width. -/
def Guard.holds (e : Env w) (guard : Guard) : Prop :=
  let (a, b, c) := (e.A, e.B, e.C)
  let wide (x : BitVec w) : BitVec (2 * w) := x.setWidth (2 * w)
  match guard with
  | .always => True
  | .«pow2(A)» => a.cpop.toNat = 1
  | .«A+1<W» => a.toNat < w - 1
  | .«A+B<W» => a.toNat < w ∧ b.toNat < w ∧ (a + b).toNat < w
  | .«A,B<W<=A+B» => a.toNat < w ∧ b.toNat < w ∧ (a + b).toNat ≥ w
  | .«A+B=W» => a.toNat < w ∧ b.toNat < w ∧ (a + b).toNat = w
  | .«A=W-1» => a.toNat = w - 1
  | .«A<W» => a.toNat < w
  | .«A<=B<W» => a ≤ b ∧ b.toNat < w
  | .«A<B» => a < b
  | .«A<=B» => a ≤ b
  | .«B<=A» => b ≤ a
  | .«A!=0» => a ≠ 0#w
  | .«A*B+C<2^(W/2)» => (wide a * wide b + wide c) >>> (w / 2) = 0#(2 * w)
  | .«A+C<2^(W/2)» => (wide a + wide c) >>> (w / 2) = 0#(2 * w)
  | .«A%W=0» => a.toNat % w = 0
  | .«A%W!=0» => a.toNat % w ≠ 0
  | .«A&B=A» => a &&& b = a
  | .«B<W,A>>B=ones>>B» => b.toNat < w ∧ (~~~a) >>> b.toNat = 0#w
  | .«B<W,A<<B=ones<<B» => b.toNat < w ∧ (~~~a) <<< b.toNat = 0#w
  | .«A<W,B<=ones>>A» => a.toNat < w ∧ b ≤ BitVec.allOnes w >>> a.toNat
  | .nonzero t => (t.eval e).getD 0#w ≠ 0#w

instance (e : Env w) (g : Guard) : Decidable (g.holds e) := by
  cases g <;> dsimp only [Guard.holds] <;> infer_instance

structure Rule where
  (lhs rhs : Term)
  guard : Guard
  deriving Repr, DecidableEq

/-- The direction of a rewrite: whatever the left side allowed and gave, the right side allows and gives.
Where the left side is `none` the program had no meaning, and the right side may be anything. Between total
sides this is equality. -/
def Rule.Holds (r : Rule) (w : Nat) : Prop :=
  ∀ e : Env w, r.guard.holds e → ∀ v, r.lhs.eval e = some v → r.rhs.eval e = some v

end BlazeIr
