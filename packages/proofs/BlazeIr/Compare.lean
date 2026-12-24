import BlazeIr.Rules
import BlazeIr.Vectors

/-!
# The meanings here are the compiler's

A proof about `Meaning.lean` says something about the compiler only if the meanings are the same. This is a test,
not a proof: `compiler/samples.zig` prints what the compiler's own functions give for many values, and `main`
computes the same here. It stops at the first difference. It also reads each rule as the compiler printed it, so
the two readers of the table are compared, and it checks that `table` and `vectorTable` are what the compiler has.

Then it runs the comparison against wrong meanings (`wrongOps`, `wrongRules`). Each of them has to be found, or the
values are too few.
-/

namespace BlazeIr

def hex (s : String) : Except String Nat :=
  s.foldl (init := .ok 0) fun n c => do
    let digit ← if c.isDigit then pure (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 87) else throw s!"not hex: {s}"
    pure (16 * (← n) + digit)

/-- What somebody could write in `Op.eval` by mistake. -/
def wrongOps : List (String × Op × ({w : Nat} → BitVec w → BitVec w → Option (BitVec w))) := [
  ("shl does not wrap the count", .shl, fun a b => some (a <<< b)),
  ("lsr does not wrap the count", .lsr, fun a b => some (a >>> b)),
  ("asr does not wrap the count", .asr, fun a b => some (a.sshiftRight' b)),
  ("asr shifts in zeros", .asr, fun a b => some (a >>> count b)),
  ("ror turns the other way", .ror, fun a b => some (a <<< count b ||| a >>> count (-b))),
  ("udiv by zero is zero", .udiv, fun a b => some (a / b)),
  ("urem by zero is the number", .urem, fun a b => some (a % b)),
  ("sdiv by zero is zero", .sdiv, fun a b => if b = 0#_ then some 0#_ else Op.sdiv.eval a b),
  ("sdiv of the least number by -1 wraps", .sdiv, fun a b => if b = 0#_ then none else some (a.sdiv b)),
  ("sdiv has no sign", .sdiv, fun a b => if b = 0#_ then none else some (a / b)),
  ("smulh has no sign", .smulh, fun a b => Op.umulh.eval a b),
  ("umulh has a sign", .umulh, fun a b => Op.smulh.eval a b),
  ("adds_c counts an equal sum", .adds_c, fun a b => some (flag (a + b ≤ a))),
  ("subs_b counts equal numbers", .subs_b, fun a b => some (flag (a ≤ b))),
  ("cmp_lt has no sign", .cmp_lt, fun a b => some (flag (a < b))),
  ("cmp_le has no sign", .cmp_le, fun a b => some (flag (a ≤ b))),
  ("cmp_ult has a sign", .cmp_ult, fun a b => some (flag (a.slt b))),
  ("cmp_ule has a sign", .cmp_ule, fun a b => some (flag (a.sle b))),
  ("eq gives 1", .eq, fun a b => some (flag (a = b))),
  ("gt is the other way", .gt, fun a b => some (lane (a.slt b))),
  ("gt has no sign", .gt, fun a b => some (lane (b < a))),
  ("shli takes any number", .shli, fun a b => some (a <<< count b)),
  ("shri takes the width", .shri, fun {w} a b => if b = 0#_ then none else if b.toNat ≤ w then some (a >>> b) else none),
  ("sari shifts in zeros", .sari, fun a b => Op.shri.eval a b),
  ("roli turns the other way", .roli, fun {w} a b => if Turns b then some (a >>> b ||| a <<< (w - b.toNat)) else none)]

def Term.map (leaf : Leaf → Leaf) (node : Term → Term) : Term → Term
  | .leaf l => .leaf (leaf l)
  | .op o a b => node (.op o (a.map leaf node) (b.map leaf node))
  | .select c a b => node (.select (c.map leaf node) (a.map leaf node) (b.map leaf node))
  | .gep p i s => node (.gep (p.map leaf node) (i.map leaf node) (s.map leaf node))
  | .address p d => node (.address (p.map leaf node) (d.map leaf node))
  | .low n a => node (.low n (a.map leaf node))
  | .not a => node (.not (a.map leaf node))

def Rule.map (leaf : Leaf → Leaf) (node : Term → Term) (r : Rule) : Rule :=
  { r with lhs := r.lhs.map leaf node, rhs := r.rhs.map leaf node }

/-- What somebody could write in the rest of `Meaning.lean` by mistake, as a change of the rule. A name that no rule
uses is left out: no value could show the mistake. -/
def wrongRules : List (String × (Rule → Rule)) :=
  let leaves : List Leaf := [.one, .ones, .sign, .smax, .low8, .low16, .low32, .log2A, .«A-1», .«A+1», .«A+B», .«A-B»,
    .«~A», .«A&B», .«A|B», .«ones>>A», .«ones<<A», .«B<<A», .«A*B+C», .«A+C», .«A%W», .«W-1»]
  let guards : List Guard := [.«pow2(A)», .«A+1<W», .«A+B<W», .«A,B<W<=A+B», .«A+B=W», .«A=W-1», .«A<W», .«A<=B<W»,
    .«A<B», .«A<=B», .«B<=A», .«A!=0», .«A*B+C<2^(W/2)», .«A+C<2^(W/2)», .«A%W=0», .«A%W!=0», .«A&B=A»,
    .«B<W,A>>B=ones>>B», .«B<W,A<<B=ones<<B», .«A<W,B<=ones>>A»]
  let node (f : Term → Term) := Rule.map id f
  List.filter (fun (_, f) => (table ++ vectorTable ++ inverses).any fun r => f r != r) <|
  leaves.map (fun l => (s!"{repr l} is zero", Rule.map (fun k => if k = l then .zero else k) id))
  ++ guards.map (fun g => (s!"{repr g} always holds", fun r => if r.guard = g then { r with guard := .always } else r))
  ++ [("select takes the other value", node fun | .select c a b => .select c b a | t => t),
    ("gep has no scale", node fun | .gep p i _ => .op .add p i | t => t),
    ("address has no displacement", node fun | .address p _ => p | t => t),
    ("not changes nothing", node fun | .not a => a | t => t),
    ("a load of n bits reads one more", node fun | .low n a => .low (n + 1) a | t => t)]

/-- What the compiler gave for one rule and one choice of values: `none` where the guard refuses them. -/
def Rule.sample (r : Rule) (e : Env w) : Option (Option (BitVec w) × Option (BitVec w)) :=
  if r.guard.holds e then some (r.lhs.eval e, r.rhs.eval e) else none

structure State where
  commutative : List String := []
  boolean : List String := []
  ops : List String := []
  words : Array Nat := #[]
  rule : Option (Nat × Line) := none
  rules : List (Nat × Rule) := []
  vectors : Bool := false
  values : Nat := 0
  leftOps := wrongOps
  leftRules := wrongRules
  ended : Bool := false

def names (list : List Op) (find : List String) : Bool :=
  find.length == list.length && find.all fun n => (Op.named n).any (list.contains ·)

def State.complete (s : State) (ops : Nat) (widths : List Nat) (all : List Rule) : Except String Unit := do
  unless s.ops.length == ops do throw s!"{s.ops.length} operations were compared, and Meaning.lean has {ops}"
  for w in widths do
    let compared := s.rules.reverse.filterMap fun (v, r) => if v == w then some r else none
    unless compared == all do throw s!"the rules that the compiler has at {w} bits are not those that are proved"

/-- The operations and rules of words were all there. -/
def State.first (s : State) : Except String Unit := do
  s.complete 23 [8, 32, 64] table
  unless names BlazeIr.commutative s.commutative do throw s!"the compiler takes {s.commutative} as commutative, and `commutes` is about others"
  unless names BlazeIr.boolean s.boolean do throw s!"the compiler takes {s.boolean} as 0 or 1, and `boolean_values` is about others"

def State.take (s : State) (line : String) : Except String State := do
  match line.splitOn " " with
  | ["commutative", op] => pure { s with commutative := op :: s.commutative }
  | ["boolean", op] => pure { s with boolean := op :: s.boolean }
  | "words" :: _ :: as => pure { s with words := (← as.mapM hex).toArray }
  | "op" :: w :: name :: b :: rs =>
    let some w := w.toNat? | throw "no width"
    let some op := Op.named name | throw s!"Meaning.lean has no `{name}`"
    let b := BitVec.ofNat w (← hex b)
    unless rs.length == s.words.size do throw "not a result for each word"
    let mut left := s.leftOps
    for (r, a) in rs.zip s.words.toList do
      let a := BitVec.ofNat w a
      let r ← if r == "-" then pure none else pure (some (BitVec.ofNat w (← hex r)))
      let mine := op.eval a b
      unless mine == r do throw s!"{name} at {w} bits of {a} and {b}: the compiler gives {r}, Meaning.lean {mine}"
      if left.any (·.2.1 == op) then left := left.filter fun (_, o, f) => !(o == op && f a b != r)
    pure { s with leftOps := left, values := s.values + rs.length, ops := if s.ops.contains name then s.ops else name :: s.ops }
  | "rule" :: w :: rest =>
    let some w := w.toNat? | throw "no width"
    let line ← Line.parse (" ".intercalate rest)
    pure { s with rule := some (w, line), rules := (w, line.rule) :: s.rules }
  | x :: y :: z :: a :: b :: c :: result =>
    let some (w, { text, rule }) := s.rule | throw "values without a rule"
    let v (t : String) : Except String (BitVec w) := do pure (BitVec.ofNat w (← hex t))
    let e : Env w := ⟨← v x, ← v y, ← v z, ← v a, ← v b, ← v c⟩
    let r ← match result with
      | ["no"] => pure none
      | [l, r] =>
        let side (t : String) := if t == "-" then pure none else some <$> v t
        pure (some (← side l, ← side r))
      | _ => throw s!"not a record: {line}"
    let mine := rule.sample e
    unless mine == r do throw s!"{text}\nat {repr e}: the compiler gives {r}, Meaning.lean {mine}"
    let left := s.leftRules.filter fun (_, f) => let other := f rule; !(other != rule && other.sample e != r)
    pure { s with leftRules := left, values := s.values + 1 }
  | ["vectors"] =>
    s.first
    pure { s with vectors := true, ops := [], rules := [], rule := none }
  | ["end"] => pure { s with ended := true }
  | _ => throw s!"not a record: {line}"

/-- Lanes of 64 bits have no comparison, so there some rules are missing. -/
def State.finish (s : State) : Except String String := do
  unless s.ended && s.vectors do throw "the samples end too early"
  s.complete 12 [8, 16, 32] (vectorTable ++ inverses)
  unless s.leftOps.isEmpty do throw s!"not found by these values: {s.leftOps.map (·.1)}"
  unless s.leftRules.isEmpty do throw s!"not found by these values: {s.leftRules.map (·.1)}"
  pure s!"{s.values} values: 23 operations on words, 12 on lanes and {(table ++ vectorTable ++ inverses).length} rules mean the same here and in the compiler. {wrongOps.length + wrongRules.length} planted mistakes were found."

end BlazeIr

open BlazeIr in
def main : IO UInt32 := do
  let input ← IO.getStdin
  let mut state : State := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match state.take line.trimAsciiEnd.toString with
    | .ok next => state := next
    | .error e => IO.eprintln e; return 1
  match state.finish with
  | .ok text => IO.println text; return 0
  | .error e => IO.eprintln e; return 1
