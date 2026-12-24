import BlazeIr.Commands

/-!
# What the proofs say about rules from a file

Each line of the file is a rule in the notation of `compiler/src/ir/opt/tried.zig`:

    (sub x (sub x y)) => y
    (mul x A) => (shl x log2A) if pow2(A)
    (cmp_ult (lsr x A) B) => (cmp_ult x (shl B A)) if (cmp_eq (lsr (shl B A) A) B)

Of each it says `proved`, `refuted` with values, or `open` with what is left to prove. Run it in `packages/proofs`:

    lake build BlazeIr.Commands && lake env lean --run BlazeIr/Trials.lean FILE

`proved` means that the kernel has checked a proof for all words of 64 bits, with no axiom but those of `allowed`.
-/

open Lean Elab Command

namespace BlazeIr

/-! ### Reading -/

/-- A name of the table, `W`, or a number. -/
def Term.trial (text : String) : Except String Term := Term.parse text fun word =>
  if word == "W" then some .width
  else if word.startsWith "0x" then
    (word.drop 2).toString.toList.foldlM (fun n c => (hexDigit c).map (16 * n + ·)) 0 |>.map .number
  else word.toNat?.map .number
where hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55) else none

def Rule.trial (line : String) : Except String Rule := do
  let [lhs, rest] := line.splitOn " => " | throw "there is no ` => `"
  let (rhs, guard) ← match rest.splitOn " if " with
    | [rhs] => pure (rhs, Guard.always)
    | [rhs, guard] => pure (rhs, ← match Guard.named guard.trimAscii.toString with
      | some guard => pure guard
      | none => Guard.nonzero <$> Term.trial guard)
    | _ => throw "there are two conditions"
  pure ⟨← Term.trial lhs, ← Term.trial rhs, guard⟩

/-! ### Proving -/

def Term.mapLeaf (f : Leaf → Leaf) : Term → Term
  | .leaf l => .leaf (f l)
  | .op o a b => .op o (a.mapLeaf f) (b.mapLeaf f)
  | .select c a b => .select (c.mapLeaf f) (a.mapLeaf f) (b.mapLeaf f)
  | .gep p i s => .gep (p.mapLeaf f) (i.mapLeaf f) (s.mapLeaf f)
  | .address p d => .address (p.mapLeaf f) (d.mapLeaf f)
  | .low n a => .low n (a.mapLeaf f)
  | .not a => .not (a.mapLeaf f)

/-- 64 is the width and 63 one less. Said so, a rule has a chance to hold at every width, which is easier to prove. -/
def Rule.general (r : Rule) : Rule :=
  let leaf : Leaf → Leaf := fun | .number 0 => .zero | .number 1 => .one | .number 64 => .width | .number 63 => .«W-1» | l => l
  { lhs := r.lhs.mapLeaf leaf, rhs := r.rhs.mapLeaf leaf
    guard := match r.guard with | .nonzero t => .nonzero (t.mapLeaf leaf) | g => g }

inductive Verdict where
  | proved
  | refuted (values : String)
  | left (goal : MessageData)

/-- The numbers of a rule and those beside them, where it goes wrong if it does. -/
def Term.near : Term → List Nat
  | .leaf (.number n) => [n - 1, n, n + 1]
  | .leaf _ => []
  | .op _ a b | .address a b => a.near ++ b.near
  | .select a b c | .gep a b c => a.near ++ b.near ++ c.near
  | .low _ a | .not a => a.near

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def Rule.judge (r : Rule) : CommandElabM Verdict := do
  let general := mkIdent `BlazeIr.trial_general
  let name := mkIdent `BlazeIr.trial
  let error ← failure (← `(command| theorem $general : ∀ w, Word w → Rule.Holds $(← quoted r.general) w := by rule))
  let error ← match error with
    | none => failure (← `(command| theorem $name : Rule.Holds $(← quoted r) 64 := fun e g v h => $general 64 word_64 e g v h))
    | some error => match ← failure (← `(command| theorem $name : Rule.Holds $(← quoted r) 64 := by rule_64)) with
      | none => pure none
      | some _ => pure (some error)
  match error with
  | none =>
    -- What was proved is about this rule, and not about how the printer writes it.
    let said := (← getEnv).find? name.getId |>.map (·.type)
    unless said == some (mkApp2 (mkConst ``Rule.Holds) (toExpr r) (toExpr 64)) do throwError "the theorem says something else: {said}"
    let axioms ← liftCoreM (collectAxioms name.getId)
    match axioms.find? (!allowed.contains ·) with
    | none => return .proved
    | some other => throwError "a proof uses the axiom {other}"
  | some error => match r.refuted 64 (near := (r.lhs.near ++ r.rhs.near).eraseDups.take 12) with
    | some e => return .refuted (r.shown e)
    | none => return .left error

/-! ### The command -/

/-- What is left to prove, without what every proof starts from. -/
def brief (goal : String) : String :=
  let known := ["w✝", "W✝", "v✝", "g✝¹", "least✝", "most✝", "fits✝", "two✝", "one✝", "ones✝", "top✝", "unsolved goals"]
  let step := fun (keep, out) line =>
    let keep := if line.startsWith " " then keep else !known.any (fun k => line.startsWith k)
    (keep, if keep then out ++ [s!"    {line.replace "✝" ""}"] else out)
  "\n".intercalate ((goal.splitOn "\n").foldl step (true, [])).2

/-- Four at a time. -/
def threads := 4

def judgeAll (env : Environment) (rules : Array (String × Rule)) : IO (Array String) := do
  let next ← IO.mkRef 0
  let results ← IO.mkRef (Array.replicate rules.size "")
  let work : IO Unit := do
    repeat
      let i ← next.modifyGet fun n => (n, n + 1)
      let some (_, rule) := rules[i]? | break
      let ctx : Command.Context := { fileName := "trials", fileMap := default, snap? := none, cancelTk? := none }
      let act : CommandElabM String := do
        match ← rule.judge with
        | .proved => return "proved"
        | .refuted values => return s!"refuted {values}"
        | .left goal => return s!"open\n{brief (← goal.toString)}"
      let text ← match ← (act.run ctx |>.run' (Command.mkState env)).toIO' with
        | .ok text => pure text
        | .error e => pure s!"failed: {← e.toMessageData.toString}"
      results.modify (·.set! i text)
  let workers ← (List.range threads).mapM fun _ => IO.asTask work .dedicated
  for worker in workers do IO.ofExcept (← IO.wait worker)
  results.get

end BlazeIr

open BlazeIr in
unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "give one file of rules"; return 2
  let lines := ((← IO.FS.readFile path).splitOn "\n").map (·.trimAscii.toString) |>.filter fun l => l ≠ "" && !l.startsWith "#"
  let mut rules := #[]
  for line in lines do
    let line := if line.startsWith "rule " then (line.drop 5).toString else line
    match Rule.trial line with
    | .ok rule => rules := rules.push (line, rule)
    | .error e => IO.eprintln s!"{line}\n  {e}"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `BlazeIr.Commands }] {} (loadExts := true)
  let results ← judgeAll env rules
  for ((line, _), result) in rules.zip results do IO.println s!"{line}\n  {result}"
  let said := fun (verdict : String) => (results.filter fun r => r.startsWith verdict).size
  IO.println s!"{rules.size} rules: {said "proved"} proved, {said "refuted"} refuted, {said "open"} open, {said "failed"} failed"
  return 0
