import Lean
import BlazeIr.Meaning

/-!
# The compiler's table of rewrites, read from its source

`compiler/src/learned/words.rules`, and `vectors.rules` beside it for vectors, are the only places where a rule is
written. This file reads their lines, as `compiler/src/ir/opt/rule_text.zig` does.
A name or a shape that `Meaning.lean` does not have is an error.
-/

open Lean

namespace BlazeIr

deriving instance ToExpr for Op
deriving instance ToExpr for Leaf
deriving instance ToExpr for Term
deriving instance ToExpr for Rule

def Op.named : String → Option Op
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "smulh" => some .smulh | "umulh" => some .umulh
  | "adds_c" => some .adds_c | "subs_b" => some .subs_b
  | "udiv" => some .udiv | "sdiv" => some .sdiv | "urem" => some .urem
  | "bit_and" => some .bit_and | "bit_or" => some .bit_or | "bit_xor" => some .bit_xor
  | "shl" => some .shl | "lsr" => some .lsr | "asr" => some .asr | "ror" => some .ror
  | "cmp_eq" => some .cmp_eq | "cmp_ne" => some .cmp_ne | "cmp_lt" => some .cmp_lt | "cmp_le" => some .cmp_le
  | "cmp_ult" => some .cmp_ult | "cmp_ule" => some .cmp_ule
  -- The names for vectors.
  | "and" => some .bit_and | "or" => some .bit_or | "xor" => some .bit_xor | "shr" => some .lsr | "sar" => some .asr
  | "eq" => some .eq | "gt" => some .gt
  | "shli" => some .shli | "shri" => some .shri | "sari" => some .sari | "roli" => some .roli
  | _ => none

def Leaf.named : String → Option Leaf
  | "x" => some .x | "y" => some .y | "z" => some .z | "f" => some .f | "m" => some .m
  | "A" => some .A | "B" => some .B | "C" => some .C
  | "ones" => some .ones | "sign" => some .sign | "smax" => some .smax | "log2A" => some .log2A | "W" => some .width
  | "A%W" => some .«A%W» | "A+B" => some .«A+B» | "W-1" => some .«W-1»
  | word => .number <$> if word.startsWith "0x" then (word.drop 2).toString.toList.foldlM (fun n c => (16 * n + ·) <$> digit c) 0 else word.toNat?
where digit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none

/-- One term from the front of the words of a side, and the rest. -/
partial def Term.read : List String → Except String (Term × List String)
  | "(" :: head :: rest => do
    let mut args := #[]
    let mut rest := rest
    while rest.head?.any (· != ")") do
      let (arg, after) ← Term.read rest
      args := args.push arg
      rest := after
    let term : Term ← match head, args with
      | "select", #[c, a, b] => pure (.select c a b)
      | "gep", #[p, i, s] => pure (.gep p i s)
      | "address", #[p, d] => pure (.address p d)
      | "low8", #[a] => pure (.low 8 a)
      | "low16", #[a] => pure (.low 16 a)
      | "low32", #[a] => pure (.low 32 a)
      | "low64", #[a] => pure (.low 64 a)
      | "not", #[a] => pure (.not a)
      | _, #[a, b] => match Op.named head with
        | some o => pure (.op o a b)
        | none => throw s!"`{head}` has no meaning in Meaning.lean"
      | _, _ => throw s!"`{head}` takes another number of arguments"
    match rest with
    | ")" :: after => pure (term, after)
    | _ => throw "a `)` is missing"
  | word :: rest => match Leaf.named word with
    | some l => pure (.leaf l, rest)
    | none => throw s!"`{word}` has no meaning in Meaning.lean"
  | [] => throw "a term is missing"

def Term.parse (text : String) : Except String Term := do
  let words := ((text.replace "(" "( ").replace ")" " )").splitOn " "
  match ← Term.read (words.filter (· ≠ "")) with
  | (term, []) => pure term
  | (_, rest) => throw s!"`{" ".intercalate rest}` is left over"

/-- What stands behind the key of a line, and what it says. `proof` is the theorem that a line below it names. -/
structure Line where
  text : String
  rule : Rule
  proof : Option String := none

/-- `LEFT => RIGHT`, with ` if CONDITION` behind it where it does not always hold. -/
def Line.parse (text : String) : Except String Line := do
  let bad {α : Type} : Except String α := throw s!"not a rule: {text}"
  let [lhs, rest] := text.splitOn " => " | bad
  let (rhs, condition) ← match rest.splitOn " if " with
    | [rhs] => pure (rhs, none)
    | [rhs, condition] => pure (rhs, some (← Term.parse condition))
    | _ => bad
  pure { text, rule := ⟨← Term.parse lhs, ← Term.parse rhs, condition⟩ }

/-- The lines of a file with this key. `#` starts a remark, and what is known about a rule stands below it, two spaces in. -/
def linesOf (file key : String) : Except String (List Line) := do
  let mut found := #[]
  let mut mine := false
  for line in file.splitOn "\n" do
    if line == "" || line.startsWith "#" then continue
    if line.startsWith "  " then
      match (line.drop 2).toString.splitOn " " with
      | ["proof", name] => if mine then found := found.modify (found.size - 1) ({ · with proof := some name })
      | "saves" :: _ :: _ | ["seen", "all"] => pure ()
      | _ => throw s!"not known below a rule: {line}"
      continue
    let first :: rest := line.splitOn " " | throw s!"a line has a key and a rule: {line}"
    unless ["rule", "inverse", "wrong"].contains first do throw s!"`{first}` is no key: {line}"
    mine := first == key
    if mine then
      match Line.parse (" ".intercalate rest) with
      | .ok r => found := found.push r
      | .error e => throw s!"{line}\n  {e}"
  if found.isEmpty then throw s!"no line starts with `{key}`"
  return found.toList

/-- The file at `path` from the root of the repository, which is the first folder above `here` that has it. -/
partial def source (here : System.FilePath) (path : String) : IO String := do
  if ← (here / path).pathExists then return ← IO.FS.readFile (here / path)
  match here.parent with
  | some up => source up path
  | none => throw (.userError s!"{path} is in no folder above")

end BlazeIr
