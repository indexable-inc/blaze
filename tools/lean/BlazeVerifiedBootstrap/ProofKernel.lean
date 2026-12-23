/-!
# BlazeVerifiedBootstrap.ProofKernel — Minimal ~250-Line Equational Proof-Certificate Kernel

Establishes the minimal bottom proof-checking anchor for Blaze's verified bootstrap architecture:
a tiny, self-contained, computable first-order equational proof-certificate checker (`checkCert`)
whose mathematical soundness (`checkCert_sound`) is machine-checked in Lean 4 with zero `sorry`s
and zero external dependencies.

Any untrusted optimizer, SMT solver, e-graph extractor, or self-hosted compiler can emit a linear
certificate `ProofCert = List CertStep` using the 6 Birkhoff equational inference rules
(`Refl`, `Symm`, `Trans`, `Cong`, `Subst`, `Ax`); only this ~250-line kernel needs to be audited
or re-implemented in a tiny trusted bootstrap target.

Includes a concrete multi-step Blaze optimizer rewrite certificate (`add(0, mul(v0, 4)) = shl(v0, 2)`)
verified by `decide` and instantiated on 64-bit bitvectors (`BitVec 64`) via `checkCert_sound`.

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeVerifiedBootstrap.ProofKernel

/-- Function / operator symbol identifier. -/
abbrev SymId := Nat

/-- First-order term variable identifier. -/
abbrev PVarId := Nat

/-- First-order term over arbitrary `n`-ary function symbols (`app f []` encodes constants). -/
inductive Term where
  | var (v : PVarId)
  | app (f : SymId) (args : List Term)
  deriving Repr

/-- An equational proof obligation `lhs = rhs`. -/
structure EqGoal where
  lhs : Term
  rhs : Term
  deriving Repr

/-- Finite simultaneous substitution mapping variable IDs to replacement terms. -/
abbrev Subst := List (PVarId × Term)

mutual
  /-- Decidable structural equality on `Term`. -/
  def termEq : Term → Term → Bool
    | .var v1, .var v2 => v1 == v2
    | .app f1 as1, .app f2 as2 => (f1 == f2) && termListEq as1 as2
    | _, _ => false

  /-- Decidable structural equality on `List Term`. -/
  def termListEq : List Term → List Term → Bool
    | [], [] => true
    | t1 :: ts1, t2 :: ts2 => termEq t1 t2 && termListEq ts1 ts2
    | _, _ => false
end

/-- Structural equality on `EqGoal`. -/
def eqGoalEq (g1 g2 : EqGoal) : Bool :=
  termEq g1.lhs g2.lhs && termEq g1.rhs g2.rhs

/-- Look up variable `v` in substitution `σ` (identity on unbound variables). -/
def lookupSubst (σ : Subst) (v : PVarId) : Term :=
  match σ with
  | [] => .var v
  | (k, t) :: rest => if k == v then t else lookupSubst rest v

mutual
  /-- Apply simultaneous substitution `σ` to a `Term`. -/
  def applySubst (σ : Subst) : Term → Term
    | .var v => lookupSubst σ v
    | .app f args => .app f (applySubstList σ args)

  /-- Apply simultaneous substitution `σ` to a `List Term`. -/
  def applySubstList (σ : Subst) : List Term → List Term
    | [] => []
    | t :: ts => applySubst σ t :: applySubstList σ ts
end

/-- The 6 primitive inference steps of Birkhoff's first-order equational calculus. -/
inductive CertStep where
  | Refl  (t : Term)
  | Symm  (idx : Nat)
  | Trans (i1 i2 : Nat)
  | Cong  (f : SymId) (argSteps : List Nat)
  | Subst (idx : Nat) (σ : Subst)
  | Ax    (axIdx : Nat)
  deriving Repr

/-- A linear DAG proof certificate: step `k` may cite any prior step `j < k` or any axiom. -/
abbrev ProofCert := List CertStep

/-- Collect `(lhsList, rhsList)` from previously derived step indices for `Cong`. -/
def collectCongArgs (derived : List EqGoal) : List Nat → Option (List Term × List Term)
  | [] => some ([], [])
  | idx :: rest =>
    match derived[idx]?, collectCongArgs derived rest with
    | some g, some (ls, rs) => some (g.lhs :: ls, g.rhs :: rs)
    | _, _ => none

/-- Compute the `EqGoal` justified by one `CertStep` against `axioms` and prior `derived` goals. -/
def evalStep (axioms derived : List EqGoal) : CertStep → Option EqGoal
  | .Refl t => some ⟨t, t⟩
  | .Symm idx =>
    match derived[idx]? with
    | some g => some ⟨g.rhs, g.lhs⟩
    | none => none
  | .Trans i1 i2 =>
    match derived[i1]?, derived[i2]? with
    | some g1, some g2 =>
      if termEq g1.rhs g2.lhs then some ⟨g1.lhs, g2.rhs⟩ else none
    | _, _ => none
  | .Cong f argSteps =>
    match collectCongArgs derived argSteps with
    | some (ls, rs) => some ⟨.app f ls, .app f rs⟩
    | none => none
  | .Subst idx σ =>
    match derived[idx]? with
    | some g => some ⟨applySubst σ g.lhs, applySubst σ g.rhs⟩
    | none => none
  | .Ax axIdx =>
    axioms[axIdx]?

/-- Execute a linear certificate starting from already-verified `derived` goals. -/
def runCertAux (axioms : List EqGoal) (derived : List EqGoal) : ProofCert → Option (List EqGoal)
  | [] => some derived
  | step :: rest =>
    match evalStep axioms derived step with
    | none => none
    | some g => runCertAux axioms (derived ++ [g]) rest

/-- Minimal computable proof-certificate checker: verifies every step and checks the final goal. -/
def checkCert (axioms : List EqGoal) (goal : EqGoal) (cert : ProofCert) : Bool :=
  match runCertAux axioms [] cert with
  | none => false
  | some derived =>
    match derived.getLast? with
    | none => false
    | some lastGoal => eqGoalEq lastGoal goal

/-! ### First-Order Model-Theoretic Semantics & Soundness Proof -/

/-- An algebraic model over carrier `D` interpreting each function symbol `SymId`. -/
structure Model (D : Type) where
  interp : SymId → List D → D

mutual
  /-- Evaluate a `Term` in model `M` under variable assignment `ρ`. -/
  def evalTerm {D : Type} (M : Model D) (ρ : PVarId → D) : Term → D
    | .var v => ρ v
    | .app f args => M.interp f (evalTermList M ρ args)

  /-- Evaluate a list of terms in model `M` under variable assignment `ρ`. -/
  def evalTermList {D : Type} (M : Model D) (ρ : PVarId → D) : List Term → List D
    | [] => []
    | t :: ts => evalTerm M ρ t :: evalTermList M ρ ts
end

/-- An equation `g` holds universally in model `M`. -/
def Holds {D : Type} (M : Model D) (g : EqGoal) : Prop :=
  ∀ ρ : PVarId → D, evalTerm M ρ g.lhs = evalTerm M ρ g.rhs

/-- Semantic entailment: every model satisfying all `axioms` satisfies `goal`. -/
def Entails (axioms : List EqGoal) (goal : EqGoal) : Prop :=
  ∀ (D : Type) (M : Model D), (∀ a ∈ axioms, Holds M a) → Holds M goal

mutual
  theorem termEq_sound : ∀ (t1 t2 : Term), termEq t1 t2 = true → t1 = t2
    | .var v1, .var v2, h => by
      simp only [termEq, beq_iff_eq] at h; rw [h]
    | .app f1 as1, .app f2 as2, h => by
      simp only [termEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, termListEq_sound as1 as2 h.2]
    | .var _, .app _ _, h => by simp [termEq] at h
    | .app _ _, .var _, h => by simp [termEq] at h

  theorem termListEq_sound : ∀ (ts1 ts2 : List Term), termListEq ts1 ts2 = true → ts1 = ts2
    | [], [], _ => rfl
    | t1 :: ts1, t2 :: ts2, h => by
      simp only [termListEq, Bool.and_eq_true] at h
      rw [termEq_sound t1 t2 h.1, termListEq_sound ts1 ts2 h.2]
    | [], _ :: _, h => by simp [termListEq] at h
    | _ :: _, [], h => by simp [termListEq] at h
end

theorem eqGoalEq_sound (g1 g2 : EqGoal) (h : eqGoalEq g1 g2 = true) : g1 = g2 := by
  cases g1; cases g2
  simp only [eqGoalEq, Bool.and_eq_true] at h
  rw [termEq_sound _ _ h.1, termEq_sound _ _ h.2]

mutual
  theorem evalTerm_applySubst {D : Type} (M : Model D) (ρ : PVarId → D) (σ : Subst) :
      ∀ t : Term,
        evalTerm M ρ (applySubst σ t) = evalTerm M (fun v => evalTerm M ρ (lookupSubst σ v)) t
    | .var _ => rfl
    | .app f args => by
      simp only [applySubst, evalTerm]
      rw [evalTermList_applySubst M ρ σ args]

  theorem evalTermList_applySubst {D : Type} (M : Model D) (ρ : PVarId → D) (σ : Subst) :
      ∀ ts : List Term,
        evalTermList M ρ (applySubstList σ ts) =
          evalTermList M (fun v => evalTerm M ρ (lookupSubst σ v)) ts
    | [] => rfl
    | t :: ts => by
      simp only [applySubstList, evalTermList]
      rw [evalTerm_applySubst M ρ σ t, evalTermList_applySubst M ρ σ ts]
end

private theorem collectCongArgs_sound {D : Type} (M : Model D) (derived : List EqGoal)
    (hder : ∀ g ∈ derived, Holds M g) :
    ∀ (idxs : List Nat) (ls rs : List Term),
      collectCongArgs derived idxs = some (ls, rs) →
      ∀ ρ, evalTermList M ρ ls = evalTermList M ρ rs
  | [], ls, rs, h, _ => by
    simp only [collectCongArgs, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
  | idx :: rest, ls, rs, h, ρ => by
    simp only [collectCongArgs] at h
    cases hg : derived[idx]? with
    | none => rw [hg] at h; cases h
    | some g =>
      cases hr : collectCongArgs derived rest with
      | none => rw [hg, hr] at h; cases h
      | some p =>
        rw [hg, hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hmem : g ∈ derived := List.mem_of_getElem? hg
        simp only [evalTermList]
        rw [hder g hmem ρ, collectCongArgs_sound M derived hder rest p.1 p.2 hr ρ]

private theorem evalStep_sound {D : Type} (M : Model D) (axioms derived : List EqGoal)
    (hax : ∀ a ∈ axioms, Holds M a) (hder : ∀ g ∈ derived, Holds M g)
    (step : CertStep) (g : EqGoal) (h : evalStep axioms derived step = some g) :
    Holds M g := by
  cases step with
  | Refl t =>
    simp only [evalStep, Option.some.injEq] at h
    rw [← h]; intro _; rfl
  | Symm idx =>
    simp only [evalStep] at h
    cases hg : derived[idx]? with
    | none => rw [hg] at h; cases h
    | some g0 =>
      rw [hg] at h; simp only [Option.some.injEq] at h; rw [← h]
      intro ρ; exact (hder g0 (List.mem_of_getElem? hg) ρ).symm
  | Trans i1 i2 =>
    simp only [evalStep] at h
    cases h1 : derived[i1]? with
    | none => rw [h1] at h; cases h
    | some g1 =>
      cases h2 : derived[i2]? with
      | none => rw [h1, h2] at h; cases h
      | some g2 =>
        simp only [h1, h2] at h
        split at h
        · rename_i heq
          simp only [Option.some.injEq] at h; rw [← h]
          have hmid : g1.rhs = g2.lhs := termEq_sound _ _ heq
          intro ρ
          exact (hder g1 (List.mem_of_getElem? h1) ρ).trans
            (by rw [hmid]; exact hder g2 (List.mem_of_getElem? h2) ρ)
        · cases h
  | Cong f argSteps =>
    simp only [evalStep] at h
    cases hc : collectCongArgs derived argSteps with
    | none => rw [hc] at h; cases h
    | some p =>
      rw [hc] at h; simp only [Option.some.injEq] at h; rw [← h]
      intro ρ
      simp only [evalTerm]
      exact congrArg (M.interp f) (collectCongArgs_sound M derived hder argSteps p.1 p.2 hc ρ)
  | Subst idx σ =>
    simp only [evalStep] at h
    cases hg : derived[idx]? with
    | none => rw [hg] at h; cases h
    | some g0 =>
      rw [hg] at h; simp only [Option.some.injEq] at h; rw [← h]
      intro ρ
      rw [evalTerm_applySubst, evalTerm_applySubst]
      exact hder g0 (List.mem_of_getElem? hg) (fun v => evalTerm M ρ (lookupSubst σ v))
  | Ax axIdx =>
    simp only [evalStep] at h
    exact hax g (List.mem_of_getElem? h)

private theorem runCertAux_sound {D : Type} (M : Model D) (axioms : List EqGoal)
    (hax : ∀ a ∈ axioms, Holds M a) :
    ∀ (cert : ProofCert) (derived final : List EqGoal),
      (∀ g ∈ derived, Holds M g) →
      runCertAux axioms derived cert = some final →
      ∀ g ∈ final, Holds M g
  | [], derived, final, hder, h => by
    simp only [runCertAux, Option.some.injEq] at h
    rw [← h]; exact hder
  | step :: rest, derived, final, hder, h => by
    simp only [runCertAux] at h
    cases hs : evalStep axioms derived step with
    | none => rw [hs] at h; cases h
    | some g =>
      rw [hs] at h
      have hg : Holds M g := evalStep_sound M axioms derived hax hder step g hs
      apply runCertAux_sound M axioms hax rest (derived ++ [g]) final _ h
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hder x hx1
      · simp only [List.mem_singleton] at hx2; rw [hx2]; exact hg

/--
**Master Bottom-Kernel Soundness Theorem**:
If the computable ~250-line certificate checker `checkCert axioms goal cert` returns `true`,
then `axioms` semantically entail `goal` in EVERY algebraic model `M`.
-/
theorem checkCert_sound (axioms : List EqGoal) (goal : EqGoal) (cert : ProofCert)
    (h : checkCert axioms goal cert = true) :
    Entails axioms goal := by
  intro D M hax
  simp only [checkCert] at h
  cases hrun : runCertAux axioms [] cert with
  | none => simp [hrun] at h
  | some derived =>
    simp only [hrun] at h
    cases hlast : derived.getLast? with
    | none => simp [hlast] at h
    | some lastGoal =>
      simp only [hlast] at h
      have heq : lastGoal = goal := eqGoalEq_sound lastGoal goal h
      have hmem : lastGoal ∈ derived := List.mem_of_getLast? hlast
      have hall := runCertAux_sound M axioms hax cert [] derived (fun _ hx => by cases hx) hrun
      rw [← heq]
      exact hall lastGoal hmem

/-! ### Concrete Blaze Optimizer Rewrite Certificate (Checked by `decide`) -/

/-- Operator symbol IDs for a Blaze 64-bit algebraic rewrite signature. -/
def symZero : SymId := 0
def symOne  : SymId := 1
def symTwo  : SymId := 2
def symFour : SymId := 3
def symAdd  : SymId := 4
def symMul  : SymId := 5
def symShl  : SymId := 6

private def tConst (s : SymId) : Term := .app s []
private def tBin (s : SymId) (a b : Term) : Term := .app s [a, b]

/-- Verified Blaze 64-bit algebraic & strength-reduction axioms. -/
def blazeOptAxioms : List EqGoal :=
  [ -- Ax 0: add(x, 0) = x
    ⟨tBin symAdd (.var 0) (tConst symZero), .var 0⟩
  , -- Ax 1: add(x, y) = add(y, x)
    ⟨tBin symAdd (.var 0) (.var 1), tBin symAdd (.var 1) (.var 0)⟩
  , -- Ax 2: mul(x, 4) = mul(mul(x, 2), 2)
    ⟨tBin symMul (.var 0) (tConst symFour),
     tBin symMul (tBin symMul (.var 0) (tConst symTwo)) (tConst symTwo)⟩
  , -- Ax 3: mul(x, 2) = shl(x, 1)
    ⟨tBin symMul (.var 0) (tConst symTwo), tBin symShl (.var 0) (tConst symOne)⟩
  , -- Ax 4: shl(shl(x, 1), 1) = shl(x, 2)
    ⟨tBin symShl (tBin symShl (.var 0) (tConst symOne)) (tConst symOne),
     tBin symShl (.var 0) (tConst symTwo)⟩
  ]

/-- Target Blaze optimizer rewrite: `add(0, mul(v0, 4)) = shl(v0, 2)`. -/
def blazeOptGoal : EqGoal :=
  ⟨tBin symAdd (tConst symZero) (tBin symMul (.var 0) (tConst symFour)),
   tBin symShl (.var 0) (tConst symTwo)⟩

/-- Linear 14-step proof certificate exercising `Ax`, `Subst`, `Refl`, `Cong`, and `Trans`. -/
def blazeOptCert : ProofCert :=
  [ .Ax 1                                                              -- 0: add(x, y) = add(y, x)
  , .Subst 0 [(0, tConst symZero), (1, tBin symMul (.var 0) (tConst symFour))]
                                                                       -- 1: add(0, mul(v0, 4)) = add(mul(v0, 4), 0)
  , .Ax 0                                                              -- 2: add(x, 0) = x
  , .Subst 2 [(0, tBin symMul (.var 0) (tConst symFour))]              -- 3: add(mul(v0, 4), 0) = mul(v0, 4)
  , .Trans 1 3                                                         -- 4: add(0, mul(v0, 4)) = mul(v0, 4)
  , .Ax 2                                                              -- 5: mul(v0, 4) = mul(mul(v0, 2), 2)
  , .Ax 3                                                              -- 6: mul(v0, 2) = shl(v0, 1)
  , .Refl (tConst symTwo)                                              -- 7: 2 = 2
  , .Cong symMul [6, 7]                                                -- 8: mul(mul(v0, 2), 2) = mul(shl(v0, 1), 2)
  , .Subst 6 [(0, tBin symShl (.var 0) (tConst symOne))]               -- 9: mul(shl(v0, 1), 2) = shl(shl(v0, 1), 1)
  , .Ax 4                                                              -- 10: shl(shl(v0, 1), 1) = shl(v0, 2)
  , .Trans 5 8                                                         -- 11: mul(v0, 4) = mul(shl(v0, 1), 2)
  , .Trans 11 9                                                        -- 12: mul(v0, 4) = shl(shl(v0, 1), 1)
  , .Trans 12 10                                                       -- 13: mul(v0, 4) = shl(v0, 2)
  , .Trans 4 13                                                        -- 14: add(0, mul(v0, 4)) = shl(v0, 2)
  ]

/-- Machine-checked verification of the Blaze optimizer certificate via `decide`. -/
theorem blaze_opt_rewrite_cert_valid :
    checkCert blazeOptAxioms blazeOptGoal blazeOptCert = true := by
  decide

/-- Concrete 64-bit bitvector model interpreting the Blaze optimizer signature. -/
def bv64Model : Model (BitVec 64) where
  interp
    | 0, []       => 0#64
    | 1, []       => 1#64
    | 2, []       => 2#64
    | 3, []       => 4#64
    | 4, [a, b]   => a + b
    | 5, [a, b]   => a * b
    | 6, [a, b]   => a <<< (b.toNat % 64)
    | _, _        => 0#64

private theorem bv64_mul_two (x : BitVec 64) : x * 2#64 = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem bv64_shl_one_one (x : BitVec 64) : (x <<< 1) <<< 1 = x <<< 2 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_assoc]

private theorem blazeOptAxioms_hold_bv64 : ∀ a ∈ blazeOptAxioms, Holds bv64Model a := by
  intro a ha
  simp only [blazeOptAxioms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · intro ρ; simp [evalTerm, evalTermList, bv64Model, tBin, tConst, symAdd, symZero]
  · intro ρ; simp [evalTerm, evalTermList, bv64Model, tBin, symAdd, BitVec.add_comm]
  · intro ρ
    simp only [evalTerm, evalTermList, bv64Model, tBin, tConst, symMul, symFour, symTwo]
    rw [BitVec.mul_assoc]
    rfl
  · intro ρ
    simp only [evalTerm, evalTermList, bv64Model, tBin, tConst, symMul, symShl, symTwo, symOne]
    exact bv64_mul_two (ρ 0)
  · intro ρ
    simp only [evalTerm, evalTermList, bv64Model, tBin, tConst, symShl, symOne, symTwo]
    exact bv64_shl_one_one (ρ 0)

/-- End-to-end corollary: `checkCert_sound` + `decide` proves `0 + x * 4 = x <<< 2` for ALL `BitVec 64`. -/
theorem blaze_opt_rewrite_bv64_sound (x : BitVec 64) :
    0#64 + x * 4#64 = x <<< 2 := by
  have hent := checkCert_sound blazeOptAxioms blazeOptGoal blazeOptCert blaze_opt_rewrite_cert_valid
  have hhold := hent (BitVec 64) bv64Model blazeOptAxioms_hold_bv64 (fun _ => x)
  simpa [evalTerm, evalTermList, bv64Model, blazeOptGoal, tBin, tConst,
    symAdd, symZero, symMul, symFour, symShl, symTwo] using hhold

end BlazeVerifiedBootstrap.ProofKernel
