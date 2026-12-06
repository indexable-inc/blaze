-- Blaze Charter (Authoritative Formal Specification, Lean 4)
-- Where the prose summary and this specification diverge, this file governs (8.4).

namespace Blaze.Charter

-- 7. First-principles domains and definitions
axiom RustProject    : Type  -- 7.1 Upstream Rust (reference spec, std, release train)
axiom Edition        : Type  -- Supported language edition
axiom FeatureGate    : Type  -- Unstable / opt-in language gate
axiom Substrate      : Type  -- 7.9 Compute substrate (CPU, GPU, accelerator, bare metal, future)
axiom Compiler       : Type
axiom BuildInput     : Type
axiom BuildOutput    : Type
axiom Spec           : Type
axiom PublicKey      : Type  -- Cryptographic identity in Governance record

axiom blaze : Compiler

-- 7.1 - 7.5 Compilation units
structure Crate where
  edition          : Edition
  usesNightlyGates : Bool   -- 7.2 Stable Rust: false
  usesBlazeOptIn   : Bool   -- 7.5 Blaze crate: true
  wellDefined      : Bool   -- 7.4 Well-defined behavior (excludes UB, unspecified layout/timing)

-- 7.3 Standard Rust crate: stable upstream Rust with no blaze opt-ins.
def isStandardRustCrate (c : Crate) : Prop :=
  c.usesNightlyGates = false ∧ c.usesBlazeOptIn = false

-- 7.5 Blaze crate: opts into blaze features, checks, or libraries.
def isBlazeCrate (c : Crate) : Prop :=
  c.usesBlazeOptIn = true

-- 7.12 Natural person: living human with a unique cryptographic identity.
structure NaturalPerson where
  key    : PublicKey
  id     : Nat
  active : Bool

-- 7.15 Governance record & state
structure GovState where
  steward         : Option NaturalPerson
  core            : List NaturalPerson
  coreConstituted : Bool

-- 7.13 Active core maintainers
def activeCore (g : GovState) : List NaturalPerson :=
  g.core.filter (·.active)

-- 6.3 Steward recusal on removal motions
def activeCoreExcludingSteward (g : GovState) : List NaturalPerson :=
  match g.steward with
  | none   => activeCore g
  | some s => (activeCore g).filter (fun p => p.id != s.id)

-- 7.14 Exact integer voting thresholds (total > 0 prevents vacuous 0-of-0 votes)
def majority (yes total : Nat) : Prop :=
  total > 0 ∧ yes * 2 > total

def supermajority (yes total : Nat) : Prop :=
  total > 0 ∧ yes * 3 ≥ total * 2

-- Behavioral, verification, performance, and isolation predicates
axiom UpstreamActive           : RustProject → Prop
axiom PreservesBehavior        : Compiler → Crate → Prop
axiom ValidBuild               : Compiler → Crate → Prop
axiom PermittedOptInEvolution  : (Compiler → Compiler) → Prop
axiom DefinesSemantics         : Spec → Crate → Prop
axiom MachineCheckable         : Spec → Prop
axiom HasStaticCheck           : Crate → Prop           -- 7.7 Static check
axiom ReleaseRuntimeCost       : Crate → Substrate → Nat
axiom HardwareCeiling          : Crate → Substrate → Nat
axiom SupportedSubstrate       : Compiler → Substrate → Prop
axiom DeclaredInputs           : BuildInput → BuildInput → Prop  -- 7.11 Hermetic inputs
axiom ExplicitHostOptIn        : BuildInput → Prop
axiom SandboxAvailable         : BuildInput → Prop
axiom BuildFails               : BuildInput → Prop
axiom DefaultBuild             : BuildInput → BuildOutput

-- 1. Compatibility
axiom stable_rust_preserved :
  ∀ (u : RustProject) (c : Crate),
    UpstreamActive u → isStandardRustCrate c → c.wellDefined = true →
    PreservesBehavior blaze c

axiom non_breakage :
  ∀ (change : Compiler → Compiler) (c : Crate),
    isStandardRustCrate c → ValidBuild blaze c → ValidBuild (change blaze) c

-- 2. Opt-in additions
axiom opt_in_evolves :
  ∀ (change : Compiler → Compiler),
    -- 2.2 Opt-in additions and blaze crates are not frozen for backwards compatibility.
    (∀ c : Crate, isStandardRustCrate c → ValidBuild blaze c → ValidBuild (change blaze) c) →
    PermittedOptInEvolution change

-- 3. Verification
axiom explicit_specification :
  ∀ (s : Spec) (c : Crate),
    DefinesSemantics s c ∧ MachineCheckable s

-- 4. Performance and targets
axiom zero_static_runtime_overhead :
  ∀ (c : Crate) (t : Substrate),
    HasStaticCheck c → ReleaseRuntimeCost c t ≤ HardwareCeiling c t

axiom target_generality :
  ∀ (t : Substrate),
    SupportedSubstrate blaze t

-- 5. Isolation and reproducibility
axiom sandbox_fails_closed :
  ∀ (x : BuildInput),
    ¬ ExplicitHostOptIn x → ¬ SandboxAvailable x → BuildFails x

axiom hermetic_reproducible_builds :
  ∀ (x y : BuildInput),
    DeclaredInputs x y → DefaultBuild x = DefaultBuild y

-- 6. Governance & 8. Amendments
def canAdmitCore (g : GovState) (stewardOk : Prop) (coreYes : Nat) : Prop :=
  let n := (activeCore g).length
  match g.steward with
  | some _ => stewardOk ∧ majority coreYes n         -- 6.2 steward + active core majority
  | none   => supermajority coreYes n                -- 6.2 vacancy: active core supermajority

def canRemoveSteward (g : GovState) (coreYes : Nat) : Prop :=
  let n := (activeCoreExcludingSteward g).length
  g.steward.isSome ∧ supermajority coreYes n         -- 6.3 recused active core supermajority

def canAmendCharter (g : GovState) (noticeGiven stewardOk : Prop) (coreYes : Nat) : Prop :=
  let n := (activeCore g).length
  noticeGiven ∧
  if g.coreConstituted then
    match g.steward with
    | some _ => stewardOk ∧ supermajority coreYes n  -- 8.3 steward + active core supermajority
    | none   => supermajority coreYes n              -- 8.3 vacancy: active core supermajority
  else
    stewardOk                                        -- 8.3 bootstrap only, before core exists

-- 8.3 Monotonicity: once constituted, the core cannot be dissolved back to false.
def validTransition (g g' : GovState) : Prop :=
  g.coreConstituted = true → g'.coreConstituted = true

-- Machine-checked governance invariants:

-- 0 active maintainers cannot vacuously pass a supermajority.
theorem vacuous_vote_impossible (yes : Nat) :
    ¬ supermajority yes 0 := by
  intro h
  exact Nat.lt_irrefl 0 h.1

-- A steward cannot pack the core unilaterally.
theorem steward_cannot_pack_core
    (g : GovState) (s : NaturalPerson) (h : g.steward = some s)
    (stewardOk : Prop) (coreYes : Nat) :
    canAdmitCore g stewardOk coreYes → majority coreYes (activeCore g).length := by
  intro hadmit
  simp [canAdmitCore, h] at hadmit
  exact hadmit.2

-- Once a core is constituted, a steward cannot amend the charter alone.
theorem steward_cannot_amend_alone
    (g : GovState) (s : NaturalPerson)
    (hc : g.coreConstituted = true) (hs : g.steward = some s)
    (noticeGiven stewardOk : Prop) (coreYes : Nat) :
    canAmendCharter g noticeGiven stewardOk coreYes →
    noticeGiven ∧ supermajority coreYes (activeCore g).length := by
  intro hamend
  simp [canAmendCharter, hc, hs] at hamend
  exact ⟨hamend.1, hamend.2.2⟩

-- A steward cannot dissolve a constituted core to regain unilateral amendment power.
theorem core_constitution_irreversible
    (g g' : GovState) (s : NaturalPerson)
    (hc : g.coreConstituted = true)
    (ht : validTransition g g')
    (hs : g'.steward = some s)
    (noticeGiven stewardOk : Prop) (coreYes : Nat) :
    canAmendCharter g' noticeGiven stewardOk coreYes →
    noticeGiven ∧ supermajority coreYes (activeCore g').length := by
  exact steward_cannot_amend_alone g' s (ht hc) hs noticeGiven stewardOk coreYes

end Blaze.Charter
