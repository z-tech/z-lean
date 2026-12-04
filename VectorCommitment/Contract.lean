import VectorCommitment.Src.Trait
import VectorCommitment.Properties.Probability.AdaptiveCollision

/-! # Vector commitment contract

The public instance fixes the keys, message length, and position numbering.
`Complete` concerns deterministic commitments; `HidingComplete` concerns the
randomized commit operation for every possible coin string. The security games
below use a shared lazy random oracle and explicit budgets.
-/
namespace VCContract

open VectorCommitment

structure Instance (V : Type) [VectorCommitment V] where
  ck : CommitterKey V
  vk : VerifierKey V
  length : Nat
  index : Fin length → Index V
  index_injective : Function.Injective index

/-- Canonical batch of positions: in range by type, strictly increasing by proof. -/
abbrev Batch (n : Nat) := {qs : List (Fin n) // qs.Pairwise (· < ·)}

variable {V : Type} [VectorCommitment V]

abbrev Message (I : Instance V) := Vector (Alphabet V) I.length

def indices (I : Instance V) (qs : Batch I.length) := qs.val.map I.index

def values {n : Nat} {α : Type} (msg : Vector α n) (qs : Batch n) := qs.val.map msg.get

def honestCheck (I : Instance V) (msg : Message I) (qs : Batch I.length)
    (cm : Commitment V) (st : CommitmentState V) : Bool :=
  let is := indices I qs
  let vs := values msg qs
  check I.vk cm is vs («open» I.ck msg.toList cm is vs st)

/-- Honest batch openings verify at every supported message and query set. -/
def Complete (I : Instance V) : Prop :=
  ∀ (msg : Message I) (qs : Batch I.length),
    let (cm, st) := commit I.ck msg.toList
    honestCheck I msg qs cm st = true

section Hiding
variable {W : Type} [HidingVectorCommitment W]

def HidingComplete (I : Instance W) : Prop :=
  ∀ (msg : Message I) (qs : Batch I.length) (coins : HidingVectorCommitment.Randomness I.ck),
    let (cm, st) := HidingVectorCommitment.commit_hiding I.ck msg.toList coins
    honestCheck I msg qs cm st = true
end Hiding

/-- Execute the same query program against a fixed oracle, for comparison with
the pure interface under keys instantiated using that oracle. -/
def evalAt {σ : OracleSpec} {α : Type} (H : σ.Domain → σ.Range) : AdaptiveComp σ α → α
  | .ret a => a
  | .call x k => evalAt H (k (H x))

theorem evalAt_bind {σ : OracleSpec} {α β : Type} (H : σ.Domain → σ.Range)
    (prog : AdaptiveComp σ α) (f : α → AdaptiveComp σ β) :
    evalAt H (prog >>= f) = evalAt H (f (evalAt H prog)) := by
  induction prog with
  | ret a => rfl
  | call x k ih => exact ih (H x)

/-- One claimed opening; the proof can authenticate several positions. -/
structure Claim (I : Instance V) where
  qs : Batch I.length
  answers : Vector (Alphabet V) qs.val.length
  proof : Proof V

def Claim.disagrees {I : Instance V} (a b : Claim I) : Prop :=
  ∃ i x y, (i, x) ∈ a.qs.val.zip a.answers.toList ∧
    (i, y) ∈ b.qs.val.zip b.answers.toList ∧ x ≠ y

structure Break (I : Instance V) where
  cm : Commitment V
  first : Claim I
  second : Claim I

/-- A winning break against the pure checker. Its batches share a commitment
and can query different sets of positions. -/
def Break.AcceptedAt {I : Instance V} (b : Break I) (vk : VerifierKey V) : Prop :=
  check vk b.cm (indices I b.first.qs) b.first.answers.toList b.first.proof = true ∧
  check vk b.cm (indices I b.second.qs) b.second.answers.toList b.second.proof = true ∧
  b.first.disagrees b.second

/-- The verification program must implement the scheme's actual check for *every*
fixed oracle. `vkAt` describes the scheme's public key with the oracle plugged in;
the reference key identifies the concrete instance to which the model applies. -/
structure VerifierModel (I : Instance V) (σ : OracleSpec) where
  vkAt : (σ.Domain → σ.Range) → VerifierKey V
  reference : σ.Domain → σ.Range
  reference_eq : vkAt reference = I.vk
  verify : Commitment V → Claim I → AdaptiveComp σ Bool
  faithful : ∀ H cm claim, evalAt H (verify cm claim) =
    check (vkAt H) cm (indices I claim.qs) claim.answers.toList claim.proof

/-- Both batch verifications and the adversary access the same lazy oracle. -/
noncomputable def bindingGame {σ : OracleSpec} {I : Instance V} (model : VerifierModel I σ)
    (attack : AdaptiveComp σ (Break I)) : AdaptiveComp σ Bool := by
  classical
  exact do
    let b ← attack
    let first ← model.verify b.cm b.first
    let second ← model.verify b.cm b.second
    return first && second && decide (b.first.disagrees b.second)

/-- For any fixed oracle the game's verdict is exactly the double opening
predicate for the concrete verification key associated with that oracle. -/
theorem bindingGame_accepts_iff {σ : OracleSpec} {I : Instance V} (model : VerifierModel I σ)
    (H : σ.Domain → σ.Range) (attack : AdaptiveComp σ (Break I)) :
    evalAt H (bindingGame model attack) = true ↔ (evalAt H attack).AcceptedAt (model.vkAt H) := by
  classical
  simp only [bindingGame, evalAt_bind]
  change ((_ && _ && decide _) = true) ↔ _
  simp only [model.faithful, Bool.and_eq_true, decide_eq_true_eq, Break.AcceptedAt, and_assoc]

/-- The budget counts distinct oracle inputs of the *whole* experiment. -/
def PositionBinding {σ : OracleSpec} {I : Instance V} (model : VerifierModel I σ)
    (q : Nat) (ε : ENNReal) : Prop :=
  ∀ attack, VectorCommitment.Probability.AdaptiveComp.QueryBudget (bindingGame model attack) q →
    AdaptiveComp.simulateQ (bindingGame model attack) true ≤ ε

/-- A public verifier with a fixed key that makes no oracle queries. -/
def pureVerifierModel (I : Instance V) (σ : OracleSpec) : VerifierModel I σ where
  vkAt _ := I.vk
  reference _ := default
  reference_eq := rfl
  verify cm c := .ret (check I.vk cm (indices I c.qs) c.answers.toList c.proof)
  faithful _ _ _ := rfl

/-- Unconditional uniqueness under the public check yields zero binding error
even for attackers making adaptive oracle queries. -/
theorem positionBinding_zero_of_no_break (I : Instance V) (σ : OracleSpec)
    (noBreak : ∀ b : Break I, ¬ b.AcceptedAt I.vk) (q : Nat) :
    PositionBinding (pureVerifierModel I σ) q 0 := by
  classical
  intro attack _
  have game_eq : bindingGame (pureVerifierModel I σ) attack =
      attack.bind (fun _ => .ret false) := by
    apply congrArg (AdaptiveComp.bind attack)
    funext b
    have no := noBreak b
    unfold Break.AcceptedAt at no
    change AdaptiveComp.ret (_ && _ && decide (b.first.disagrees b.second)) = _
    congr 1
    apply Bool.eq_false_iff.mpr
    intro h
    apply no
    simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  rw [game_eq, AdaptiveComp.simulateQ, AdaptiveComp.run_bind, PMF.map_bind]
  simp [AdaptiveComp.run_ret]

/-- The deterministic-commitment contract at a named public instance and ROM budget. -/
structure Fulfils {I : Instance V} {σ : OracleSpec} (model : VerifierModel I σ)
    (q : Nat) (ε : ENNReal) : Prop where
  complete : Complete I
  binding : PositionBinding model q ε

section Private
variable {W : Type} [HidingVectorCommitment W]

abbrev View (W : Type) [VectorCommitment W] := Commitment W × Proof W

/-- An oracle program for the honest commitment and one selected batch. Conformance
quantifies over oracle answers and coins. The model declares the honest coins'
distribution, their interpretation under each oracle key, and the reference key. -/
structure ProverModel (I : Instance W) {σ : OracleSpec} (vm : VerifierModel I σ) where
  ckAt : (σ.Domain → σ.Range) → CommitterKey W
  reference_eq : ckAt vm.reference = I.ck
  coinsAt : (H : σ.Domain → σ.Range) → HidingVectorCommitment.Randomness I.ck →
    HidingVectorCommitment.Randomness (ckAt H)
  coins_reference : ∀ c, reference_eq ▸ coinsAt vm.reference c = c
  honestCoins : PMF (HidingVectorCommitment.Randomness I.ck)
  honest : Message I → HidingVectorCommitment.Randomness I.ck → Batch I.length →
    AdaptiveComp σ (View W)
  faithful : ∀ H msg coins qs, evalAt H (honest msg coins qs) =
    let (cm, st) := HidingVectorCommitment.commit_hiding (ckAt H) msg.toList (coinsAt H coins)
    (cm, «open» (ckAt H) msg.toList cm (indices I qs) (values msg qs) st)

/-- Bound the observer's oracle calls on every answer path, independently of the
simulator and the honest algorithm. This includes repeats. -/
def Within {σ : OracleSpec} {α : Type} : Nat → AdaptiveComp σ α → Prop
  | _, .ret _ => True
  | 0, .call _ _ => False
  | q+1, .call _ k => ∀ answer, Within q (k answer)

/-- Static, single-batch selective-opening privacy. A single simulator sees the
public positions and their values. Both the real observation and the simulated
observation include the commitment and the entire opening proof. The observer can
make adaptive oracle queries on that view; its oracle shares the producing
program's cache. The simulator may use private coins independently of the oracle. -/
def SelectiveOpeningPrivacy {I : Instance W} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) (q : Nat) (ε : ENNReal) : Prop :=
  ∃ sim : Batch I.length → List (Alphabet W) → PMF (AdaptiveComp σ (View W)),
    ∀ (msg : Message I) (qs : Batch I.length) (observe : View W → AdaptiveComp σ Bool),
      (∀ v, Within q (observe v)) →
      let real := pm.honestCoins.bind fun c =>
        AdaptiveComp.simulateQ ((pm.honest msg c qs).bind observe)
      let ideal := (sim qs (values msg qs)).bind fun prog => AdaptiveComp.simulateQ (prog.bind observe)
      real true ≤ ideal true + ε ∧ ideal true ≤ real true + ε

/-- Randomized/based mode. Binding and privacy may be budgeted separately. -/
structure HidingFulfils {I : Instance W} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) (bindingQueries privacyQueries : Nat)
    (bindingError privacyError : ENNReal) : Prop where
  complete : HidingComplete I
  binding : PositionBinding vm bindingQueries bindingError
  privacy : SelectiveOpeningPrivacy pm privacyQueries privacyError

end Private
end VCContract
