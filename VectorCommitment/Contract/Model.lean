import VectorCommitment.Contract.Basic
import VectorCommitment.Oracle.AdaptiveCollision

/-! # Models and games behind the contract

The oracle programs that stand for a scheme's verifier and prover, and the
games the properties in `Contract.lean` are stated with. A verifier or prover
model must agree with the scheme's own algorithms under every fixed oracle
(`faithful`), so it cannot differ from the scheme it models.
-/
namespace VCContract

open VectorCommitment

variable {V : Type} [VectorCommitment V]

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

/-- A public verifier with a fixed key that makes no oracle queries. -/
def pureVerifierModel (I : Instance V) (σ : OracleSpec) : VerifierModel I σ where
  vkAt _ := I.vk
  reference _ := default
  reference_eq := rfl
  verify cm c := .ret (check I.vk cm (indices I c.qs) c.answers.toList c.proof)
  faithful _ _ _ := rfl

/-- The straightline extraction game. The adversary commits; the extractor `E`
reads the commitment-time query log and the commitment and outputs a message;
the adversary then opens, in the same oracle. The adversary wins if the opening
is accepted and contradicts the extracted message at an opened position. -/
noncomputable def extractionGame {I : Instance V} {σ : OracleSpec} (vm : VerifierModel I σ)
    {S : Type} (commitPhase : AdaptiveComp σ (Commitment V × S))
    (openPhase : S → AdaptiveComp σ (Claim I))
    (E : QueryLog σ → Commitment V → Message I) : PMF Bool := by
  classical
  exact (commitPhase.run QueryLog.empty).bind fun p =>
    ((openPhase p.1.2 >>= fun claim => vm.verify p.1.1 claim >>= fun ok =>
        pure (ok && decide (∃ ix ∈ claim.qs.val.zip claim.answers.toList,
          ix.2 ≠ (E p.2 p.1.1).get ix.1))).run p.2).map Prod.fst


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

/-- The prover's coins do not depend on the oracle. Hiding is false without it. -/
def ProverModel.ObliviousCoins {I : Instance W} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) : Prop :=
  ∀ H c, HEq (pm.coinsAt H c) c

/-- Bound the observer's oracle calls on every answer path, independently of the
simulator and the honest algorithm. This includes repeats. -/
def Within {σ : OracleSpec} {α : Type} : Nat → AdaptiveComp σ α → Prop
  | _, .ret _ => True
  | 0, .call _ _ => False
  | q+1, .call _ k => ∀ answer, Within q (k answer)

end Private
end VCContract
