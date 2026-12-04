import VectorCommitment.Contract

/-! Two-message commitment-and-opening indistinguishability for a single batch.
The batch cardinality is fixed before oracle access. Its actual positions and
the two messages may depend on oracle replies observed before commitment.
Source of the game structure: Commit Golf's `CommitGolf.Hiding`. The oracle,
coin source and parameters here belong to the named z-lean model. -/
namespace VCContract.TwoStagePrivacy

variable {V : Type} [HidingVectorCommitment V]
open VCContract

/-- The two messages agree at all positions the observer asks to see
(they may also agree elsewhere). State survives the honest commit/open phase. -/
structure Choice (I : Instance V) (k : Nat) (State : Type) where
  left : Message I
  right : Message I
  positions : Batch I.length
  size_eq : positions.val.length = k
  agree : values left positions = values right positions
  state : State

structure Strategy (I : Instance V) (σ : OracleSpec) (k : Nat) (State Output : Type) where
  choose : AdaptiveComp σ (Choice I k State)
  observe : State → View V → AdaptiveComp σ Output

/-- Every call by the first stage spends one query, including a repeated input.
At each possible terminal first-stage state, the *remaining* budget applies to
the second stage for every view. Honest prover calls never debit this budget. -/
def Remaining {σ : OracleSpec} {α β γ : Type} (observe : α → β → AdaptiveComp σ γ) :
    Nat → AdaptiveComp σ α → Prop
  | q, .ret a => ∀ v, Within q (observe a v)
  | 0, .call _ _ => False
  | q+1, .call _ next => ∀ answer, Remaining observe q (next answer)

def QueryBound {I : Instance V} {σ : OracleSpec} {k : Nat} {S O : Type}
    (A : Strategy I σ k S O) (q : Nat) : Prop :=
  Remaining (fun c v => A.observe c.state v) q A.choose

/-- The real view is generated with the model's honest salt distribution.
A single lazy oracle services both adversary stages and the honest opening.
The selector, salts of unopened positions, and oracle cache are private. -/
noncomputable def experiment {I : Instance V} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) {k : Nat} {S O : Type} (A : Strategy I σ k S O)
    (second : Bool) : PMF O :=
  pm.honestCoins.bind fun coins =>
    AdaptiveComp.simulateQ (do
      let c ← A.choose
      let msg := if second then c.right else c.left
      let v ← pm.honest msg coins c.positions
      A.observe c.state v)

/-- Bound the difference on every event of the adversary's discrete output.
Randomized adversaries sample private coins as a distribution over deterministic
two-stage strategies. The sampled strategy (and therefore its coins) is shared
between the two stages and independent of the honest coins and random oracle. -/
def Indistinguishable {I : Instance V} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) (k q : Nat) (error : ENNReal) : Prop :=
  ∀ (State Output : Type) (strategies : PMF (Strategy I σ k State Output)),
    (∀ A ∈ strategies.support, QueryBound A q) →
    ∀ event : Set Output,
      let left := (strategies.bind fun A => experiment pm A false).toOuterMeasure event
      let right := (strategies.bind fun A => experiment pm A true).toOuterMeasure event
      left ≤ right + error ∧ right ≤ left + error

/-- With a fixed public choice the entire budget is available after commitment. -/
theorem queryBound_fixed {I : Instance V} {σ : OracleSpec} {k : Nat} {S O : Type}
    (c : Choice I k S) (observe : S → View V → AdaptiveComp σ O) (q : Nat) :
    QueryBound (⟨.ret c, observe⟩ : Strategy I σ k S O) q ↔ ∀ v, Within q (observe c.state v) :=
  by cases q <;> rfl

end VCContract.TwoStagePrivacy
