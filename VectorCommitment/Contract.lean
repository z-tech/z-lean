import VectorCommitment.Contract.Model

/-! # The vector commitment contract

A client fixes a public instance `I` (keys, message length, position numbering),
commits to a message, and later opens a batch of positions. This file states
everything the client may rely on. There are two forms:

* `NonHiding`: completeness, position binding and extractability.
* `Hiding`: `NonHiding`, plus completeness for every choice of randomness,
  hiding and equivocation.

What each property relies on:

| Property | Relies on |
|---|---|
| Completeness | nothing |
| Position binding | collision resistance (stated in the random oracle model) |
| Extractability | random oracle |
| Hiding | random oracle |
| Equivocation | programmable random oracle |

So `NonHiding` holds in the random oracle model, and `Hiding` in the
programmable random oracle model.

A scheme implements the contract by a theorem whose statement is
`NonHiding vm q εBind εExt` or `Hiding pm q εBind εExt εHide εEquiv`. To check
it, read this file, then that theorem's statement: the instance, the verifier
and prover models (`Contract/Model.lean`), the error bounds and any hypotheses.
-/
namespace VCContract

open VectorCommitment

variable {V : Type} [VectorCommitment V]

/-- **Completeness.** An honest commitment and opening of any batch verifies,
for every message of the public length. -/
def Complete (I : Instance V) : Prop :=
  ∀ (msg : Message I) (qs : Batch I.length),
    let (cm, st) := commit I.ck msg.toList
    honestCheck I msg qs cm st = true

/-- **Position binding.** No adversary produces two accepted openings under
one commitment that disagree at a shared position, except with probability
`ε`. The budget `q` counts distinct oracle inputs of the whole experiment,
both verifications included. -/
def PositionBinding {σ : OracleSpec} {I : Instance V} (model : VerifierModel I σ)
    (q : Nat) (ε : ENNReal) : Prop :=
  ∀ attack, VectorCommitment.Probability.AdaptiveComp.QueryBudget (bindingGame model attack) q →
    AdaptiveComp.simulateQ (bindingGame model attack) true ≤ ε

/-- **Extractability.** An extractor that reads the adversary's oracle queries
at commitment time recovers a message, and every accepted opening agrees with
it, except with probability `ε`, in experiments of at most `q` distinct oracle
inputs. -/
def Extractable {I : Instance V} {σ : OracleSpec} (vm : VerifierModel I σ) (q : Nat) (ε : ENNReal) :
    Prop :=
  ∃ E : QueryLog σ → Commitment V → Message I,
    ∀ (S : Type) (commitPhase : AdaptiveComp σ (Commitment V × S)) (openPhase : S → AdaptiveComp σ (Claim I)),
      VectorCommitment.Probability.AdaptiveComp.QueryBudget
        (commitPhase >>= fun p => openPhase p.2 >>= fun claim => vm.verify p.1 claim) q →
      extractionGame vm commitPhase openPhase E true ≤ ε


/-- The non-hiding contract: completeness, position binding and extractability. -/
structure NonHiding {I : Instance V} {σ : OracleSpec} (vm : VerifierModel I σ)
    (q : Nat) (εBind εExt : ENNReal) : Prop where
  /-- Completeness. -/
  complete : Complete I
  /-- Position binding. -/
  binding : PositionBinding vm q εBind
  /-- Extractability. -/
  extractable : Extractable vm q εExt

section Hiding
variable {W : Type} [HidingVectorCommitment W]

/-- **Completeness for every choice of randomness.** -/
def HidingComplete (I : Instance W) : Prop :=
  ∀ (msg : Message I) (qs : Batch I.length) (coins : HidingVectorCommitment.Randomness I.ck),
    let (cm, st) := HidingVectorCommitment.commit_hiding I.ck msg.toList coins
    honestCheck I msg qs cm st = true

/-- **Hiding** (static, single-batch selective-opening privacy). A single simulator sees the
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

/-- **Equivocation**, with a programmable random oracle. A simulator first
publishes a commitment, knowing nothing of the message or the batch. Told the
batch and the opened values, it then outputs a proof and a query log: the
observer's oracle answers from that log and samples fresh answers elsewhere.
For every message and batch, observers making at most `q` oracle calls tell
this apart from an honest commitment and opening with advantage at most `ε`.
The simulator samples its own oracle answers, so it needs no oracle access. -/
def ProgEquivocation {I : Instance W} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) (q : Nat) (ε : ENNReal) : Prop :=
  ∃ (S : Type) (simCommit : PMF (Commitment W × S))
    (simOpen : S → Batch I.length → List (Alphabet W) → PMF (Proof W × QueryLog σ)),
    ∀ (msg : Message I) (qs : Batch I.length) (observe : View W → AdaptiveComp σ Bool),
      (∀ v, Within q (observe v)) →
      let real := pm.honestCoins.bind fun c =>
        AdaptiveComp.simulateQ ((pm.honest msg c qs).bind observe)
      let ideal := simCommit.bind fun p => (simOpen p.2 qs (VCContract.values msg qs)).bind fun o =>
        AdaptiveComp.simulateQFrom (observe (p.1, o.1)) o.2
      real true ≤ ideal true + ε ∧ ideal true ≤ real true + ε

/-- The hiding contract: the non-hiding contract, plus completeness for every
choice of randomness, hiding and equivocation. -/
structure Hiding {I : Instance W} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) (q : Nat) (εBind εExt εHide εEquiv : ENNReal) : Prop
    extends NonHiding vm q εBind εExt where
  /-- Completeness for every choice of randomness. -/
  hidingComplete : HidingComplete I
  /-- Hiding. (`hiding` is a Lean keyword.) -/
  privacy : SelectiveOpeningPrivacy pm q εHide
  /-- Equivocation, with a programmable random oracle. -/
  equivocation : ProgEquivocation pm q εEquiv

end Hiding
end VCContract
