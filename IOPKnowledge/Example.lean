import IOPKnowledge

/-!
# A standalone instantiation of the claim-chain knowledge-soundness theorem

This file instantiates `IOPKnowledge.ClaimChain.knowledgeSoundWith_of_claimChain` on a concrete,
self-contained ideal IOP, importing only `IOPKnowledge` (no application, no Zook). Its purpose is
to show the theorem is usable by a downstream protocol developer.

Honesty note: this example's extraction problem is **trivial** on purpose — the relation `R` is
`True`, so the first-message decoder `D` always produces a valid witness, and every error row is
met with slack. A real protocol (such as Zook's packed R1CS IOP over `GF(2^128)`) supplies a
nontrivial decoder and discharges `h1`/`hstep` with genuine Schwartz–Zippel / unique-decoding
bounds. What this example demonstrates is the *interface*: how a concrete `IOP`, decoder, claim
chain and ledger plug into the library lift.
-/

namespace IOPKnowledge.Example

open IOPContract IOPKnowledge

/-- A one-round ideal IOP with trivial statement/witness, empty proof strings and a single trivial
challenge; the verifier always accepts. -/
def trivialIOP : IOP Unit Unit (fun _ => Unit) (fun _ => 0) (fun _ => Unit) Unit where
  rounds := 1
  prover := fun _ _ _ _ _ => fun i => Fin.elim0 i
  verifier := fun _ _ => Query.done true

/-- The decision bit of `trivialIOP` is always `true`. -/
theorem trivialIOP_decision (x : Unit) (pf : Seq (ProofString (fun _ => Unit) (fun _ => 0)) 1)
    (ρ : Seq (fun _ => Unit) 1) : trivialIOP.decision x pf ρ = true := rfl

/-- The trivial claim family: every claim is `true`. -/
def trivialClaim : (j : ℕ) → Unit → Seq (ProofString (fun _ => Unit) (fun _ => 0)) j →
    Seq (fun _ => Unit) j → Bool := fun _ _ _ _ => true

/-- The library claim-chain lift applies to `trivialIOP`: named round-by-round knowledge soundness
with the first-message extractor (coins `Unit`), the native chain state, and the constant-`1`
error ledger. The decoder `D` returns the trivial witness; the relation is `True`. -/
theorem trivial_knowledgeSoundWith :
    KnowledgeSoundWith trivialIOP (fun _ _ => True) (fun _ _ => 1) Unit
      (firstMessageExtractor trivialIOP (fun _ _ => ()) Nat.one_pos)
      (nativeState trivialIOP (fun _ _ => True) (fun _ _ => ()) (chainBad trivialClaim)
        Nat.one_pos
        (ClaimChain.terminalLaw_of_chain trivialIOP (fun _ _ => True) (fun _ _ => ()) Nat.one_pos
          trivialClaim (fun _ _ _ => rfl))) :=
  ClaimChain.knowledgeSoundWith_of_claimChain trivialIOP (fun _ _ => True) (fun _ _ => ())
    Nat.one_pos trivialClaim (fun _ _ => 1)
    (fun _ _ _ => rfl)                   -- last claim = decision bit (both `true`)
    (fun _ _ _ => zero_le_one)           -- ledger ≥ 0
    (fun _ _ _ h => (h trivial).elim)    -- round 1: premise `¬ True` is false (R is `True`)
    (fun _ n h _ _ _ => absurd h (by have : trivialIOP.rounds = 1 := rfl; omega))  -- no step rounds (`n + 1 < 1` is impossible)

/-- The contract-level predicate `IOP.KnowledgeSound` also follows. -/
theorem trivial_knowledgeSound :
    trivialIOP.KnowledgeSound (fun _ _ => True) (fun _ _ => 1) :=
  ClaimChain.knowledgeSound_of_claimChain trivialIOP (fun _ _ => True) (fun _ _ => ())
    Nat.one_pos trivialClaim (fun _ _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ => zero_le_one)
    (fun _ _ _ h => (h trivial).elim)
    (fun _ n h _ _ _ => absurd h (by have : trivialIOP.rounds = 1 := rfl; omega))

end IOPKnowledge.Example

/-!
## A substantive two-round example

A two-round ideal IOP over an arbitrary finite field `F`, importing only `IOPKnowledge`. Unlike
`trivialIOP` this exercises the real content of the claim-chain lift:

* **nontrivial relation** `R x w := w = 0`, so invalid witnesses exist;
* an **explicit decoder** `D` that reads the field element carried by the first proof string;
* a **genuine fresh-challenge bound `1/|F| < 1`** on both the round-1 extraction step and the
  round-2 transition, each proved from a one-point root count over the full field (zero included),
  not slack;
* the **later-round premise** `hstep` fires (rounds `= 2`, so `n + 1 = 1 < 2`).

The relation is `True`-free and the bounds are strictly below one, so this is not vacuous.
-/

namespace IOPKnowledge.Example.TwoRound

open IOPContract IOPKnowledge Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `prob` of a single-point event is `1/|F|`. -/
theorem prob_single (P : F → Prop) [DecidablePred P] (a : F) (h : ∀ r, P r ↔ r = a) :
    prob (fun r : F => decide (P r)) = 1 / Fintype.card F := by
  unfold prob
  have : (univ.filter fun r : F => decide (P r) = true) = {a} := by
    ext r; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, mem_singleton, h r]
  rw [this, card_singleton, Nat.cast_one]

/-- The value carried by the single slot of a one-string prefix. -/
abbrev msgVal (pf : Seq (ProofString (fun _ => F) (fun _ => 1)) 1) : F := pf ⟨0, one_pos⟩ ⟨0, one_pos⟩

/-- A two-round IOP. The verifier accepts iff the **second** fresh challenge is `0`. -/
def twoIOP : IOP Unit F (fun _ => F) (fun _ => 1) (fun _ => F) Unit where
  rounds := 2
  prover := fun _ _ _ _ _ => fun _ => 0
  verifier := fun _ ρ => Query.done (decide (ρ ⟨1, by norm_num⟩ = 0))

/-- The explicit first-message decoder: read the field element in `Π₁`. -/
def dec : Unit → ProofString (fun _ => F) (fun _ => 1) 1 → F := fun _ p => p ⟨0, one_pos⟩

/-- The claim chain: round 1 claims `w · ρ₁ = 0` (`w` the decoded witness); round 2 claims the
second challenge is `0` (equal to the decision bit). -/
def chain : (j : ℕ) → Unit → Seq (ProofString (fun _ => F) (fun _ => 1)) j → Seq (fun _ => F) j → Bool
  | 1, _, pf, ρ => decide (msgVal pf * ρ ⟨0, one_pos⟩ = 0)
  | 2, _, _, ρ => decide (ρ ⟨1, by norm_num⟩ = 0)
  | _, _, _, _ => false

/-- The round-2 claim is exactly the decision bit. -/
theorem chain_last (x : Unit) (pf : Seq (ProofString (fun _ => F) (fun _ => 1)) 2)
    (ρ : Seq (fun _ => F) 2) : chain 2 x pf ρ = twoIOP.decision x pf ρ := rfl

/-- **Round-2 transition bound `1/|F|`**: whatever the prefix, the probability over the fresh
second challenge `r` that the round-2 claim holds is `1/|F|` (only `r = 0` works). -/
theorem round2_bound (x : Unit) (pf : Seq (ProofString (fun _ => F) (fun _ => 1)) 2)
    (ρ : Seq (fun _ => F) 1) :
    prob (fun r : F => chain 2 x pf (ρ.snoc r)) = 1 / Fintype.card F := by
  have hval : ∀ r : F, (ρ.snoc r) ⟨1, by norm_num⟩ = r := fun r => by
    simp [Seq.snoc, Fin.snoc]
  simp only [chain, hval]
  exact prob_single (fun r => r = 0) 0 (fun r => Iff.rfl)

/-- **Round-1 extraction bound `1/|F|`**: if the decoded witness `w` is invalid (`w ≠ 0`), the
probability over the fresh first challenge `r` that `w · r = 0` is `1/|F|` (only `r = 0`, as `F`
is a field). -/
theorem round1_bound (x : Unit) (pf : Seq (ProofString (fun _ => F) (fun _ => 1)) 1)
    (ρ : Seq (fun _ => F) 0) (hw : msgVal pf ≠ 0) :
    prob (fun r : F => chain 1 x pf (ρ.snoc r)) = 1 / Fintype.card F := by
  have hval : ∀ r : F, (ρ.snoc r) ⟨0, one_pos⟩ = r := fun r => by
    simp [Seq.snoc, Fin.snoc]
  simp only [chain, hval]
  refine prob_single (fun r => msgVal pf * r = 0) 0 (fun r => ?_)
  constructor
  · intro hr; rcases mul_eq_zero.mp hr with h | h
    · exact absurd h hw
    · exact h
  · intro hr; rw [hr, mul_zero]

/-- The constant `1/|F|` error ledger is below one (fields have at least two elements). -/
theorem ledger_lt_one : (1 : ℚ) / Fintype.card F < 1 := by
  have h2 : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  rw [div_lt_one (by linarith)]; linarith

/-- **The two-round claim-chain lift applies.** Named round-by-round knowledge soundness of
`twoIOP` with the explicit decoder `dec`, the native chain state, and the `1/|F|` ledger — each
premise discharged by a genuine fresh-challenge bound. -/
theorem twoRound_knowledgeSound :
    twoIOP.KnowledgeSound (fun (_ : Unit) (w : F) => w = 0) (fun _ _ => 1 / Fintype.card F) :=
  ClaimChain.knowledgeSound_of_claimChain twoIOP (fun _ w => w = 0) dec Nat.zero_lt_two chain
    (fun _ _ => 1 / Fintype.card F)
    chain_last
    (fun _ _ _ => by positivity)
    (fun x pf ρ hw => le_of_eq (round1_bound x pf ρ hw))
    (fun x n hn pf ρ _ => by
      -- the only step round is `n = 0`; use the fresh round-2 bound
      change n + 1 < 2 at hn
      obtain rfl : n = 0 := by omega
      exact le_of_eq (round2_bound x pf ρ))

end IOPKnowledge.Example.TwoRound
