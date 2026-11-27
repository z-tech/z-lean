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
