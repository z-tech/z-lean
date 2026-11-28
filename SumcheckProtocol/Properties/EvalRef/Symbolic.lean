import SumcheckProtocol.Properties.EvalRef.SymbolicBridge
import SumcheckProtocol.Properties.EvalRef.LinearTime
import SumcheckProtocol.Properties.EvalRef.LogSpace
import SumcheckProtocol.Properties.EvalRef.Blendy

/-!
# Symbolic correctness of the three provers

Each prover equals `refTranscript` (table level, no polynomials); composing
with the shared bridge `refTranscript_toEvalTable` gives the symbolic guarantee.
`multi_round_correctness_viaRef` restates `MultilinearProver.multi_round_correctness`
verbatim (checked in `scripts/proof_size/Axioms.lean`).
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

variable {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽]

theorem logSpaceProver_correct {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (ch : Fin n → 𝔽) :
    logSpaceProver (fun k => (toEvalTable p)[k]) ch
      = List.ofFn fun i => (honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 0,
          honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 1) := by
  rw [logSpaceProver_eq_refTranscript, refTranscript_toEvalTable p hp]

theorem blendyProver_correct {n : ℕ} (stages : List ℕ) (hs : stages.sum = n)
    (p : CPoly.CMvPolynomial n 𝔽) (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1)
    (ch : Fin n → 𝔽) :
    blendyProver stages hs (fun k => (toEvalTable p)[k]) ch
      = List.ofFn fun i => (honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 0,
          honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 1) := by
  rw [blendyProver_eq_refTranscript, refTranscript_toEvalTable p hp]

/-- `MultilinearProver.multi_round_correctness`, same statement, via the reference. -/
theorem multi_round_correctness_viaRef [BEq 𝔽] [LawfulBEq 𝔽] {n : ℕ}
    (challenges : Fin n → 𝔽)
    (p : CPoly.CMvPolynomial n 𝔽)
    (hp_ml : ∀ i : Fin n, CPoly.CMvPolynomial.degreeOf i p ≤ 1) :
    ∀ (i : Fin n) (hi : i.val < (multilinearProverEvalForm challenges
        (toEvalTable (𝔽 := 𝔽) p)).length),
      (multilinearProverEvalForm challenges (toEvalTable (𝔽 := 𝔽) p))[i.val]'hi
        = ( honestProverMessageEvalsAt [(0 : 𝔽), 1] p i
              (fun j : Fin i.val =>
                challenges ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt)⟩) 0,
            honestProverMessageEvalsAt [(0 : 𝔽), 1] p i
              (fun j : Fin i.val =>
                challenges ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt)⟩) 1 ) := by
  intro i hi
  simp only [multilinearProverEvalForm_eq_refTranscript, refTranscript_toEvalTable p hp_ml,
    List.getElem_ofFn]
  rfl

end SumcheckProtocol.EvalRef
