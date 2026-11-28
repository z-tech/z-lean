import SumcheckProtocol.Properties.EvalRef.Streaming
import SumcheckProtocol.Properties.EvalRef.SymbolicBridge
import SumcheckProtocol.Src.LogSpaceProver

/-!
# LogSpaceSC against the evaluation-form reference

`logSpaceProver_eq_refTranscript`: every round message of LogSpaceSC equals the
reference message, for every input function and challenge sequence.
`logSpaceProver_correct`: composed with the shared symbolic bridge, LogSpaceSC
on `toEvalTable p` produces the symbolic honest messages.

Functional correctness only: nothing here measures or bounds space.
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

section
variable {𝔽 : Type*} [CommRing 𝔽]

theorem logSpaceMessage_eq {j m n : ℕ} (f : Fin (2 ^ n) → 𝔽) (h : j + 1 + m = n)
    (r : Fin j → 𝔽) :
    logSpaceMessage f h r = (refEval f h r 0, refEval f h r 1) := by
  rw [logSpaceMessage]
  refine Prod.ext ?_ ?_
  · rw [lagSum_spec Prod.fst r 1 _ (fun a => ∑ c, f (roundIdx h a 0 c))
      (fun s a v => by simp only [loopSum_eq, smul_eq_mul])]
    simp only [zero_add, one_mul, smul_eq_mul, refEval, Finset.mul_sum]
  · rw [lagSum_spec Prod.snd r 1 _ (fun a => ∑ c, f (roundIdx h a 1 c))
      (fun s a v => by simp only [loopSum_eq, smul_eq_mul])]
    simp only [zero_add, one_mul, smul_eq_mul, refEval, Finset.mul_sum]

/-- **LogSpaceSC is the reference prover** — every round. -/
theorem logSpaceProver_eq_refTranscript {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) :
    logSpaceProver f ch = refTranscript f ch := by
  simp only [logSpaceProver, refTranscript, logSpaceMessage_eq, refMessage]

/-- LogSpaceSC's round-`i` message uses only the challenges before `i`
(structurally: `logSpaceMessage` receives `prefixOf ch i`). -/
theorem logSpaceProver_causal {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch ch' : Fin n → 𝔽) (i : Fin n)
    (hch : ∀ k : Fin n, k < i → ch k = ch' k) (hi : i.val < (logSpaceProver f ch).length)
    (hi' : i.val < (logSpaceProver f ch').length) :
    (logSpaceProver f ch)[i.val] = (logSpaceProver f ch')[i.val] := by
  simp only [logSpaceProver_eq_refTranscript]
  exact refTranscript_causal _ ch ch' i hch _ _

end

/-- **LogSpaceSC symbolic correctness**, via the shared bridge. -/
theorem logSpaceProver_correct {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] [BEq 𝔽] [LawfulBEq 𝔽]
    {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽) (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1)
    (ch : Fin n → 𝔽) :
    logSpaceProver (fun k => (toEvalTable p)[k]) ch
      = List.ofFn fun i => (honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 0,
          honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 1) := by
  rw [logSpaceProver_eq_refTranscript, refTranscript]
  exact congrArg List.ofFn (funext fun i => refMessage_toEvalTable p hp i _)

end SumcheckProtocol.EvalRef
