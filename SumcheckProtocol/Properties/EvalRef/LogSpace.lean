import SumcheckProtocol.Properties.EvalRef.Streaming
import SumcheckProtocol.Src.LogSpaceProver

/-!
# LogSpaceSC against the evaluation-form reference

LogSpaceSC accumulates `χ_a(r) • (Σ_c f(a,0,c), Σ_c f(a,1,c))` in `𝔽 × 𝔽`, so by
`lagSum_spec` (with the identity observation) its message is
`Σ_a χ_a(r) • (…)`, whose two coordinates are `refEval` at `0` and `1`.
-/

namespace SumcheckProtocol.EvalRef

variable {𝔽 : Type*} [CommRing 𝔽]

theorem logSpaceMessage_eq {j m n : ℕ} (f : Fin (2 ^ n) → 𝔽) (h : j + 1 + m = n)
    (r : Fin j → 𝔽) :
    logSpaceMessage f h r = (refEval f h r 0, refEval f h r 1) := by
  refine (lagSum_spec id r 1 _ (fun a => (∑ c, f (roundIdx h a 0 c), ∑ c, f (roundIdx h a 1 c)))
    (fun s a v => by simp only [id, loopSum_eq]) 0).trans ?_
  refine Prod.ext ?_ ?_ <;>
  simp [refEval, Prod.fst_sum, Prod.snd_sum, Finset.mul_sum]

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

end SumcheckProtocol.EvalRef
