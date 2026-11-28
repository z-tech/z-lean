import SumcheckProtocol.Properties.EvalRef.PartialEval
import SumcheckProtocol.Properties.MultilinearProver

/-!
# LinearTimeSC against the evaluation-form reference

The existing VSBW / LinearTimeSC prover `multilinearProverEvalForm`
(`Src/MultilinearProver.lean`, unchanged) produces the reference transcript on
every table and challenge sequence (`multilinearProverEvalForm_eq_refTranscript`).

One fold step is partial evaluation of the top variable
(`fold_msb_succ_eq_partialEval`), so by the composition law the reference
message for `w :: r` on `t` is the reference message for `r` on the folded
table (`refEval_fold_msb_succ`); the rest is induction on `n`.
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

variable {𝔽 : Type*} [CommRing 𝔽]

/-- The `(s0, s1)` computation is the reference message of round 0. -/
theorem computeS0S1_msb_eq_refEval {n : ℕ} (t : EvalTable (n + 1) 𝔽) (h : 0 + 1 + n = n + 1)
    (r : Fin 0 → 𝔽) :
    computeS0S1_msb t = (refEval (fun k => t[k]) h r 0, refEval (fun k => t[k]) h r 1) := by
  refine Prod.ext ?_ ?_ <;>
  · simp only [refEval, computeS0S1_msb_succ_def]
    rw [sum_two_pow_zero]
    simp only [chi_zero, one_mul]
    refine Finset.sum_congr rfl fun c _ => congrArg (fun k : Fin (2 ^ (n + 1)) => t[k]) ?_
    simp [Fin.ext_iff, roundIdx, catIdx, snocIdx]

/-- One fold with `w` is partial evaluation of the top variable at `w`. -/
theorem fold_msb_succ_eq_partialEval {n : ℕ} (w : 𝔽) (t : EvalTable (n + 1) 𝔽) :
    (fun k => (fold_msb_succ w t)[k])
      = partialEval (Nat.add_comm 1 n) (Fin.cons w Fin.elim0) (fun k => t[k]) := by
  funext k
  rw [getElem_fold_msb_succ]
  refine Eq.symm ((sum_consIdx (j := 0) _).trans ?_)
  simp only [Fin.sum_univ_two, sum_two_pow_zero, chi_consIdx, chi_zero, eqf_bitVal_zero,
    eqf_bitVal_one, mul_one]
  simp only [Fin.getElem_fin, catIdx, consIdx, pairIdx_val, Fin.val_zero, Fin.val_one, pow_zero,
    mul_zero, mul_one, zero_add, add_zero]
  ring

/-- Reference message of `w :: r` on `t` = reference message of `r` on the folded table. -/
theorem refEval_fold_msb_succ {j m n : ℕ} (t : EvalTable (n + 1) 𝔽)
    (h : j + 1 + 1 + m = n + 1) (h' : j + 1 + m = n) (w : 𝔽) (r : Fin j → 𝔽) (b : Fin 2) :
    refEval (fun k => (fold_msb_succ w t)[k]) h' r b
      = refEval (fun k => t[k]) h (Fin.cons w r) b := by
  rw [refEval_eq_partialEval _ h' (by omega), refEval_eq_partialEval _ h (by omega),
    fold_msb_succ_eq_partialEval, partialEval_partialEval _ _ (Nat.add_comm 1 j) (by omega),
    Fin.cons_eq_append w r]
  rfl

/-- **LinearTimeSC is the reference prover** — all rounds, every table and
every challenge sequence. -/
theorem multilinearProverEvalForm_eq_refTranscript :
    ∀ {n : ℕ} (ch : Fin n → 𝔽) (t : EvalTable n 𝔽),
      multilinearProverEvalForm ch t = refTranscript (fun k => t[k]) ch
  | 0, _, _ => rfl
  | n + 1, ch, t => by
      rw [multilinearProverEvalForm, refTranscript, List.ofFn_succ,
        multilinearProverEvalForm_eq_refTranscript, computeS0S1_msb_eq_refEval t (by omega)]
      congr 1
      refine congrArg List.ofFn (funext fun i => ?_)
      rw [prefixOf_succ]
      refine Prod.ext ?_ ?_ <;>
      · simp only [refMessage]
        rw [refEval_fold_msb_succ t (by omega)]
        exact refEval_congr_m _ _ _ _ _

/-- LinearTimeSC's round-`i` message uses only the challenges before `i`. -/
theorem multilinearProverEvalForm_causal {n : ℕ} (t : EvalTable n 𝔽) (ch ch' : Fin n → 𝔽)
    (i : Fin n) (hch : ∀ k : Fin n, k < i → ch k = ch' k)
    (hi : i.val < (multilinearProverEvalForm ch t).length)
    (hi' : i.val < (multilinearProverEvalForm ch' t).length) :
    (multilinearProverEvalForm ch t)[i.val] = (multilinearProverEvalForm ch' t)[i.val] := by
  simp only [multilinearProverEvalForm_eq_refTranscript]
  exact refTranscript_causal _ ch ch' i hch _ _

end SumcheckProtocol.EvalRef
