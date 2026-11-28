import SumcheckProtocol.Properties.EvalRef.SymbolicBridge

/-!
# LinearTimeSC against the evaluation-form reference

The existing VSBW / LinearTimeSC prover `multilinearProverEvalForm`
(`Src/MultilinearProver.lean`, unchanged) produces exactly the reference
transcript `refTranscript` on every table and every challenge sequence
(`multilinearProverEvalForm_eq_refTranscript`), for all rounds.

The proof is table-level only: one lemma per prover step
(`computeS0S1_msb_eq_refMessage` for the message, `refEval_fold_msb_succ`
for the fold) and a structural induction. Composing with the shared symbolic
bridge `refMessage_toEvalTable` recovers the existing guarantee
`multi_round_correctness` with an identical statement
(`multi_round_correctness_viaRef`).
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

section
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
    simp [roundIdx, catIdx, snocIdx, pairIdx]

/-- Folding the top variable with challenge `w` turns the reference message
for challenges `w :: r` into the reference message for `r`. -/
theorem refEval_fold_msb_succ {j m n : ℕ} (t : EvalTable (n + 1) 𝔽)
    (h : j + 1 + 1 + m = n + 1) (h' : j + 1 + m = n) (w : 𝔽) (r : Fin j → 𝔽) (b : Fin 2) :
    refEval (fun k => (fold_msb_succ w t)[k]) h' r b
      = refEval (fun k => t[k]) h (Fin.cons w r) b := by
  subst h'
  simp only [refEval, sum_consIdx (fun a => ∑ c, chi (Fin.cons w r) a * _), Fin.sum_univ_two,
    chi_consIdx, eqf_bitVal_zero, eqf_bitVal_one, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  have e0 : (roundIdx h (consIdx 0 a) b c).val = (roundIdx (rfl : j + 1 + m = _) a b c).val := by
    simp only [roundIdx, catIdx, snocIdx, consIdx, pairIdx, Fin.val_zero]; ring
  have e1 : (roundIdx h (consIdx 1 a) b c).val
      = 2 ^ (j + 1 + m) + (roundIdx (rfl : j + 1 + m = _) a b c).val := by
    simp only [roundIdx, catIdx, snocIdx, consIdx, pairIdx, Fin.val_one]; ring
  rw [getElem_fold_msb_succ]
  simp only [Fin.getElem_fin, e0, e1]
  ring

/-- The challenge prefix of round `i+1` is `ch 0` followed by the round-`i` prefix of the tail. -/
theorem prefixOf_succ {n : ℕ} {α : Type*} (ch : Fin (n + 1) → α) (i : Fin n) :
    prefixOf ch i.succ = Fin.cons (ch 0) (prefixOf (fun j => ch j.succ) i) := by
  funext k
  refine Fin.cases rfl (fun k => rfl) k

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
        rw [refEval_fold_msb_succ t (by have := snoc_split_eq i; omega)]
        exact refEval_congr_m _ _ _ _ _
/-- LinearTimeSC's round-`i` message uses only the challenges before `i`. -/
theorem multilinearProverEvalForm_causal {n : ℕ} (t : EvalTable n 𝔽) (ch ch' : Fin n → 𝔽)
    (i : Fin n) (hch : ∀ k : Fin n, k < i → ch k = ch' k)
    (hi : i.val < (multilinearProverEvalForm ch t).length)
    (hi' : i.val < (multilinearProverEvalForm ch' t).length) :
    (multilinearProverEvalForm ch t)[i.val] = (multilinearProverEvalForm ch' t)[i.val] := by
  simp only [multilinearProverEvalForm_eq_refTranscript]
  exact refTranscript_causal _ ch ch' i hch _ _
end

/-- **`multi_round_correctness` via the evaluation-form reference.** Same
statement as `MultilinearProver.multi_round_correctness`, proved by composing
`multilinearProverEvalForm_eq_refTranscript` with `refMessage_toEvalTable`. -/
theorem multi_round_correctness_viaRef
    {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] [BEq 𝔽] [LawfulBEq 𝔽] {n : ℕ}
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
  simp only [multilinearProverEvalForm_eq_refTranscript, refTranscript, List.getElem_ofFn]
  exact refMessage_toEvalTable p hp_ml i _

end SumcheckProtocol.EvalRef
