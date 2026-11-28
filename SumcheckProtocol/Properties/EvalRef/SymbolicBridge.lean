import SumcheckProtocol.Properties.EvalRef.Basic
import SumcheckProtocol.Properties.MultilinearProverBridge

/-!
# Shared symbolic bridge: evaluation-form reference ↔ symbolic honest prover

One theorem, `refMessage_toEvalTable`: for every multilinear
`p : CMvPolynomial n 𝔽`, every round `i` and every challenge prefix, the
evaluation-form reference message of `toEvalTable p` equals the symbolic
eval-form honest message `honestProverMessageEvalsAt [0, 1] p i ch {0, 1}`.

Every prover proved equal to `refTranscript` inherits the symbolic guarantee
through this theorem; no prover-specific polynomial reasoning is needed.

Ingredients:

* `sumOverDomainRecursive_bool_msb` — the recursive `[0,1]`-domain sum is the
  `Fin (2^m)` sum over MSB Boolean points (no LSB/MSB bit reversal needed);
* `eval_append_eq_sum_chi` — multilinear interpolation in a block of leading
  variables: `p(r, y) = Σ_a χ_a(r) · p(a, y)`, by induction using the existing
  `CPoly.eval_substRound0(_multilinear)` and `substRound0_preserves_multilinear`.
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

variable {𝔽 : Type*}

/-- The recursive Boolean-domain sum is the `Fin (2^m)` sum over MSB Boolean points. -/
theorem sumOverDomainRecursive_bool_msb [CommRing 𝔽] {β : Type*} [AddCommMonoid β] :
    ∀ {m : ℕ} (F : (Fin m → 𝔽) → β),
      sumOverDomainRecursive [(0 : 𝔽), 1] (· + ·) 0 F
        = ∑ c : Fin (2 ^ m), F (boolPoint_msb c)
  | 0, F => by
      rw [sumOverDomainRecursive.eq_zero, sum_two_pow_zero]
      exact congrArg F (Subsingleton.elim _ _)
  | m + 1, F => by
      rw [sumOverDomainRecursive.eq_succ, sum_consIdx, Fin.sum_univ_two]
      simp only [List.foldl_cons, List.foldl_nil, zero_add, sumOverDomainRecursive_bool_msb,
        boolPoint_msb_consIdx, bitVal_zero, bitVal_one]
      rfl

theorem append_cons_cast {α : Type*} {j k n : ℕ} (h : j + 1 + k = n + 1) (h' : j + k = n)
    (x : α) (s : Fin j → α) (y : Fin k → α) :
    (fun i => Fin.append (Fin.cons x s) y (Fin.cast h.symm i))
      = Fin.cons x (fun i => Fin.append s y (Fin.cast h'.symm i)) := by
  subst h'
  funext i
  rw [Fin.append_cons]
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · rfl

section
variable [Field 𝔽] [DecidableEq 𝔽] [BEq 𝔽] [LawfulBEq 𝔽]

/-- Multilinear interpolation in the leading `j` variables:
`p(r, y) = Σ_{a ∈ {0,1}^j} χ_a(r) · p(a, y)`. -/
theorem eval_append_eq_sum_chi {k : ℕ} :
    ∀ {j n : ℕ} (h : j + k = n) (p : CPoly.CMvPolynomial n 𝔽)
      (_hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (r : Fin j → 𝔽) (y : Fin k → 𝔽),
      p.eval (fun i => Fin.append r y (Fin.cast h.symm i))
        = ∑ a : Fin (2 ^ j),
            chi r a * p.eval (fun i => Fin.append (boolPoint_msb a) y (Fin.cast h.symm i))
  | 0, n, h, p, _, r, y => by
      rw [sum_two_pow_zero, chi_zero, one_mul, Subsingleton.elim r]
  | j + 1, n, h, p, hp, r, y => by
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨j + k, by omega⟩
      have h' : j + k = n := by omega
      obtain ⟨w, s, rfl⟩ : ∃ w s, r = Fin.cons w s :=
        ⟨r 0, Fin.tail r, (Fin.cons_self_tail r).symm⟩
      -- one variable: `p(w, z) = (1-w) p(0, z) + w p(1, z)`; the rest by induction.
      have hstep : ∀ (b : Fin 2),
          p.eval (Fin.cons (bitVal b) (fun i => Fin.append s y (Fin.cast h'.symm i)))
            = ∑ a : Fin (2 ^ j), chi s a *
                p.eval (fun i => Fin.append (boolPoint_msb (consIdx b a)) y (Fin.cast h.symm i)) :=
        fun b => by
          rw [← CPoly.eval_substRound0, eval_append_eq_sum_chi h' _
            (substRound0_preserves_multilinear _ p hp)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [CPoly.eval_substRound0, boolPoint_msb_consIdx, append_cons_cast h h']
      rw [append_cons_cast h h', ← CPoly.eval_substRound0,
        CPoly.eval_substRound0_multilinear _ _ _ (hp 0), sum_consIdx, Fin.sum_univ_two]
      have h0 := hstep 0
      have h1 := hstep 1
      simp only [bitVal_zero, bitVal_one] at h0 h1
      simp only [h0, h1, chi_consIdx, eqf_bitVal_zero, eqf_bitVal_one, Finset.mul_sum, mul_assoc]

end

/-! The symbolic spec `honestProverMessageEvalsAt` is stated for `𝔽 : Type`. -/
section
variable {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽] [BEq 𝔽] [LawfulBEq 𝔽]

/-- **Shared symbolic bridge (one Boolean coordinate).** -/
theorem refEval_toEvalTable {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (i : Fin n) (ch : Fin i.val → 𝔽)
    (b : Fin 2) :
    refEval (fun k => (toEvalTable p)[k]) (snoc_split_eq i) ch b
      = honestProverMessageEvalsAt [(0 : 𝔽), 1] p i ch (bitVal b) := by
  unfold honestProverMessageEvalsAt residualSumWithOpenVars
  rw [sumOverDomainRecursive_bool_msb]
  simp only [addCasesFun]
  change _ = ∑ c, p.eval (fun idx => Fin.append (Fin.snoc ch (bitVal b)) (boolPoint_msb c)
    (Fin.cast (snoc_split_eq i).symm idx))
  rw [Finset.sum_congr rfl fun c _ => eval_append_eq_sum_chi (snoc_split_eq i) p hp _ _]
  simp only [sum_snocIdx (fun a => chi _ a * _), chi_snocIdx, mul_assoc]
  simp only [eqf_bitVal_bitVal, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, refEval, getElem_toEvalTable, roundIdx,
    boolPoint_msb_catIdx]
  exact Finset.sum_comm

/-- **Shared symbolic bridge.** For multilinear `p`, every round and every
challenge prefix, the reference message of `toEvalTable p` is the symbolic
eval-form honest message at `0` and `1`. -/
theorem refMessage_toEvalTable {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (i : Fin n) (ch : Fin i.val → 𝔽) :
    refMessage (fun k => (toEvalTable p)[k]) i ch
      = (honestProverMessageEvalsAt [(0 : 𝔽), 1] p i ch 0,
         honestProverMessageEvalsAt [(0 : 𝔽), 1] p i ch 1) :=
  Prod.ext (refEval_toEvalTable p hp i ch 0) (refEval_toEvalTable p hp i ch 1)

end

end SumcheckProtocol.EvalRef
