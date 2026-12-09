import SumcheckProtocol.Properties.EvalRef.Interpolation
import SumcheckProtocol.Src.EvalForm
import SumcheckProtocol.Properties.MultilinearProver

/-!
# Shared symbolic bridge: evaluation-form reference ↔ symbolic honest prover

`refTranscript_toEvalTable`: for multilinear `p`, the reference transcript of
`toEvalTable p` is the symbolic eval-form honest transcript
(`honestProverMessageEvalsAt [0, 1] p i (prefix) {0, 1}`) for every challenge
sequence. Every prover proved equal to `refTranscript` inherits the symbolic
guarantee from this theorem.

The symbolic round message is a `[0,1]`-domain sum of `p(r, b, c)`
(`sumOverDomainRecursive_bool_msb` turns it into a `Fin (2^m)` sum over MSB
points), and multilinear interpolation (`eval_eq_sum_chi`) restricted to a
Boolean suffix (`eval_append_bool`) rewrites `p(r, b, c)` as
`Σ_a χ_a(r) · p(a, b, c)`.
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

/-- Interpolation in the leading variables, with a Boolean suffix:
`p(r, c) = Σ_a χ_a(r) · p(a, c)` for `c ∈ {0,1}^k`. -/
theorem eval_append_bool {𝔽 : Type*} [Field 𝔽] {j k n : ℕ} (h : j + k = n)
    (p : CPoly.CMvPolynomial n 𝔽) (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1)
    (r : Fin j → 𝔽) (c : Fin (2 ^ k)) :
    p.eval (fun i => Fin.append r (boolPoint_msb c) (Fin.cast h.symm i))
      = ∑ a, chi r a * p.eval (fun i => Fin.append (boolPoint_msb a) (boolPoint_msb c)
          (Fin.cast h.symm i)) := by
  rw [eval_eq_sum_chi p hp, sum_catIdx h]
  simp only [chi_catIdx, boolPoint_msb_catIdx, mul_assoc, ← Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (sum_chi_bool _ (boolPoint_msb_bool c)
    (fun y => p.eval fun i => Fin.append (boolPoint_msb a) y (Fin.cast h.symm i)))

/-! The symbolic spec `honestProverMessageEvalsAt` is stated for `𝔽 : Type`. -/
section
variable {𝔽 : Type} [Field 𝔽] [DecidableEq 𝔽]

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
  rw [Finset.sum_congr rfl fun c _ => eval_append_bool (snoc_split_eq i) p hp _ _]
  simp only [sum_snocIdx (fun a => chi _ a * _), chi_snocIdx, mul_assoc, eqf_bitVal_bitVal,
    ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, refEval, getElem_toEvalTable, roundIdx, boolPoint_msb_catIdx]
  exact Finset.sum_comm

/-- **Shared symbolic bridge.** For multilinear `p` and every challenge
sequence, the reference transcript of `toEvalTable p` is the symbolic
eval-form honest transcript. -/
theorem refTranscript_toEvalTable {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (ch : Fin n → 𝔽) :
    refTranscript (fun k => (toEvalTable p)[k]) ch
      = List.ofFn fun i => (honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 0,
          honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 1) :=
  congrArg List.ofFn (funext fun i =>
    Prod.ext (refEval_toEvalTable p hp i _ 0) (refEval_toEvalTable p hp i _ 1))

end

end SumcheckProtocol.EvalRef
