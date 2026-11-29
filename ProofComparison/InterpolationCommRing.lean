import SumcheckProtocol.Properties.EvalRef.Basic
import CompPoly.Multivariate.MvPolyEquiv.Eval

/-!
# Multilinear interpolation over a commutative ring (bounded investigation)

`eval_eq_sum_chi_ring`: the statement of `EvalRef.eval_eq_sum_chi`, for any
`CommRing` (no field, no Nullstellensatz). Proof: expand `p` into monomials; each
monomial is square-free (`degreeOf ≤ 1`), so it is a product of one-variable
factors `x_i^{d_i}` with `d_i ≤ 1`, and the hypercube sum of a product of
one-variable functions factorizes (`sum_prod_chi`, finite-sum distributivity).
On one variable, `Σ_b eq(x,b)·b^d = x^d` for `d ∈ {0,1}`.
-/

namespace ProofComparison.Ring

open SumcheckProtocol.MultilinearProver SumcheckProtocol.EvalRef MvPolynomial

variable {𝔽 : Type*} [CommRing 𝔽]

/-- `Σ_a ∏_i eq(x_i, a_i)·g_i(a_i) = ∏_i Σ_b eq(x_i, b)·g_i(b)`. -/
theorem sum_prod_chi : ∀ {n : ℕ} (x : Fin n → 𝔽) (g : Fin n → 𝔽 → 𝔽),
    ∑ a : Fin (2 ^ n), ∏ i, eqf (x i) (boolPoint_msb a i) * g i (boolPoint_msb a i)
      = ∏ i, (eqf (x i) 0 * g i 0 + eqf (x i) 1 * g i 1)
  | 0, _, _ => by rw [sum_two_pow_zero]; simp
  | n + 1, x, g => by
      rw [sum_consIdx, Fin.sum_univ_two, Fin.prod_univ_succ]
      simp only [boolPoint_msb_consIdx, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        bitVal_zero, bitVal_one, ← Finset.mul_sum,
        sum_prod_chi (fun i => x i.succ) (fun i => g i.succ)]
      ring

/-- **Multilinear interpolation over a commutative ring.** -/
theorem eval_eq_sum_chi_ring [BEq 𝔽] [LawfulBEq 𝔽] {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (x : Fin n → 𝔽) :
    p.eval x = ∑ a, chi x a * p.eval (boolPoint_msb a) := by
  simp only [CPoly.eval_equiv, eval_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : ∀ i, d i ≤ 1 := fun i =>
    (monomial_le_degreeOf i hd).trans ((congrFun (CPoly.degreeOf_equiv (S := 𝔽) (p := p)) i) ▸ hp i)
  have hsupp : ∀ y : Fin n → 𝔽, ∏ i ∈ d.support, y i ^ d i = ∏ i, y i ^ d i := fun y =>
    Finset.prod_subset (Finset.subset_univ _)
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  simp only [chi, hsupp, mul_left_comm _ ((CPoly.fromCMvPolynomial p).coeff d), ← Finset.mul_sum,
    ← Finset.prod_mul_distrib]
  rw [sum_prod_chi x (fun i b => b ^ d i)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd1 i) with h | h <;> simp [h, eqf]

end ProofComparison.Ring
