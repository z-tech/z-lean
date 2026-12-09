import SumcheckProtocol.Properties.EvalRef.Basic
import CompPoly.Multivariate.MvPolyEquiv.Eval

/-!
# Multilinear interpolation

`eval_eq_sum_chi`: over any commutative ring, a polynomial of individual degree
`≤ 1` is the multilinear extension of its Boolean table,
`p(x) = Σ_a χ_a(x) · p(a)`.

The core is the index-free `MvPolynomial.eval_eq_sum_bool_of_degreeOf_le_one`
(a Mathlib candidate): expand `p` into monomials; each is square-free, so it is a
product of one-variable factors `x_i^{d_i}` (`d_i ≤ 1`); a sum over
`b : σ → Fin 2` of a product of one-variable terms is a product of two-term sums
(`Fintype.prod_sum`); and `(1-x)·0^d + x·1^d = x^d` for `d ≤ 1`.
`sum_boolPoint_msb` transports sums over `σ → Fin 2` to the MSB-indexed
`Fin (2^n)` sums used here.

`sum_chi_bool` (on a Boolean point the weights are a Kronecker delta) is used by
the symbolic bridge for its Boolean-suffix step.
-/

namespace MvPolynomial

/-- A polynomial of individual degree `≤ 1` is the multilinear extension of its
values on `{0,1}^σ`. -/
theorem eval_eq_sum_bool_of_degreeOf_le_one {R σ : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (p : MvPolynomial σ R) (hp : ∀ i, p.degreeOf i ≤ 1) (x : σ → R) :
    eval x p = ∑ b : σ → Fin 2, (∏ i, if b i = 1 then x i else 1 - x i) *
      eval (fun i => if b i = 1 then 1 else 0) p := by
  simp only [eval_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hsupp : ∀ y : σ → R, ∏ i ∈ d.support, y i ^ d i = ∏ i, y i ^ d i := fun y =>
    Finset.prod_subset (Finset.subset_univ _)
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  simp only [hsupp, mul_left_comm _ (p.coeff d), ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (β : Fin 2) =>
    (if β = 1 then x i else 1 - x i) * (if β = 1 then (1 : R) else 0) ^ d i)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((monomial_le_degreeOf i hd).trans (hp i)) with h | h <;>
    simp [h]

end MvPolynomial

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver MvPolynomial

/-- On a Boolean point `x`, `Σ_a χ_a(x) · g(a) = g(x)`. -/
theorem sum_chi_bool {𝔽 : Type*} [CommRing 𝔽] :
    ∀ {n : ℕ} (x : Fin n → 𝔽) (_hx : ∀ i, x i = 0 ∨ x i = 1) (g : (Fin n → 𝔽) → 𝔽),
      ∑ a, chi x a * g (boolPoint_msb a) = g x
  | 0, x, _, g => by
      rw [sum_two_pow_zero, chi_zero, one_mul]
      exact congrArg g (Subsingleton.elim _ _)
  | n + 1, x, hx, g => by
      obtain ⟨w, s, rfl⟩ : ∃ w s, x = Fin.cons w s := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
      have hs : ∀ i, s i = 0 ∨ s i = 1 := fun i => by simpa using hx i.succ
      simp only [sum_consIdx, Fin.sum_univ_two, chi_consIdx, boolPoint_msb_consIdx, mul_assoc,
        ← Finset.mul_sum]
      rw [sum_chi_bool s hs (fun y => g (Fin.cons (bitVal 0) y)),
        sum_chi_bool s hs (fun y => g (Fin.cons (bitVal 1) y))]
      rcases hx 0 with h | h <;> simp only [Fin.cons_zero] at h <;> subst h <;> simp [eqf]

/-- MSB-indexed hypercube sums are sums over `Fin n → Fin 2`. -/
theorem sum_boolPoint_msb {𝔽 M : Type*} [Zero 𝔽] [One 𝔽] [AddCommMonoid M] :
    ∀ {n : ℕ} (G : (Fin n → 𝔽) → M),
      ∑ a : Fin (2 ^ n), G (boolPoint_msb a) = ∑ b : Fin n → Fin 2, G (fun i => bitVal (b i))
  | 0, G => by
      rw [sum_two_pow_zero, Fintype.sum_unique]
      exact congrArg G (Subsingleton.elim _ _)
  | n + 1, G => by
      rw [sum_consIdx, ← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
      simp only [boolPoint_msb_consIdx]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [sum_boolPoint_msb (fun y => G (Fin.cons (bitVal b) y))]
      refine Finset.sum_congr rfl fun f _ => congrArg G ?_
      funext i
      refine Fin.cases rfl (fun i => rfl) i

/-- **Multilinear interpolation.** `p(x) = Σ_{a ∈ {0,1}^n} χ_a(x) · p(a)`. -/
theorem eval_eq_sum_chi {𝔽 : Type*} [CommRing 𝔽] {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (x : Fin n → 𝔽) :
    p.eval x = ∑ a, chi x a * p.eval (boolPoint_msb a) := by
  simp only [chi, CPoly.eval_equiv]
  rw [eval_eq_sum_bool_of_degreeOf_le_one _
      (fun i => (congrFun (CPoly.degreeOf_equiv (S := 𝔽) (p := p)) i) ▸ hp i) x,
    sum_boolPoint_msb (fun y => (∏ i, eqf (x i) (y i)) * eval y (CPoly.fromCMvPolynomial p))]
  refine Finset.sum_congr rfl fun b _ => congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  rcases Fin.exists_fin_two.mp ⟨b i, rfl⟩ with h | h <;> simp [h, eqf, bitVal]

end SumcheckProtocol.EvalRef
