import SumcheckProtocol.Properties.EvalRef.Basic
import CompPoly.Multivariate.MvPolyEquiv.Eval
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Multilinear interpolation without substitution

`eval_eq_sum_chi`: a polynomial of individual degree `≤ 1` is the multilinear
extension of its Boolean table, `p(x) = Σ_a χ_a(x) · p(a)`.

Both sides are polynomials of individual degree `≤ 1` in `x` that agree on
`{0,1}^n` (`sum_chi_bool`: on a Boolean point the weights `χ_a(x)` are a
Kronecker delta), so they are equal by the combinatorial Nullstellensatz
(`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`, with `S i = {0, 1}`).
No variable substitution (`substRound0`) is needed.
-/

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

variable {𝔽 : Type*} [Field 𝔽]

/-- **Multilinear interpolation.** `p(x) = Σ_{a ∈ {0,1}^n} χ_a(x) · p(a)`. -/
theorem eval_eq_sum_chi {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (x : Fin n → 𝔽) :
    p.eval x = ∑ a, chi x a * p.eval (boolPoint_msb a) := by
  classical
  let Q : MvPolynomial (Fin n) 𝔽 := ∑ a : Fin (2 ^ n), C (p.eval (boolPoint_msb a)) *
    ∏ i, (C (2 * boolPoint_msb a i - 1) * X i + C (1 - boolPoint_msb a i))
  have hQ : ∀ y, eval y Q = ∑ a, chi y a * p.eval (boolPoint_msb a) := fun y => by
    simp only [Q, map_sum, map_mul, map_prod, map_add, eval_C, eval_X, chi, eqf]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => by ring)
  have hdegQ : ∀ i, Q.degreeOf i ≤ 1 := fun i => by
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans
      ((Finset.sum_le_sum (g := fun k => if i = k then 1 else 0) fun k _ => ?_).trans (by simp)))
    exact (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_C_mul_le _ _ _).trans
      (degreeOf_X i k).le) (by rw [degreeOf_C]; exact Nat.zero_le _))
  have hzero : CPoly.fromCMvPolynomial p - Q = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ => {0, 1}) (fun i => ?_) (fun y hy => ?_)
    · rw [Finset.card_pair zero_ne_one]
      refine Nat.lt_succ_of_le ((degreeOf_sub_le _ _ _).trans (max_le ?_ (hdegQ i)))
      have h := congrFun (CPoly.degreeOf_equiv (S := 𝔽) (p := p)) i
      exact h ▸ hp i
    · rw [map_sub, ← CPoly.eval_equiv, hQ, sum_chi_bool y (fun i => by simpa using hy i) (fun z => p.eval z), sub_self]
  rw [CPoly.eval_equiv, sub_eq_zero.mp hzero, hQ]

end SumcheckProtocol.EvalRef
