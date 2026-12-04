import SumcheckProtocol.Properties.EvalRef.Basic

/-!
# Partial evaluation of Boolean tables

`partialEval h r f` binds the leading `j` variables of a table `f` on
`{0,1}^(j+k)` to the field point `r`:

    B_r(f)(c) = Σ_{a ∈ {0,1}^j} χ_a(r) · f(a, c).

`partialEval_partialEval` is the composition law `B_s(B_r f) = B_(r ++ s) f`:
`χ` factorizes over concatenated blocks (`chi_catIdx`), so the double sum over
`(a, a')` is the single sum over `catIdx a a'`. `refEval_eq_partialEval` says the
reference message is the partial evaluation at the previous challenges, summed
over the trailing Boolean coordinates. Folding a table (LinearTimeSC) and the
stage composition of BlendySC are instances of the composition law.
-/

namespace SumcheckProtocol.EvalRef

variable {𝔽 : Type*} [CommRing 𝔽]

/-- `B_r(f)(c) = Σ_a χ_a(r) · f(a, c)`. -/
def partialEval {j k n : ℕ} (h : j + k = n) (r : Fin j → 𝔽) (f : Fin (2 ^ n) → 𝔽) :
    Fin (2 ^ k) → 𝔽 :=
  fun c => ∑ a, chi r a * f (catIdx h a c)

/-- Composition: `B_s(B_r f) = B_(r ++ s) f`. -/
theorem partialEval_partialEval {j₁ j₂ j k k' n : ℕ} (h₁ : j₁ + k = n) (h₂ : j₂ + k' = k)
    (hj : j₁ + j₂ = j) (h : j + k' = n) (r : Fin j₁ → 𝔽) (s : Fin j₂ → 𝔽)
    (f : Fin (2 ^ n) → 𝔽) :
    partialEval h₂ s (partialEval h₁ r f)
      = partialEval h (fun i => Fin.append r s (Fin.cast hj.symm i)) f := by
  subst h₂ hj
  funext c
  simp only [partialEval, sum_catIdx (rfl : j₁ + j₂ = _), chi_catIdx, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [show catIdx h₁ a (catIdx rfl a' c) = catIdx h (catIdx rfl a a') c from
    Fin.ext (by simp only [catIdx, pairIdx_val]; ring)]
  ring

/-- The reference message sums the partial evaluation at `r` over the trailing coordinates. -/
theorem refEval_eq_partialEval {j m n : ℕ} (f : Fin (2 ^ n) → 𝔽) (h : j + 1 + m = n)
    (h' : j + (m + 1) = n) (r : Fin j → 𝔽) (b : Fin 2) :
    refEval f h r b = ∑ c, partialEval h' r f (consIdx b c) := by
  simp only [refEval, partialEval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show roundIdx h a b c = catIdx h' a (consIdx b c) from
    Fin.ext (by simp only [roundIdx, catIdx, snocIdx, consIdx, pairIdx_val]; ring)]

end SumcheckProtocol.EvalRef
