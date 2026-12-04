import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! Explicit coefficient recovery in any polynomial family with successive degrees.
The leading coefficient need only be nonzero. -/
namespace LinearCodes.GradedCoefficients
open Polynomial
open scoped BigOperators

section Triangular
variable {F : Type} [Field F]

/-- **Top-down coefficients** of `f` in a family `b` with `natDegree (b i) = i`: the top
coefficient is `coeff_{K-1}(f) / lc(b_{K-1})`; subtract it and recurse. Explicit structural
recursion on `K`; no choice. -/
noncomputable def triCoeffs (b : ℕ → F[X]) : (K : ℕ) → F[X] → Fin K → F
  | 0, _ => fun i => i.elim0
  | K + 1, f =>
      let a := f.coeff K / (b K).leadingCoeff
      let rest := triCoeffs b K (f - C a * b K)
      fun i => if h : i.val < K then rest ⟨i.val, h⟩ else a

theorem triCoeffs_succ (b : ℕ → F[X]) (K : ℕ) (f : F[X]) (i : Fin (K + 1)) :
    triCoeffs b (K + 1) f i =
      if h : i.val < K then
        triCoeffs b K (f - C (f.coeff K / (b K).leadingCoeff) * b K) ⟨i.val, h⟩
      else f.coeff K / (b K).leadingCoeff := rfl

/-- a combination of the first `K` members of a degree-triangular family has degree `< K` -/
theorem sum_mem_degreeLT (b : ℕ → F[X]) {K : ℕ} (hb : ∀ i < K, (b i).natDegree = i ∧ b i ≠ 0)
    (v : Fin K → F) : (∑ i : Fin K, C (v i) * b i.val) ∈ degreeLT F K := by
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_degreeLT.mpr ?_)
  calc (b i.val).degree ≤ ((b i.val).natDegree : WithBot ℕ) := degree_le_natDegree
    _ = (i.val : WithBot ℕ) := by rw [(hb i.val i.isLt).1]
    _ < (K : WithBot ℕ) := by exact_mod_cast i.isLt

/-- **Left inverse**: `triCoeffs` recovers the coefficients of any combination. -/
theorem triCoeffs_sum (b : ℕ → F[X]) :
    ∀ (K : ℕ), (∀ i < K, (b i).natDegree = i ∧ b i ≠ 0) →
      ∀ v : Fin K → F, triCoeffs b K (∑ i : Fin K, C (v i) * b i.val) = v
  | 0, _, v => funext fun i => i.elim0
  | K + 1, hb, v => by
    have hb' : ∀ i < K, (b i).natDegree = i ∧ b i ≠ 0 := fun i hi => hb i (by omega)
    have hbK := hb K (by omega)
    have hlc : (b K).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hbK.2
    have hcoeffK : (b K).coeff K = (b K).leadingCoeff := by
      rw [leadingCoeff, hbK.1]
    have hsum : (∑ i : Fin (K + 1), C (v i) * b i.val) =
        (∑ i : Fin K, C (v (Fin.castSucc i)) * b i.val) + C (v (Fin.last K)) * b K := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hSK : (∑ i : Fin K, C (v (Fin.castSucc i)) * b i.val).coeff K = 0 :=
      coeff_eq_zero_of_degree_lt (mem_degreeLT.mp (sum_mem_degreeLT b hb' _))
    have ha : ((∑ i : Fin K, C (v (Fin.castSucc i)) * b i.val) +
        C (v (Fin.last K)) * b K).coeff K / (b K).leadingCoeff = v (Fin.last K) := by
      rw [coeff_add, hSK, coeff_C_mul, hcoeffK, zero_add, mul_div_assoc, div_self hlc, mul_one]
    funext i
    rw [hsum, triCoeffs_succ, ha]
    split_ifs with h
    · rw [add_sub_cancel_right, triCoeffs_sum b K hb']
      rfl
    · have : i = Fin.last K := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [this]

/-- **Right inverse**: every polynomial of degree `< K` is the combination of its `triCoeffs`. -/
theorem sum_triCoeffs (b : ℕ → F[X]) :
    ∀ (K : ℕ), (∀ i < K, (b i).natDegree = i ∧ b i ≠ 0) →
      ∀ f : F[X], f.degree < K → (∑ i : Fin K, C (triCoeffs b K f i) * b i.val) = f
  | 0, _, f, hf => by
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    ext m
    rw [coeff_zero, (degree_lt_iff_coeff_zero f 0).mp hf m (Nat.zero_le m)]
  | K + 1, hb, f, hf => by
    have hb' : ∀ i < K, (b i).natDegree = i ∧ b i ≠ 0 := fun i hi => hb i (by omega)
    have hbK := hb K (by omega)
    have hlc : (b K).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hbK.2
    set a := f.coeff K / (b K).leadingCoeff with ha
    have hf' : (f - C a * b K).degree < K := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · rw [show (b K).coeff K = (b K).leadingCoeff by rw [leadingCoeff, hbK.1], ha,
          div_mul_cancel₀ _ hlc, sub_self]
      · rw [(degree_lt_iff_coeff_zero f (K + 1)).mp hf m hlt,
          coeff_eq_zero_of_natDegree_lt (by rw [hbK.1]; exact hlt), mul_zero, sub_zero]
    have hIH := sum_triCoeffs b K hb' (f - C a * b K) hf'
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin K, triCoeffs b (K + 1) f (Fin.castSucc i) =
        triCoeffs b K (f - C a * b K) i := fun i => by
      rw [triCoeffs_succ, dite_eq_left (by simp only [Fin.val_castSucc]; exact i.isLt)]
      rfl
    have hlast : triCoeffs b (K + 1) f (Fin.last K) = a := by
      rw [triCoeffs_succ, dite_eq_right (by simp only [Fin.val_last]; omega)]
    simp only [hcast, hlast, Fin.val_castSucc, Fin.val_last]
    rw [hIH, sub_add_cancel]

end Triangular
end LinearCodes.GradedCoefficients
