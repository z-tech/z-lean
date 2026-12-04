import IOPKnowledge.RoundReduction
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.BigOperators

/-! Random evaluation tests over the full field and its Cartesian powers. -/
namespace IOPKnowledge.PolynomialTest
open Finset IOPContract Conditioning
open scoped BigOperators

section Cube
open MvPolynomial
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- A polynomial of individual degree `≤ 1` in each of `n` variables has total degree `≤ n`. -/
theorem totalDegree_le_of_degreeOf_le_one (P : MvPolynomial (Fin n) F)
    (h : ∀ i, degreeOf i P ≤ 1) : P.totalDegree ≤ n := by
  refine Finset.sup_le fun m hm => ?_
  calc (m.sum fun _ e => e) = ∑ i, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => (monomial_le_degreeOf i hm).trans (h i)
    _ = n := by simp

/-- **Schwartz–Zippel on the full cube** (exact `ℚ` ratio). A nonzero `P` vanishes on at most a
`totalDegree P / |F|` fraction of ALL points `τ : Fin n → F` (zero coordinates included). -/
theorem card_roots_ratio_le (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) :
    ((univ.filter fun τ : Fin n → F => eval τ P = 0).card : ℚ) / Fintype.card (Fin n → F) ≤
      (P.totalDegree : ℚ) / Fintype.card F := by
  have h := schwartz_zippel_totalDegree hP (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at h
  have h' := (NNRat.cast_le (K := ℚ)).mpr h
  push_cast at h'
  simpa [Fintype.card_fun, Fintype.card_fin] using h'

/-- Any event forcing a root of a nonzero `P` has the same bound. -/
theorem card_event_ratio_le (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) (d : ℕ)
    (hdeg : P.totalDegree ≤ d) (event : (Fin n → F) → Prop) [DecidablePred event]
    (hroot : ∀ τ, event τ → eval τ P = 0) :
    ((univ.filter event).card : ℚ) / Fintype.card (Fin n → F) ≤ (d : ℚ) / Fintype.card F := by
  calc ((univ.filter event).card : ℚ) / Fintype.card (Fin n → F)
      ≤ ((univ.filter fun τ : Fin n → F => eval τ P = 0).card : ℚ) / Fintype.card (Fin n → F) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast card_le_card fun τ hτ => by
          simp only [mem_filter, mem_univ, true_and] at hτ ⊢
          exact hroot τ hτ
    _ ≤ (P.totalDegree : ℚ) / Fintype.card F := card_roots_ratio_le P hP
    _ ≤ (d : ℚ) / Fintype.card F := by gcongr

section Generic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- `prob` form of fresh-point Schwartz–Zippel with an event that may adapt to `τ`. -/
theorem prob_le_of_root (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) (d : ℕ)
    (hdeg : P.totalDegree ≤ d) (event : (Fin n → F) → Bool)
    (hroot : ∀ τ, event τ = true → eval τ P = 0) :
    prob event ≤ (d : ℚ) / Fintype.card F := by
  rw [prob_fiber_eq]
  exact card_event_ratio_le P hP d hdeg (fun τ => event τ = true) hroot

/-- `Pr_τ[P(τ) = 0] ≤ totalDegree P / |F|` for nonzero `P`, `τ` uniform on all of `F^n`. -/
theorem prob_eval_eq_zero_le (P : MvPolynomial (Fin n) F) (hP : P ≠ 0) :
    prob (fun τ : Fin n → F => decide (eval τ P = 0)) ≤ (P.totalDegree : ℚ) / Fintype.card F :=
  prob_le_of_root P hP _ le_rfl _ fun _ h => of_decide_eq_true h

end Generic
end Cube

section Quadratic
open Polynomial
variable {F : Type} [Field F]
/-- The quadratic aggregation polynomial `a + bX + cX²`. -/
noncomputable def quadPoly (a b c : F) : F[X] := ∑ i : Fin 3, monomial i (![a,b,c] i)

theorem quadPoly_eval (a b c x : F) : (quadPoly a b c).eval x = a + b * x + c * x ^ 2 := by
  simp [quadPoly, eval_finsetSum, eval_monomial, Fin.sum_univ_three]

theorem quadPoly_natDegree_le (a b c : F) : (quadPoly a b c).natDegree ≤ 2 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_monomial_le _ |>.trans (by omega)

theorem quadPoly_ne_zero {a b c : F} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : quadPoly a b c ≠ 0 := by
  intro h0
  have h0' : ∀ i, (![a, b, c] : Fin 3 → F) i = 0 := fun i => by
    classical
    have coeff := congrArg (fun p : F[X] => p.coeff i) h0
    simp only [quadPoly, finsetSum_coeff, coeff_monomial, coeff_zero] at coeff
    rw [Finset.sum_eq_single i] at coeff
    · simpa using coeff
    · intro j _ hji
      exact if_neg (fun e => hji (Fin.ext e))
    · simp
  rcases h with h | h | h
  · exact h (h0' 0)
  · exact h (h0' 1)
  · exact h (h0' 2)


/-- Any event forcing a nonzero quadratic to vanish costs at most two field elements. -/
theorem prob_quad [Fintype F] (a b c : F) (nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (event : F → Bool) (root : ∀ x, event x = true → (quadPoly a b c).eval x = 0) :
    prob event ≤ 2 / (Fintype.card F : ℚ) := by
  apply RoundReduction.prob_le_of_card event 2
  exact (FiberConditioning.card_fiber_le_natDegree id Function.injective_id _
    (quadPoly_ne_zero nz) _ root).trans (quadPoly_natDegree_le a b c)
end Quadratic
end IOPKnowledge.PolynomialTest
