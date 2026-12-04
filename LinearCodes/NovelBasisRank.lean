import LinearCodes.NovelBasisDegree
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Lagrange

/-! # Rank of a prefix of the LCH14 novel polynomial basis

Every prefix of m normalized novel-basis polynomials spans the polynomials of
degree below m. Therefore its evaluation at any q distinct points, q≤m, is
surjective. No evaluation-rank assumption is used. This includes point zero;
nonzero-point assumptions only arise later when high padding has a vanishing
common factor. Normalizer nonvanishing is kept explicit.
-/
namespace LinearCodes.NovelBasis
open Polynomial
open scoped BigOperators
variable {F : Type*} [Field F]

/-- Extend the finite novel-basis family to a degree-indexed polynomial sequence.
The artificial monomial tail is used only to invoke the general span theorem;
all finite-prefix conclusions below concern the actual novel basis. -/
noncomputable def degreeSequence (beta : ℕ → F) (k : ℕ)
    (h : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0) : Polynomial.Sequence F where
  elems' i := if i < 2^k then basis beta k i else X^i
  degree_eq' i := by
    split_ifs with hi
    · rw [degree_eq_natDegree (basis_nonzero beta k i h), basis_natDegree beta k i hi h]
    · simp

/-- The first m novel-basis polynomials span exactly the degree-<m polynomials. -/
theorem prefix_span_degreeLT (beta : ℕ → F) (k m : ℕ) (hm : m ≤ 2^k)
    (h : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0) :
    Submodule.span F (Set.range (fun i : Fin m => basis beta k i.val)) = degreeLT F m := by
  classical
  let S := degreeSequence beta k h
  have hset : Set.range (fun i : Fin m => basis beta k i.val) = S '' Set.Iio m := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i.val, i.isLt, ?_⟩
      simp [S, degreeSequence, lt_of_lt_of_le i.isLt hm]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      simp [S, degreeSequence, lt_of_lt_of_le hi hm]
  rw [hset]
  apply S.span_degreeLT
  intro i _
  exact isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i))

/-- A degree-bounded polynomial has genuine novel-basis coefficients in the
specified finite prefix, even when some leading coefficients are zero. -/
theorem exists_prefix_coefficients (beta : ℕ → F) (k m : ℕ) (hm : m ≤ 2^k)
    (h : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0) (p : F[X])
    (hp : p.degree < m) :
    ∃ coefficients : Fin m → F,
      (∑ i : Fin m, C (coefficients i) * basis beta k i.val) = p := by
  classical
  have hs : p ∈ Submodule.span F (Set.range (fun i : Fin m => basis beta k i.val)) := by
    rw [prefix_span_degreeLT beta k m hm h]
    exact mem_degreeLT.mpr hp
  obtain ⟨coefficients, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hs
  exact ⟨coefficients, by simpa only [smul_eq_C_mul] using hc⟩

/-- q distinct evaluations of an m-cell novel-basis prefix have full row rank
whenever q≤m≤2^k. The domain points are arbitrary, including zero. -/
theorem prefix_evaluation_surjective (beta : ℕ → F) (k m q : ℕ)
    (hqm : q ≤ m) (hm : m ≤ 2^k)
    (h : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin q → F) (hinj : Function.Injective points) :
    Function.Surjective (encode beta k m q points) := by
  classical
  intro values
  let p := Lagrange.interpolate Finset.univ points values
  have hinj' : Set.InjOn points (Finset.univ : Finset (Fin q)) :=
    fun _ _ _ _ he => hinj he
  have hpq : p.degree < q := by
    simpa [p] using Lagrange.degree_interpolate_lt values hinj'
  have hpm : p.degree < m := lt_of_lt_of_le hpq (by exact_mod_cast hqm)
  obtain ⟨coefficients, hc⟩ := exists_prefix_coefficients beta k m hm h p hpm
  refine ⟨coefficients, ?_⟩
  funext x
  rw [encode_eq_eval, hc]
  exact Lagrange.eval_interpolate_at_node values hinj' (Finset.mem_univ x)

end LinearCodes.NovelBasis
