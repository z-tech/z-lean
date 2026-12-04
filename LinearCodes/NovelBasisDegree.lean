import LinearCodes.NovelBasis
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.BitIndices
import Mathlib.Tactic

/-! Exact degree bounds for the LCH14 recurrence used by `rust/zook3`.
The definitions are in `LinearCodes.NovelBasis`. Normalization
denominators are explicit hypotheses; no independence theorem is
silently assumed for the concrete GF128 bit basis. -/
namespace LinearCodes.NovelBasis
open Polynomial
open scoped BigOperators
variable {F : Type*} [Field F]

theorem Wpoly_monic_degree (beta : ℕ → F) (j : ℕ) :
    (Wpoly beta j).IsMonicOfDegree (2 ^ j) := by
  induction j with
  | zero => simpa [Wpoly] using isMonicOfDegree_X F
  | succ j ih =>
    rw [Wpoly_succ]
    have h := ih.mul (ih.add_right (q := C ((Wpoly beta j).eval (beta j)))
      (by simp))
    simpa [pow_succ, Nat.mul_two] using h

theorem Wpoly_natDegree (beta : ℕ → F) (j : ℕ) :
    (Wpoly beta j).natDegree = 2 ^ j :=
  (Wpoly_monic_degree beta j).natDegree_eq

theorem What_nonzero (beta : ℕ → F) (j : ℕ)
    (h : (Wpoly beta j).eval (beta j) ≠ 0) : What beta j ≠ 0 := by
  apply mul_ne_zero
  · exact C_ne_zero.mpr (inv_ne_zero h)
  · exact (Wpoly_monic_degree beta j).monic.ne_zero

theorem What_natDegree (beta : ℕ → F) (j : ℕ)
    (h : (Wpoly beta j).eval (beta j) ≠ 0) :
    (What beta j).natDegree = 2 ^ j := by
  rw [What, natDegree_C_mul (inv_ne_zero h), Wpoly_natDegree]

theorem selected_bits (k i : ℕ) (hi : i < 2 ^ k) :
    (Finset.range k).filter (fun j => i.testBit j) = i.bitIndices.toFinset := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_,h⟩
    have hpow := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr h)
    by_contra hn
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_not_gt hn)
    omega

theorem basis_nonzero (beta : ℕ → F) (k i : ℕ)
    (h : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0) : basis beta k i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact What_nonzero beta j (h j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))

theorem basis_natDegree (beta : ℕ → F) (k i : ℕ) (hi : i < 2 ^ k)
    (h : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0) :
    (basis beta k i).natDegree = i := by
  unfold basis
  rw [natDegree_prod _ _ (fun j hj => What_nonzero beta j
    (h j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)))]
  have he : (∑ j ∈ (Finset.range k).filter (fun j => i.testBit j),
      (What beta j).natDegree) = ∑ j ∈ (Finset.range k).filter (fun j => i.testBit j), 2^j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact What_natDegree beta j (h j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  rw [he, selected_bits k i hi]
  simpa using (List.sum_toFinset (f := fun j => 2^j) Nat.bitIndices_nodup).trans
    (Nat.sum_map_two_pow_bitIndices i)

/-- A message of length m is a polynomial of degree strictly below m,
including messages with leading zero coefficients. -/
theorem message_natDegree_lt (beta : ℕ → F) (k m : ℕ) (hm : 0 < m)
    (hsize : m ≤ 2^k)
    (h : ∀ j < k, (Wpoly beta j).eval (beta j) ≠ 0) (c : Fin m → F) :
    (∑ i : Fin m, C (c i) * basis beta k i.val).natDegree < m := by
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := m-1) _ _ ?_)
    (Nat.sub_lt hm (by decide : 0 < 1))
  intro i _
  calc
    (C (c i) * basis beta k i.val).natDegree ≤ (basis beta k i.val).natDegree :=
      natDegree_C_mul_le _ _
    _ = i.val := basis_natDegree beta k i.val (lt_of_lt_of_le i.isLt hsize) h
    _ ≤ m - 1 := Nat.le_sub_one_of_lt i.isLt

theorem encode_eq_eval (beta : ℕ → F) (k m D : ℕ) (dom : Fin D → F)
    (c : Fin m → F) (x : Fin D) :
    encode beta k m D dom c x =
      (∑ i : Fin m, C (c i) * basis beta k i.val).eval (dom x) := by
  simp [encode, Polynomial.eval_finsetSum]

section CharTwo
variable [CharP F 2]

@[simp] theorem Wpoly_eval_zero (beta : ℕ → F) (j : ℕ) :
    (Wpoly beta j).eval 0 = 0 := by
  induction j with
  | zero => simp [Wpoly]
  | succ j ih => simp [Wpoly_succ, ih]

theorem Wpoly_eval_add (beta : ℕ → F) (j : ℕ) (x y : F) :
    (Wpoly beta j).eval (x+y) = (Wpoly beta j).eval x + (Wpoly beta j).eval y := by
  induction j with
  | zero => simp [Wpoly]
  | succ j ih =>
    simp only [Wpoly_succ, eval_mul, eval_add, eval_C, ih]
    have h2 : (2:F)=0 := CharTwo.two_eq_zero
    linear_combination (Wpoly beta j).eval x * (Wpoly beta j).eval y * h2

theorem Wpoly_eval_lower (beta : ℕ → F) (j i : ℕ) (hi : i < j) :
    (Wpoly beta j).eval (beta i) = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij : i=j
    · subst i
      simp [Wpoly_succ, CharTwo.add_self_eq_zero]
    · have hi' : i < j := by omega
      simp [Wpoly_succ, ih hi']

theorem What_eval_add (beta : ℕ → F) (j : ℕ) (x y : F) :
    (What beta j).eval (x+y) = (What beta j).eval x + (What beta j).eval y := by
  simp [What, Wpoly_eval_add, mul_add]

theorem What_eval_self (beta : ℕ → F) (j : ℕ)
    (h : (Wpoly beta j).eval (beta j) ≠ 0) : (What beta j).eval (beta j)=1 := by
  simp [What, h]

theorem What_eval_lower (beta : ℕ → F) (j i : ℕ) (hi : i < j) :
    (What beta j).eval (beta i)=0 := by simp [What, Wpoly_eval_lower beta j i hi]

/-- The actual two coefficients of the LCH14 butterfly differ by one on
the paired affine blocks. No hypothesis that encode already equals FFT. -/
theorem butterfly_shift (beta : ℕ → F) (j : ℕ) (x : F)
    (h : (Wpoly beta j).eval (beta j) ≠ 0) :
    (What beta j).eval (x+beta j) = (What beta j).eval x + 1 := by
  rw [What_eval_add, What_eval_self beta j h]

end CharTwo
end LinearCodes.NovelBasis
