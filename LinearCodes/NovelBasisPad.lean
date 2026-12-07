import LinearCodes.NovelBasisFFT

/-! # The actual novel-basis high-pad factor and affine-domain nonvanishing

Rust puts the random pad at coefficient offset `2^8*L`, with at most `2^8`
pad coefficients, and evaluates on `beta 64 + span(beta 0,...,beta(d-1))`.
The results below prove the corresponding factorization and nonvanishing for
general block exponent r and shift index N. Nonzero basis normalizers remain
explicit hypotheses; this does not silently instantiate the concrete GF128
polynomial basis or prove a complete transcript simulator. -/
namespace LinearCodes.NovelBasis.Pad
open Polynomial
open scoped BigOperators
variable {F : Type} [Field F]

/-- Disjoint low/high index bits make consecutive pad-basis elements share
one polynomial factor. No carry occurs because j is inside the aligned block. -/
theorem basis_block_factor (beta : ℕ → F) (k r L j : ℕ) (hj : j < 2^r) :
    basis beta k (2^r*L+j) = basis beta k (2^r*L) * basis beta k j := by
  simp only [basis, Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  rw [Nat.testBit_two_pow_mul_add L hj, Nat.testBit_two_pow_mul]
  by_cases ht : t < r
  · simp [ht, Nat.not_le_of_lt ht]
  · have hrt : r ≤ t := Nat.le_of_not_gt ht
    have hpow : 2^r ≤ 2^t := Nat.pow_le_pow_right (by decide) hrt
    have hjt := Nat.testBit_lt_two_pow (lt_of_lt_of_le hj hpow)
    simp [ht, hrt, hjt]

/-- Evaluation-level form used in the padding linear map. -/
theorem basis_block_eval (beta : ℕ → F) (k r L j : ℕ) (hj : j < 2^r) (x : F) :
    (basis beta k (2^r*L+j)).eval x =
      (basis beta k (2^r*L)).eval x * (basis beta k j).eval x := by
  rw [basis_block_factor beta k r L j hj, eval_mul]

/-- The native consecutive high-pad polynomial is a common factor times a
low-degree novel-basis polynomial; this is not a monomial-basis substitution. -/
theorem pad_eval_factor (beta : ℕ → F) (k r L p : ℕ) (hp : p ≤ 2^r)
    (coins : Fin p → F) (x : F) :
    (∑ j : Fin p, coins j * (basis beta k (2^r*L+j.val)).eval x) =
      (basis beta k (2^r*L)).eval x *
        ∑ j : Fin p, coins j * (basis beta k j.val).eval x := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [basis_block_eval beta k r L j.val (lt_of_lt_of_le j.isLt hp) x]
  ring

/-- Roots of each subspace polynomial remain roots at every higher level. -/
theorem Wpoly_root_mono (beta : ℕ → F) (j N : ℕ) (hj : j ≤ N) (x : F)
    (root : (Wpoly beta j).eval x = 0) : (Wpoly beta N).eval x = 0 := by
  induction N with
  | zero =>
    have heq : j=0 := by omega
    subst j
    exact root
  | succ N ih =>
    by_cases heq : j=N+1
    · subst j; exact root
    · have hjN : j ≤ N := by omega
      simp [Wpoly_succ, ih hjN]

section CharTwo
variable [CharP F 2]

/-- W_N vanishes on the entire lower Boolean span, without dividing by any
normalizer or identifying a natural-number cast with a characteristic-two bit. -/
theorem Wpoly_eval_span (beta : ℕ → F) (N d : ℕ) (hd : d ≤ N) (s : FFT.Bits d) :
    (Wpoly beta N).eval (FFT.span beta s) = 0 := by
  induction d with
  | zero => simp [FFT.span]
  | succ d ih =>
    rcases s with ⟨b,s⟩
    cases b
    · simpa [FFT.span] using ih (by omega) s
    · simp only [FFT.span, ↓reduceIte, Wpoly_eval_add]
      rw [Wpoly_eval_lower beta N d (by omega), ih (by omega) s, zero_add]

/-- The top subspace polynomial is a nonzero constant on the shifted domain. -/
theorem Wpoly_eval_affine (beta : ℕ → F) (N d : ℕ) (hd : d ≤ N) (s : FFT.Bits d) :
    (Wpoly beta N).eval (beta N + FFT.span beta s) = (Wpoly beta N).eval (beta N) := by
  rw [Wpoly_eval_add, Wpoly_eval_span beta N d hd s, add_zero]

/-- No lower subspace polynomial can vanish at a point where W_N is nonzero. -/
theorem Wpoly_eval_affine_ne_zero (beta : ℕ → F) (N d j : ℕ)
    (hd : d ≤ N) (hj : j ≤ N)
    (normalizer : (Wpoly beta N).eval (beta N) ≠ 0) (s : FFT.Bits d) :
    (Wpoly beta j).eval (beta N + FFT.span beta s) ≠ 0 := by
  intro root
  have top := Wpoly_root_mono beta j N hj _ root
  rw [Wpoly_eval_affine beta N d hd s] at top
  exact normalizer top

/-- Each selected normalized basis factor is nonzero on the affine coset. -/
theorem What_eval_affine_ne_zero (beta : ℕ → F) (N d j : ℕ)
    (hd : d ≤ N) (hj : j ≤ N)
    (top : (Wpoly beta N).eval (beta N) ≠ 0)
    (normalizer : (Wpoly beta j).eval (beta j) ≠ 0) (s : FFT.Bits d) :
    (What beta j).eval (beta N + FFT.span beta s) ≠ 0 := by
  simp only [What, eval_mul, eval_C]
  exact mul_ne_zero (inv_ne_zero normalizer)
    (Wpoly_eval_affine_ne_zero beta N d j hd hj top s)

/-- In particular, the shared high-pad factor has no zero on the actual
shifted domain, for every coefficient index using bits at most N. -/
theorem basis_eval_affine_ne_zero (beta : ℕ → F) (N d k i : ℕ)
    (hd : d ≤ N) (hk : k ≤ N+1)
    (normalizers : ∀ j ≤ N, (Wpoly beta j).eval (beta j) ≠ 0) (s : FFT.Bits d) :
    (basis beta k i).eval (beta N + FFT.span beta s) ≠ 0 := by
  rw [basis, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hjN : j ≤ N := by omega
  exact What_eval_affine_ne_zero beta N d j hd hjN
    (normalizers N (le_refl _)) (normalizers j hjN) s

end CharTwo
end LinearCodes.NovelBasis.Pad
