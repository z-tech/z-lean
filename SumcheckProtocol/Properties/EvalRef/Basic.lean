import SumcheckProtocol.Src.EvalRef

/-!
# Shared evaluation-form mathematics

Generic lemmas about the reference specification of `Src/EvalRef.lean`, used by
every prover proof and by the symbolic bridge:

* bit decomposition of the MSB Boolean point (`boolPoint_msb_consIdx`,
  `boolPoint_msb_snocIdx`, `boolPoint_msb_catIdx`);
* splitting finite sums along `pairIdx` (`sum_pairIdx`);
* factorization of the Lagrange weight (`chi_consIdx`, `chi_snocIdx`,
  `chi_catIdx`).

None of these mention polynomials or any prover.
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

variable {𝔽 : Type*}

/-! ### MSB Boolean points of composite indices -/

theorem boolPoint_msb_apply [Zero 𝔽] [One 𝔽] {n : ℕ} (k : Fin (2 ^ n)) (i : Fin n) :
    boolPoint_msb (𝔽 := 𝔽) k i = if k.val.testBit (n - 1 - i.val) then 1 else 0 := by
  show (if (BitVec.ofFin k).getLsb (reverseFin i) then (1 : 𝔽) else 0) = _
  rw [BitVec.getLsb, BitVec.toNat_ofFin, reverseFin_val]

@[simp] theorem bitVal_zero [Zero 𝔽] [One 𝔽] : bitVal (𝔽 := 𝔽) 0 = 0 := rfl

@[simp] theorem bitVal_one [Zero 𝔽] [One 𝔽] : bitVal (𝔽 := 𝔽) 1 = 1 := rfl

private theorem ite_testBit_zero_bit [Zero 𝔽] [One 𝔽] (b : Fin 2) :
    (if b.val.testBit 0 then (1 : 𝔽) else 0) = bitVal b := by
  fin_cases b <;> rfl

theorem boolPoint_msb_consIdx [Zero 𝔽] [One 𝔽] {j : ℕ} (b : Fin 2) (a : Fin (2 ^ j)) :
    boolPoint_msb (𝔽 := 𝔽) (consIdx b a) = Fin.cons (bitVal b) (boolPoint_msb a) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [boolPoint_msb_apply, Fin.cons_zero, ← ite_testBit_zero_bit]
    simp only [consIdx, pairIdx, Nat.testBit_two_pow_mul_add _ a.isLt, Fin.val_zero]
    simp
  · rw [boolPoint_msb_apply, Fin.cons_succ, boolPoint_msb_apply]
    simp only [consIdx, pairIdx, Nat.testBit_two_pow_mul_add _ a.isLt, Fin.val_succ]
    simp only [show j + 1 - 1 - (i.val + 1) < j by omega, ↓reduceIte]
    congr 3
    omega

private theorem testBit_two_mul_add (x : ℕ) {y : ℕ} (hy : y < 2) (k : ℕ) :
    (2 * x + y).testBit k = if k < 1 then y.testBit k else x.testBit (k - 1) := by
  simpa using Nat.testBit_two_pow_mul_add x (i := 1) (by simpa using hy) k

theorem boolPoint_msb_snocIdx [Zero 𝔽] [One 𝔽] {j : ℕ} (a : Fin (2 ^ j)) (b : Fin 2) :
    boolPoint_msb (𝔽 := 𝔽) (snocIdx a b) = Fin.snoc (boolPoint_msb a) (bitVal b) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [boolPoint_msb_apply, Fin.snoc_last, ← ite_testBit_zero_bit]
    simp only [snocIdx, pairIdx, Fin.val_last, testBit_two_mul_add _ b.isLt]
    simp
  · rw [boolPoint_msb_apply, Fin.snoc_castSucc, boolPoint_msb_apply]
    simp only [snocIdx, pairIdx, Fin.val_castSucc, testBit_two_mul_add _ b.isLt]
    simp only [show ¬ (j + 1 - 1 - i.val < 1) by omega, ↓reduceIte]
    congr 3
    omega

theorem boolPoint_msb_catIdx [Zero 𝔽] [One 𝔽] {p q n : ℕ} (h : p + q = n)
    (a : Fin (2 ^ p)) (c : Fin (2 ^ q)) :
    boolPoint_msb (𝔽 := 𝔽) (catIdx h a c)
      = fun i => Fin.append (boolPoint_msb a) (boolPoint_msb c) (Fin.cast h.symm i) := by
  subst h
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [boolPoint_msb_apply, Fin.cast_eq_self, Fin.append_left, boolPoint_msb_apply]
    simp only [catIdx, pairIdx, Nat.testBit_two_pow_mul_add _ c.isLt, Fin.val_castAdd]
    simp only [show ¬ (p + q - 1 - i.val < q) by omega, ↓reduceIte]
    congr 3
    omega
  · rw [boolPoint_msb_apply, Fin.cast_eq_self, Fin.append_right, boolPoint_msb_apply]
    simp only [catIdx, pairIdx, Nat.testBit_two_pow_mul_add _ c.isLt, Fin.val_natAdd]
    simp only [show p + q - 1 - (p + i.val) < q by omega, ↓reduceIte]
    congr 3
    omega

/-! ### Splitting sums -/

theorem sum_pairIdx {M : Type*} [AddCommMonoid M] {A B N : ℕ} (h : A * B = N)
    (g : Fin N → M) : ∑ i, g i = ∑ x : Fin A, ∑ y : Fin B, g (pairIdx h x y) := by
  subst h
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => congrArg g (Fin.ext ?_)
  simp only [finProdFinEquiv_apply_val, pairIdx]
  ring

theorem sum_consIdx {M : Type*} [AddCommMonoid M] {j : ℕ} (g : Fin (2 ^ (j + 1)) → M) :
    ∑ i, g i = ∑ b : Fin 2, ∑ a : Fin (2 ^ j), g (consIdx b a) :=
  sum_pairIdx _ g

theorem sum_snocIdx {M : Type*} [AddCommMonoid M] {j : ℕ} (g : Fin (2 ^ (j + 1)) → M) :
    ∑ i, g i = ∑ a : Fin (2 ^ j), ∑ b : Fin 2, g (snocIdx a b) :=
  sum_pairIdx _ g

theorem sum_catIdx {M : Type*} [AddCommMonoid M] {p q n : ℕ} (h : p + q = n)
    (g : Fin (2 ^ n) → M) :
    ∑ i, g i = ∑ a : Fin (2 ^ p), ∑ c : Fin (2 ^ q), g (catIdx h a c) :=
  sum_pairIdx _ g

theorem sum_two_pow_zero {M : Type*} [AddCommMonoid M] (g : Fin (2 ^ 0) → M) :
    ∑ i, g i = g ⟨0, Nat.one_pos⟩ :=
  Fintype.sum_eq_single _ fun x hx => absurd (Fin.ext (by have := x.isLt; simp at this; omega)) hx

/-! ### Factorization of the Lagrange weight -/

section chi
variable [CommRing 𝔽]

@[simp] theorem eqf_bitVal_zero (w : 𝔽) : eqf w (bitVal 0) = 1 - w := by simp [eqf]

@[simp] theorem eqf_bitVal_one (w : 𝔽) : eqf w (bitVal 1) = w := by simp [eqf]

theorem chi_zero (r : Fin 0 → 𝔽) (a : Fin (2 ^ 0)) : chi r a = 1 := by
  simp [chi]

theorem chi_consIdx {j : ℕ} (w : 𝔽) (r : Fin j → 𝔽) (b : Fin 2) (a : Fin (2 ^ j)) :
    chi (Fin.cons w r) (consIdx b a) = eqf w (bitVal b) * chi r a := by
  simp only [chi, boolPoint_msb_consIdx, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem chi_snocIdx {j : ℕ} (r : Fin j → 𝔽) (w : 𝔽) (a : Fin (2 ^ j)) (b : Fin 2) :
    chi (Fin.snoc r w) (snocIdx a b) = chi r a * eqf w (bitVal b) := by
  simp only [chi, boolPoint_msb_snocIdx, Fin.prod_univ_castSucc, Fin.snoc_last,
    Fin.snoc_castSucc]

theorem chi_catIdx {p q n : ℕ} (h : p + q = n) (r : Fin p → 𝔽) (s : Fin q → 𝔽)
    (a : Fin (2 ^ p)) (c : Fin (2 ^ q)) :
    chi (fun i => Fin.append r s (Fin.cast h.symm i)) (catIdx h a c) = chi r a * chi s c := by
  subst h
  simp only [chi, boolPoint_msb_catIdx, Fin.cast_eq_self, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right]

/-- Two Boolean weights form a Kronecker delta. -/
theorem eqf_bitVal_bitVal (b b' : Fin 2) :
    eqf (bitVal (𝔽 := 𝔽) b) (bitVal b') = if b' = b then 1 else 0 := by
  fin_cases b <;> fin_cases b' <;> simp [eqf]

end chi

/-! ### Reference-message congruence and causality -/

/-- `refEval` only depends on the suffix length through its value. -/
theorem refEval_congr_m [CommRing 𝔽] {j m m' n : ℕ} (f : Fin (2 ^ n) → 𝔽)
    (h : j + 1 + m = n) (h' : j + 1 + m' = n) (r : Fin j → 𝔽) (b : Fin 2) :
    refEval f h r b = refEval f h' r b := by
  obtain rfl : m = m' := by omega
  rfl

/-- `refEval` congruence in the suffix length and the challenges. -/
theorem refEval_congr [CommRing 𝔽] {j m m' n : ℕ} (f : Fin (2 ^ n) → 𝔽)
    (h : j + 1 + m = n) (h' : j + 1 + m' = n) {r r' : Fin j → 𝔽} (hr : r = r') (b : Fin 2) :
    refEval f h r b = refEval f h' r' b := by
  subst hr; exact refEval_congr_m f h h' r b

/-- Round `i` of the reference transcript reads only the challenges before `i`. -/
theorem refTranscript_causal [CommRing 𝔽] {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch ch' : Fin n → 𝔽)
    (i : Fin n) (hch : ∀ k : Fin n, k < i → ch k = ch' k) (hi : i.val < (refTranscript f ch).length)
    (hi' : i.val < (refTranscript f ch').length) :
    (refTranscript f ch)[i.val] = (refTranscript f ch')[i.val] := by
  simp only [refTranscript, List.getElem_ofFn]
  congr 1
  funext k
  exact hch _ k.isLt

end SumcheckProtocol.EvalRef
