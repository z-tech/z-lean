import SumcheckProtocol.Src.EvalRef

/-!
# Shared evaluation-form mathematics

Index layer and Lagrange-weight algebra, used by every prover proof, by the
symbolic bridge and by the MSB-native symbolic comparison proof:

* MSB bits of a concatenation are the concatenated bits (`boolPoint_msb_catIdx`,
  one `Nat.testBit` computation); prepending/appending a bit are the instances
  `p = 1` / `q = 1`, via Mathlib's `Fin.cons_eq_append` / `Fin.snoc_eq_append`.
* Sums split along `catIdx` because it is `finProdFinEquiv` (`sum_pairIdx`).
* `χ` is a product over coordinates, so it factorizes over concatenated blocks
  (`chi_catIdx`) and is a Kronecker delta on Boolean pairs (`eqf_bitVal_bitVal`).
* The recursive `[0,1]`-domain sum is an MSB `Fin (2^m)` sum
  (`sumOverDomainRecursive_bool_msb`), with no bit reversal.

Nothing here mentions polynomials or a prover.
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

@[simp] theorem pairIdx_val {A B N : ℕ} (h : A * B = N) (x : Fin A) (y : Fin B) :
    (pairIdx h x y).val = B * x.val + y.val := by
  simp [pairIdx, Nat.add_comm]

/-- MSB bits of a concatenation: the bits of `a`, then the bits of `c`. -/
theorem boolPoint_msb_catIdx [Zero 𝔽] [One 𝔽] {p q n : ℕ} (h : p + q = n)
    (a : Fin (2 ^ p)) (c : Fin (2 ^ q)) :
    boolPoint_msb (𝔽 := 𝔽) (catIdx h a c)
      = fun i => Fin.append (boolPoint_msb a) (boolPoint_msb c) (Fin.cast h.symm i) := by
  subst h
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [boolPoint_msb_apply, Fin.cast_eq_self, Fin.append_left, boolPoint_msb_apply]
    simp only [catIdx, pairIdx_val, Nat.testBit_two_pow_mul_add _ c.isLt, Fin.val_castAdd]
    simp only [show ¬ (p + q - 1 - i.val < q) by omega, ↓reduceIte]
    congr 3
    omega
  · rw [boolPoint_msb_apply, Fin.cast_eq_self, Fin.append_right, boolPoint_msb_apply]
    simp only [catIdx, pairIdx_val, Nat.testBit_two_pow_mul_add _ c.isLt, Fin.val_natAdd]
    simp only [show p + q - 1 - (p + i.val) < q by omega, ↓reduceIte]
    congr 3
    omega

/-- A single bit as a one-variable Boolean point. -/
theorem boolPoint_msb_bit [Zero 𝔽] [One 𝔽] (b : Fin 2) :
    boolPoint_msb (𝔽 := 𝔽) (n := 1) b = Fin.cons (bitVal b) Fin.elim0 := by
  funext i
  rw [Subsingleton.elim i 0, boolPoint_msb_apply, Fin.cons_zero]
  fin_cases b <;> rfl

theorem boolPoint_msb_consIdx [Zero 𝔽] [One 𝔽] {j : ℕ} (b : Fin 2) (a : Fin (2 ^ j)) :
    boolPoint_msb (𝔽 := 𝔽) (consIdx b a) = Fin.cons (bitVal b) (boolPoint_msb a) := by
  refine (boolPoint_msb_catIdx (Nat.add_comm 1 j) (b : Fin (2 ^ 1)) a).trans ?_
  rw [boolPoint_msb_bit, Fin.cons_eq_append (bitVal b) (boolPoint_msb a)]
  rfl

theorem boolPoint_msb_snocIdx [Zero 𝔽] [One 𝔽] {j : ℕ} (a : Fin (2 ^ j)) (b : Fin 2) :
    boolPoint_msb (𝔽 := 𝔽) (snocIdx a b) = Fin.snoc (boolPoint_msb a) (bitVal b) := by
  refine (boolPoint_msb_catIdx (p := j) (q := 1) rfl a b).trans ?_
  rw [boolPoint_msb_bit, Fin.snoc_eq_append]
  rfl

theorem boolPoint_msb_bool [Zero 𝔽] [One 𝔽] {n : ℕ} (k : Fin (2 ^ n)) (i : Fin n) :
    boolPoint_msb (𝔽 := 𝔽) k i = 0 ∨ boolPoint_msb (𝔽 := 𝔽) k i = 1 := by
  rw [boolPoint_msb_apply]; split <;> simp

/-! ### Splitting sums -/

theorem sum_pairIdx {M : Type*} [AddCommMonoid M] {A B N : ℕ} (h : A * B = N)
    (g : Fin N → M) : ∑ i, g i = ∑ x : Fin A, ∑ y : Fin B, g (pairIdx h x y) := by
  subst h
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]
  exact Finset.sum_congr rfl fun x _ => congrArg g (Fin.ext (by simp; omega))

theorem sum_catIdx {M : Type*} [AddCommMonoid M] {p q n : ℕ} (h : p + q = n)
    (g : Fin (2 ^ n) → M) :
    ∑ i, g i = ∑ a : Fin (2 ^ p), ∑ c : Fin (2 ^ q), g (catIdx h a c) :=
  sum_pairIdx _ g

theorem sum_consIdx {M : Type*} [AddCommMonoid M] {j : ℕ} (g : Fin (2 ^ (j + 1)) → M) :
    ∑ i, g i = ∑ b : Fin 2, ∑ a : Fin (2 ^ j), g (consIdx b a) :=
  sum_catIdx (Nat.add_comm 1 j) g

theorem sum_snocIdx {M : Type*} [AddCommMonoid M] {j : ℕ} (g : Fin (2 ^ (j + 1)) → M) :
    ∑ i, g i = ∑ a : Fin (2 ^ j), ∑ b : Fin 2, g (snocIdx a b) :=
  sum_catIdx (p := j) (q := 1) rfl g

theorem sum_two_pow_zero {M : Type*} [AddCommMonoid M] (g : Fin (2 ^ 0) → M) :
    ∑ i, g i = g ⟨0, Nat.one_pos⟩ :=
  Fintype.sum_eq_single _ fun x hx => absurd (Fin.ext (by have := x.isLt; simp at this; omega)) hx

/-! ### Boolean-domain sums -/

/-- The recursive Boolean-domain sum is the `Fin (2^m)` sum over MSB Boolean points. -/
theorem sumOverDomainRecursive_bool_msb [CommRing 𝔽] {β : Type*} [AddCommMonoid β] :
    ∀ {m : ℕ} (F : (Fin m → 𝔽) → β),
      sumOverDomainRecursive [(0 : 𝔽), 1] (· + ·) 0 F
        = ∑ c : Fin (2 ^ m), F (boolPoint_msb c)
  | 0, F => by
      rw [sumOverDomainRecursive.eq_zero, sum_two_pow_zero]
      exact congrArg F (Subsingleton.elim _ _)
  | m + 1, F => by
      rw [sumOverDomainRecursive.eq_succ, sum_consIdx, Fin.sum_univ_two]
      simp only [List.foldl_cons, List.foldl_nil, zero_add, sumOverDomainRecursive_bool_msb,
        boolPoint_msb_consIdx, bitVal_zero, bitVal_one]
      rfl

/-- The challenge prefix of round `i+1` is `ch 0` followed by the round-`i` prefix of the tail. -/
theorem prefixOf_succ {n : ℕ} {α : Type*} (ch : Fin (n + 1) → α) (i : Fin n) :
    prefixOf ch i.succ = Fin.cons (ch 0) (prefixOf (fun j => ch j.succ) i) := by
  funext k
  refine Fin.cases rfl (fun k => rfl) k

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

theorem chi_append {p q : ℕ} (r : Fin p → 𝔽) (s : Fin q → 𝔽) (a : Fin (2 ^ p))
    (c : Fin (2 ^ q)) : chi (Fin.append r s) (catIdx rfl a c) = chi r a * chi s c :=
  chi_catIdx rfl r s a c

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
