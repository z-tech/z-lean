import LinearCodes.NovelBasisDegree

/-! Recursive LCH14 butterflies compute novel-basis polynomial evaluation.
Addresses are high-bit-first Boolean tuples; `address` gives their ordinary
integer index. This models the mathematical butterfly, not Rust memory safety
or the correctness of a particular SIMD implementation. -/
namespace LinearCodes.NovelBasis.FFT
open Polynomial
open scoped BigOperators
variable {F : Type} [Field F]

/-- High-bit-first binary addresses, including the unique zero-bit address. -/
def Bits : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

instance : Unique (Bits 0) := inferInstanceAs (Unique Unit)

instance bitsFintype (n : ℕ) : Fintype (Bits n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Bool × Bits n))

/-- Integer represented by the binary address. -/
def address : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | n+1, (b,t) => (if b then 2^n else 0) + address t

/-- Actual additive-subspace point, never a natural-number field cast. -/
def span (beta : ℕ → F) : {n : ℕ} → Bits n → F
  | 0, _ => 0
  | n+1, (b,t) => (if b then beta n else 0) + span beta t

/-- Novel-basis polynomial in recursive coefficient order. -/
noncomputable def polynomial (beta : ℕ → F) : (n : ℕ) → (Bits n → F) → F[X]
  | 0, c => C (c ())
  | n+1, c => polynomial beta n (fun t => c (false,t)) +
      What beta n * polynomial beta n (fun t => c (true,t))

/-- LCH14 forward transform: `(a,b)` becomes `(a+t*b,a+t*b+b)` and recurses
on the two affine half-blocks. The output has the same binary address order. -/
noncomputable def transform (beta : ℕ → F) : (n : ℕ) → F → (Bits n → F) → Bits n → F
  | 0, _, c, _ => c ()
  | n+1, offset, c, (b,s) =>
      let t := (What beta n).eval offset
      if b then transform beta n (offset + beta n)
        (fun i => c (false,i) + t*c (true,i) + c (true,i)) s
      else transform beta n offset (fun i => c (false,i) + t*c (true,i)) s

theorem polynomial_add (beta : ℕ → F) (n : ℕ) (a b : Bits n → F) :
    polynomial beta n (fun i => a i+b i) = polynomial beta n a + polynomial beta n b := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih => simp only [polynomial, ih]; ring

theorem polynomial_smul (beta : ℕ → F) (n : ℕ) (a : F) (c : Bits n → F) :
    polynomial beta n (fun i => a*c i) = C a * polynomial beta n c := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih => simp only [polynomial, ih]; ring

theorem address_lt (n : ℕ) (s : Bits n) : address s < 2^n := by
  induction n with
  | zero => simp [address]
  | succ n ih =>
    rcases s with ⟨b,s⟩
    have hs := ih s
    cases b <;> simp only [address, Bool.false_eq_true, ↓reduceIte, zero_add]
    all_goals rw [pow_succ]; omega

theorem address_injective (n : ℕ) : Function.Injective (@address n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim a b
  | succ n ih =>
    rintro ⟨a,s⟩ ⟨b,t⟩ hab
    have hs := address_lt n s
    have ht := address_lt n t
    cases a <;> cases b <;> simp only [address, Bool.false_eq_true, ↓reduceIte, zero_add] at hab
    · exact congrArg (fun x => (false,x)) (ih hab)
    · omega
    · omega
    · exact congrArg (fun x => (true,x)) (ih (by omega))

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Bool × Bits n) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ, mul_comm]

/-- The tuple indexing is a bijective reindexing of the standard integer order. -/
noncomputable def addressEquiv (n : ℕ) : Bits n ≃ Fin (2^n) :=
  Equiv.ofBijective (fun s => ⟨address s,address_lt n s⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun _ _ h => address_injective n (congrArg Fin.val h), by simp [card_bits]⟩)

theorem basis_succ (beta : ℕ → F) (n i : ℕ) :
    basis beta (n+1) i = basis beta n i * (if i.testBit n then What beta n else 1) := by
  simp [basis, Finset.prod_filter, Finset.prod_range_succ]

theorem basis_succ_low (beta : ℕ → F) (n i : ℕ) (hi : i < 2^n) :
    basis beta (n+1) i = basis beta n i := by
  rw [basis_succ, Nat.testBit_lt_two_pow hi]
  simp

theorem basis_succ_high (beta : ℕ → F) (n i : ℕ) (hi : i < 2^n) :
    basis beta (n+1) (2^n+i) = What beta n * basis beta n i := by
  rw [basis_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
  simp only [Bool.not_false, ↓reduceIte]
  have htail : basis beta n (2^n+i) = basis beta n i := by
    unfold basis
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨hj,hbit⟩
    · exact ⟨hj, by simpa [Nat.testBit_two_pow_add_gt hj i] using hbit⟩
    · exact ⟨hj, by simpa [Nat.testBit_two_pow_add_gt hj i] using hbit⟩
  rw [htail, mul_comm]

/-- The recursive polynomial is exactly the imported product-basis polynomial,
not an independently chosen evaluation model. -/
theorem polynomial_eq_sum (beta : ℕ → F) (n : ℕ) (c : Bits n → F) :
    polynomial beta n c = ∑ s : Bits n, C (c s) * basis beta n (address s) := by
  induction n with
  | zero =>
    simp only [polynomial, address, basis_zero_bits, mul_one]
    rw [Fintype.sum_unique]
    rfl
  | succ n ih =>
    change polynomial beta n (fun t => c (false,t)) +
      What beta n * polynomial beta n (fun t => c (true,t)) =
      ∑ s : Bool × Bits n, C (c s) * basis beta (n+1) (@address (n+1) s)
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [ih, ih, Finset.mul_sum]
    simp only [address, Bool.false_eq_true, ↓reduceIte, zero_add]
    simp_rw [basis_succ_low beta n _ (address_lt n _),
      basis_succ_high beta n _ (address_lt n _)]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring

/-- Reindexing by integer address recovers the precise coefficient convention
of `encode`: bit j selects the normalized subspace polynomial What_j. -/
theorem polynomial_eq_standard (beta : ℕ → F) (n : ℕ) (c : Fin (2^n) → F) :
    polynomial beta n (fun s => c (addressEquiv n s)) =
      ∑ i : Fin (2^n), C (c i) * basis beta n i.val := by
  rw [polynomial_eq_sum]
  exact Fintype.sum_equiv (addressEquiv n) _ _ (fun _ => rfl)

/-- Explicit zero extension used when the code domain exceeds message length. -/
def zeroExtend {m N : ℕ} (c : Fin m → F) : Fin N → F :=
  fun i => if h : i.val < m then c ⟨i.val,h⟩ else 0

theorem encode_zeroExtend (beta : ℕ → F) (k m N D : ℕ) (hm : m ≤ N)
    (dom : Fin D → F) (c : Fin m → F) (x : Fin D) :
    encode beta k N D dom (zeroExtend c) x = encode beta k m D dom c x := by
  classical
  let term : ℕ → F := fun j =>
    (if h : j < m then c ⟨j,h⟩ else 0) * (basis beta k j).eval (dom x)
  have hbig : encode beta k N D dom (zeroExtend c) x = ∑ j ∈ Finset.range N, term j := by
    exact Fin.sum_univ_eq_sum_range term N
  have hsmall : encode beta k m D dom c x = ∑ j ∈ Finset.range m, term j := by
    rw [← Fin.sum_univ_eq_sum_range term m]
    apply Finset.sum_congr rfl
    intro j _
    simp [term, j.isLt]
  rw [hbig,hsmall]
  symm
  apply Finset.sum_subset (Finset.range_mono hm)
  intro j _ hj
  simp only [Finset.mem_range] at hj
  simp [term, hj]

/-- Each butterfly is invertible: subtracting its two outputs recovers the
high coefficient, then the low coefficient follows. This holds over any field
and does not assume correctness of the transform or a decoding oracle. -/
theorem transform_injective (beta : ℕ → F) (n : ℕ) (offset : F) :
    Function.Injective (transform beta n offset) := by
  induction n generalizing offset with
  | zero =>
    intro a b hab
    funext s
    exact congrFun hab s
  | succ n ih =>
    intro a b hab
    let t := (What beta n).eval offset
    have hlo : (fun s => a (false,s)+t*a (true,s)) =
        (fun s => b (false,s)+t*b (true,s)) := by
      apply ih offset
      funext s
      exact congrFun hab (false,s)
    have hhi : (fun s => a (false,s)+t*a (true,s)+a (true,s)) =
        (fun s => b (false,s)+t*b (true,s)+b (true,s)) := by
      apply ih (offset+beta n)
      funext s
      exact congrFun hab (true,s)
    funext s
    rcases s with ⟨bit,s⟩
    have hl := congrFun hlo s
    have hh := congrFun hhi s
    cases bit
    · linear_combination (1+t)*hl-t*hh
    · linear_combination hh-hl

section CharTwo
variable [CharP F 2]

theorem What_span (beta : ℕ → F) (j n : ℕ) (hn : n ≤ j) (s : Bits n) :
    (What beta j).eval (span beta s) = 0 := by
  induction n with
  | zero => simp [span, What]
  | succ n ih =>
    rcases s with ⟨b,s⟩
    cases b
    · simpa [span] using ih (by omega) s
    · simp only [span, ↓reduceIte, What_eval_add]
      rw [What_eval_lower beta j n (by omega), ih (by omega) s, zero_add]

/-- The nth normalized subspace polynomial reads the high bit of an
(n+1)-bit subspace address. This also proves the domain has no collisions. -/
theorem What_span_top (beta : ℕ → F) (n : ℕ)
    (h : (Wpoly beta n).eval (beta n) ≠ 0) (b : Bool) (s : Bits n) :
    (What beta n).eval (span beta (n := n+1) (b,s)) = if b then 1 else 0 := by
  cases b
  · simpa [span] using What_span beta n n (le_refl _) s
  · simp only [span, ↓reduceIte, What_eval_add]
    rw [What_eval_self beta n h, What_span beta n n (le_refl _) s, add_zero]

theorem span_injective (beta : ℕ → F) (n : ℕ)
    (h : ∀ j < n, (Wpoly beta j).eval (beta j) ≠ 0) :
    Function.Injective (@span F _ beta n) := by
  induction n with
  | zero => intro a b _; exact Subsingleton.elim a b
  | succ n ih =>
    rintro ⟨a,s⟩ ⟨b,t⟩ hst
    have hb : a=b := by
      have he := congrArg (fun x => (What beta n).eval x) hst
      rw [What_span_top beta n (h n (by omega)),
        What_span_top beta n (h n (by omega))] at he
      cases a <;> cases b <;> simp_all
    subst b
    apply congrArg (fun x : Bits n => (a,x))
    apply ih (fun j hj => h j (by omega))
    cases a <;> simpa [span] using hst

/-- The encoded affine domain consists of 2^n distinct field elements. -/
theorem affine_domain_injective (beta : ℕ → F) (n : ℕ)
    (h : ∀ j < n, (Wpoly beta j).eval (beta j) ≠ 0) (offset : F) :
    Function.Injective (fun i : Fin (2^n) => offset + span beta ((addressEquiv n).symm i)) := by
  intro i j hij
  exact (addressEquiv n).symm.injective
    (span_injective beta n h (add_left_cancel hij))

theorem transform_eq_eval (beta : ℕ → F) (n : ℕ)
    (h : ∀ j < n, (Wpoly beta j).eval (beta j) ≠ 0)
    (offset : F) (c : Bits n → F) (s : Bits n) :
    transform beta n offset c s = (polynomial beta n c).eval (offset + span beta s) := by
  induction n generalizing offset with
  | zero => simp [transform, polynomial, span]
  | succ n ih =>
    rcases s with ⟨b,s⟩
    have hn : ∀ j < n, (Wpoly beta j).eval (beta j) ≠ 0 := fun j hj => h j (by omega)
    have he : (What beta n).eval (offset + span beta s) = (What beta n).eval offset := by
      rw [What_eval_add, What_span beta n n (le_refl _) s, add_zero]
    have he' : (What beta n).eval ((offset+beta n) + span beta s) =
        (What beta n).eval offset + 1 := by
      rw [What_eval_add, What_span beta n n (le_refl _) s, add_zero,
        butterfly_shift beta n offset (h n (by omega))]
    cases b
    · simp only [transform, Bool.false_eq_true, ↓reduceIte, span, zero_add]
      rw [ih hn, polynomial_add, polynomial_smul]
      simp only [polynomial, eval_add, eval_mul, eval_C, he]
    · simp only [transform, ↓reduceIte, span]
      rw [ih hn, polynomial_add, polynomial_add, polynomial_smul]
      simp only [polynomial, eval_add, eval_mul, eval_C]
      rw [← add_assoc offset (beta n) (span beta s), he']
      ring

/-- Full forward additive-FFT/evaluation identity on the affine subspace,
with the exact natural-number coefficient reindexing used by the encoder. -/
theorem transform_eq_encode (beta : ℕ → F) (n : ℕ)
    (h : ∀ j < n, (Wpoly beta j).eval (beta j) ≠ 0)
    (offset : F) (c : Fin (2^n) → F) (i : Fin (2^n)) :
    transform beta n offset (fun s => c (addressEquiv n s)) ((addressEquiv n).symm i) =
      encode beta n (2^n) (2^n)
        (fun j => offset + span beta ((addressEquiv n).symm j)) c i := by
  rw [transform_eq_eval beta n h, polynomial_eq_standard]
  exact (encode_eq_eval beta n (2^n) (2^n)
    (fun j => offset + span beta ((addressEquiv n).symm j)) c i).symm

/-- Encoder correctness for every message length up to the FFT domain size,
including the exact zero padding performed by the implementation. -/
theorem transform_zeroExtend_eq_encode (beta : ℕ → F) (n m : ℕ)
    (hm : m ≤ 2^n) (h : ∀ j < n, (Wpoly beta j).eval (beta j) ≠ 0)
    (offset : F) (c : Fin m → F) (i : Fin (2^n)) :
    transform beta n offset (fun s => zeroExtend c (addressEquiv n s))
      ((addressEquiv n).symm i) =
      encode beta n m (2^n)
        (fun j => offset + span beta ((addressEquiv n).symm j)) c i := by
  rw [transform_eq_encode beta n h]
  exact encode_zeroExtend beta n m (2^n) (2^n) hm _ c i

/-- Distinct coefficient vectors define distinct novel-basis polynomials.
This is derived from the proved invertible transform and encoder identity. -/
theorem message_polynomial_injective (beta : ℕ → F) (n m : ℕ) (hm : m ≤ 2^n)
    (h : ∀ j < n, (Wpoly beta j).eval (beta j) ≠ 0) :
    Function.Injective (fun c : Fin m → F =>
      ∑ i : Fin m, C (c i) * basis beta n i.val) := by
  intro a b hab
  change (∑ i : Fin m, C (a i) * basis beta n i.val) =
    (∑ i : Fin m, C (b i) * basis beta n i.val) at hab
  have htrans : transform beta n 0 (fun s => zeroExtend a (addressEquiv n s)) =
      transform beta n 0 (fun s => zeroExtend b (addressEquiv n s)) := by
    funext s
    have ha := transform_zeroExtend_eq_encode beta n m hm h 0 a (addressEquiv n s)
    have hb := transform_zeroExtend_eq_encode beta n m hm h 0 b (addressEquiv n s)
    simp only [Equiv.symm_apply_apply] at ha hb
    rw [ha,hb,encode_eq_eval,encode_eq_eval,hab]
  have hcoeff := transform_injective beta n 0 htrans
  funext i
  let ix : Fin (2^n) := ⟨i.val,lt_of_lt_of_le i.isLt hm⟩
  have hi := congrFun hcoeff ((addressEquiv n).symm ix)
  simpa [zeroExtend, ix, i.isLt] using hi

end CharTwo
end LinearCodes.NovelBasis.FFT
