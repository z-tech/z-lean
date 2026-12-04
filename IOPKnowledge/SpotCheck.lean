import IOPKnowledge.ProbBridge
import IOPKnowledge.Conditioning
import Mathlib.Algebra.Group.Pointwise.Set.Basic

namespace IOPKnowledge.SpotCheck

/-- Ordered samples with replacement, including repeated addresses. -/
abbrev QueryTuple (t : ℕ) (n : ℕ+) := Fin t → Fin n

open IOPContract Finset
open scoped BigOperators

/-! ## 1. Generic product counting -/

section Generic

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- One set for every coordinate: `#{Q | ∀ i, Q i ∈ D} = |D| ^ |ι|`. -/
theorem card_filter_forall_mem (D : Finset α) [DecidablePred fun Q : ι → α => ∀ i, Q i ∈ D] :
    (univ.filter fun Q : ι → α => ∀ i, Q i ∈ D).card = D.card ^ Fintype.card ι := by
  rw [← card_univ (α := ι), ← prod_const, ← Fintype.card_piFinset (fun _ : ι => D)]
  congr 1
  ext Q
  simp [Fintype.mem_piFinset]

/-- Product averaging: `Pr_{(a,b)}[e a b] = (Σ_a Pr_b[e a b]) / |A|` (no nonemptiness needed). -/
theorem prob_prod_eq_sum_div {A B : Type} [Fintype A] [Fintype B] (e : A → B → Bool) :
    prob (fun ω : A × B => e ω.1 ω.2) = (∑ a, prob (e a)) / Fintype.card A := by
  unfold prob
  rw [IOPKnowledge.Conditioning.FiberConditioning.card_filter_prod_eq_sum (fun a b => e a b = true), Nat.cast_sum,
    ← sum_div, Fintype.card_prod, Nat.cast_mul, div_div, mul_comm]

/-- Marginal of the first factor (the second factor nonempty). -/
theorem prob_prod_fst {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (e : A → Bool) :
    prob (fun ω : A × B => e ω.1) = prob e := by
  unfold prob
  have h : (univ.filter fun ω : A × B => e ω.1 = true) =
      (univ.filter fun a => e a = true) ×ˢ (univ : Finset B) := by
    ext ω; simp
  rw [h, card_product, card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Marginal of the second factor (the first factor nonempty). -/
theorem prob_prod_snd {A B : Type} [Fintype A] [Fintype B] [Nonempty A] (e : B → Bool) :
    prob (fun ω : A × B => e ω.2) = prob e := by
  unfold prob
  have h : (univ.filter fun ω : A × B => e ω.2 = true) =
      (univ : Finset A) ×ˢ (univ.filter fun b => e b = true) := by
    ext ω; simp
  rw [h, card_product, card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- `prob` of a constant event over a nonempty space. -/
theorem prob_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (b : Bool) :
    prob (fun _ : Ω => b) = if b then 1 else 0 := by
  cases b
  · exact (IOPKnowledge.ProbBridge.prob_eq_zero_iff _).mpr fun _ => rfl
  · exact (IOPKnowledge.ProbBridge.prob_eq_one_iff _).mpr fun _ => rfl

end Generic

/-! ## 2. Uniform affine forms in fresh field challenges -/

section Affine

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]

/-- `ζ ↦ Σ ζ_i c_i` as an additive hom. -/
def linForm (c : ι → F) : (ι → F) →+ F where
  toFun ζ := ∑ i, ζ i * c i
  map_zero' := by simp
  map_add' x y := by simp [add_mul, sum_add_distrib]

omit [DecidableEq ι] [Fintype F] [DecidableEq F] in
theorem linForm_apply (c : ι → F) (ζ : ι → F) : linForm c ζ = ∑ i, ζ i * c i := rfl

omit [Fintype F] [DecidableEq F] in
theorem linForm_surjective (c : ι → F) {i₀ : ι} (h : c i₀ ≠ 0) :
    Function.Surjective (linForm c) := fun v => by
  refine ⟨Pi.single i₀ (v / c i₀), ?_⟩
  rw [linForm_apply, sum_eq_single i₀ (fun i _ hi => by simp [hi])
    (fun h' => absurd (mem_univ _) h'), Pi.single_eq_same, div_mul_cancel₀ _ h]

/-- `Pr_ζ[a + Σ ζ_i c_i = 0] = 1/|F|` whenever some coefficient is nonzero. -/
theorem prob_affine_eq_inv (a : F) (c : ι → F) {i₀ : ι} (h : c i₀ ≠ 0) :
    prob (fun ζ : ι → F => decide (a + ∑ i, ζ i * c i = 0)) = 1 / (Fintype.card F : ℚ) := by
  calc
    _ = prob (fun y : F => decide (y = 0)) := by
      simpa only [linForm_apply, add_comm] using
        ProbBridge.prob_masked_surjective (linForm c) (linForm_surjective c h) a
          (fun y : F => decide (y = 0))
    _ = _ := by
      have hz : (univ.filter fun y : F => decide (y = 0) = true) = {0} := by ext; simp
      simp only [prob, hz, card_singleton, Nat.cast_one]


end Affine

/-! ## 3. The query law (with replacement) -/

section Queries

/-- With replacement: `n ^ t` ordered tuples, repeats included. -/
theorem card_queryTuple (t : ℕ) (n : ℕ+) : Fintype.card (QueryTuple t n) = (n : ℕ) ^ t := by
  simp [QueryTuple]

/-- **queryLaw**: `Pr_Q[∀ i, Q i ∈ D] = (|D|/n)^t` exactly. -/
theorem prob_forall_mem (t : ℕ) (n : ℕ+) (D : Finset (Fin n)) :
    prob (fun Q : QueryTuple t n => decide (∀ i, Q i ∈ D)) = ((D.card : ℚ) / (n : ℕ)) ^ t := by
  rw [IOPKnowledge.ProbBridge.prob_decide, card_filter_forall_mem, card_queryTuple, Fintype.card_fin, div_pow]
  push_cast; rfl

/-- **Two-vector adapter.** One query tuple shared by two words: the joint pass event has
probability `(|{x | P₁ x ∧ P₂ x}|/n)^t` exactly (correlation retained). -/
theorem prob_pass_two (t : ℕ) (n : ℕ+) (P₁ P₂ : Fin n → Prop) [DecidablePred P₁]
    [DecidablePred P₂] :
    prob (fun Q : QueryTuple t n => decide (∀ i, P₁ (Q i) ∧ P₂ (Q i))) =
      (((univ.filter fun x => P₁ x ∧ P₂ x).card : ℚ) / (n : ℕ)) ^ t := by
  rw [← prob_forall_mem]
  congr 1
  funext Q
  simp

end Queries

/-! ## 4. The switch law (queries × fresh linear challenges) -/

section Zeta

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Fixed queries, fresh `ζ`: the fiber probability. -/
theorem prob_zeta_fiber {t : ℕ} {n : ℕ+} (a : F) (r : Fin n → F) (Q : QueryTuple t n) :
    prob (fun ζ : Fin t → F => decide (a + ∑ i, ζ i * r (Q i) = 0)) =
      if ∀ i, Q i ∈ univ.filter (fun x => r x = 0) then (if a = 0 then 1 else 0)
      else 1 / (Fintype.card F : ℚ) := by
  split_ifs with hQ ha
  · have : (fun ζ : Fin t → F => decide (a + ∑ i, ζ i * r (Q i) = 0)) = fun _ => true := by
      funext ζ
      have : ∀ i, r (Q i) = 0 := fun i => by simpa using hQ i
      simp [this, ha]
    rw [this, prob_const]; rfl
  · have : (fun ζ : Fin t → F => decide (a + ∑ i, ζ i * r (Q i) = 0)) = fun _ => false := by
      funext ζ
      have : ∀ i, r (Q i) = 0 := fun i => by simpa using hQ i
      simp [this, ha]
    rw [this, prob_const]; rfl
  · push Not at hQ
    obtain ⟨i₀, hi₀⟩ := hQ
    exact prob_affine_eq_inv a (fun i => r (Q i)) (i₀ := i₀) (by simpa using hi₀)

/-- **Exact switch value.** With `Z = {x | r x = 0}` and `p = (|Z|/n)^t`:
`Pr_{(Q,ζ)}[a + Σ ζ_i r(Q_i) = 0] = p · ([a = 0] − 1/|F|) + 1/|F|`. -/
theorem prob_zeta_eq (t : ℕ) (n : ℕ+) (a : F) (r : Fin n → F) :
    prob (fun ω : QueryTuple t n × (Fin t → F) => decide (a + ∑ i, ω.2 i * r (ω.1 i) = 0)) =
      ((((univ.filter fun x => r x = 0).card : ℚ) / (n : ℕ)) ^ t) *
          ((if a = 0 then 1 else 0) - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) := by
  set Z := univ.filter fun x => r x = 0
  set d : ℚ := (if a = 0 then 1 else 0) - 1 / (Fintype.card F : ℚ)
  refine (prob_prod_eq_sum_div (A := QueryTuple t n) (B := Fin t → F)
    (fun Q ζ => decide (a + ∑ i, ζ i * r (Q i) = 0))).trans ?_
  have hfib : ∀ Q : QueryTuple t n,
      prob (fun ζ : Fin t → F => decide (a + ∑ i, ζ i * r (Q i) = 0)) =
        1 / (Fintype.card F : ℚ) + if ∀ i, Q i ∈ Z then d else 0 := fun Q => by
    rw [prob_zeta_fiber]
    split_ifs <;> simp [d, *]
  simp only [hfib]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul,
    card_filter_forall_mem, card_queryTuple, Fintype.card_fin]
  have hn : ((n : ℕ) : ℚ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr n.ne_zero)
  push_cast
  rw [div_pow]
  field_simp
  ring

/-- **zetaLaw** at a fixed `(t, n, a, r)`. -/
theorem prob_zeta_le (t : ℕ) (n : ℕ+) (a : F) (r : Fin n → F) (A : ℕ)
    (hA : (univ.filter fun x => r x = 0).card ≤ A) :
    prob (fun ω : QueryTuple t n × (Fin t → F) => decide (a + ∑ i, ω.2 i * r (ω.1 i) = 0)) ≤
      ((A : ℚ) / (n : ℕ)) ^ t * (1 - 1 / (Fintype.card F : ℚ)) + 1 / (Fintype.card F : ℚ) := by
  rw [prob_zeta_eq]
  have hq1 : (1 : ℚ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hinv : 1 / (Fintype.card F : ℚ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hq1
  have hp0 : 0 ≤ (((univ.filter fun x => r x = 0).card : ℚ) / (n : ℕ)) ^ t := by positivity
  have hpA : (((univ.filter fun x => r x = 0).card : ℚ) / (n : ℕ)) ^ t ≤ ((A : ℚ) / (n : ℕ)) ^ t := by
    gcongr
  have hind : ((if a = 0 then 1 else 0 : ℚ)) ≤ 1 := by split_ifs <;> norm_num
  gcongr ?_ + _
  calc _ ≤ (((univ.filter fun x => r x = 0).card : ℚ) / (n : ℕ)) ^ t * (1 - 1 / (Fintype.card F : ℚ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hp0
    _ ≤ _ := mul_le_mul_of_nonneg_right hpA (by linarith)

end Zeta


/-- A deterministic opening check on two words. If either word agrees on at most its
declared number of rows, random spot checks on both words have at most the larger error.
Acceptance can include arbitrary additional deterministic tests. -/
theorem paired {t u : ℕ} {n m : ℕ+} (D : Finset (Fin n)) (E : Finset (Fin m))
    {a b : ℕ} (small : D.card ≤ a ∨ E.card ≤ b)
    (event : QueryTuple t n × QueryTuple u m → Bool)
    (reads : ∀ z, event z = true → (∀ i, z.1 i ∈ D) ∧ ∀ i, z.2 i ∈ E) :
    prob event ≤ max (((a : ℚ) / (n : ℕ)) ^ t) (((b : ℚ) / (m : ℕ)) ^ u) := by
  rcases small with h | h
  · refine le_trans (Conditioning.prob_mono (fun z hz => decide_eq_true (reads z hz).1)) ?_
    rw [prob_prod_fst (fun q : QueryTuple t n => decide (∀ i, q i ∈ D)), prob_forall_mem]
    exact le_max_of_le_left (by gcongr)
  · refine le_trans (Conditioning.prob_mono (fun z hz => decide_eq_true (reads z hz).2)) ?_
    rw [prob_prod_snd (fun q : QueryTuple u m => decide (∀ i, q i ∈ E)), prob_forall_mem]
    exact le_max_of_le_right (by gcongr)

end IOPKnowledge.SpotCheck
