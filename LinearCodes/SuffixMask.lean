import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic

/-!
# Suffix-selector masks for sumcheck

Cube sums with arbitrary fixed prefixes, and their bit-indexed representation.
`cube_sufMask_gen` holds in every commutative ring when the summands after the bound
prefix sum to zero over `{0, 1}`; `cube_sufMask` drops that requirement in characteristic two. These identities are independent of protocol schedules and coins.
-/

namespace LinearCodes.SuffixMask

open Finset
open scoped BigOperators

section Cube
variable {F : Type*} [CommRing F]

/-- `∏_{l > j} X_l` -/
def sufProd {μ : ℕ} (X : Fin μ → F) (j : ℕ) : F :=
  ∏ l ∈ univ.filter (fun l : Fin μ => j < l.val), X l

/-- suffix-selector polynomial `tail + Σ_j s_j(X_j) · ∏_{l>j} X_l` -/
def sufMask {μ : ℕ} (tail : F) (s : Fin μ → F → F) (X : Fin μ → F) : F :=
  tail + ∑ j : Fin μ, s j (X j) * sufProd X j

/-- cube point: prefix values `t` on coordinates `< k`, `bit (c i)` on the others -/
def cubePt {V : Type*} {μ : ℕ} (k : ℕ) (t : Fin μ → F) (bit : V → F) (c : Fin μ → V) :
    Fin μ → F :=
  fun i => if i.val < k then t i else bit (c i)

/-- the `jj`-th summand evaluated on a bound prefix `t` of length `k` (product form) -/
def prefixTerm {μ : ℕ} (k : ℕ) (t : Fin μ → F) (s : Fin μ → F → F) (jj : Fin μ) : F :=
  ∏ i : Fin μ,
    if i.val < k then (if i = jj then s jj (t i) else if jj.val < i.val then t i else 1) else 1

/-- product form of `g(X_jj) · ∏_{l > jj} X_l` -/
theorem prod_selector {μ : ℕ} (g : F → F) (X : Fin μ → F) (jj : Fin μ) :
    ∏ i : Fin μ, (if i = jj then g (X i) else if jj.val < i.val then X i else 1) =
      g (X jj) * sufProd X jj := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ jj), sufProd, Finset.prod_filter,
    ← Finset.mul_prod_erase univ (fun l : Fin μ => if jj.val < l.val then X l else 1) (mem_univ jj)]
  simp only [ite_true, lt_irrefl, ite_false, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi)]

/-- prefix indicator as a product of per-coordinate indicators -/
theorem ind_eq_prod {V : Type*} [DecidableEq V] {μ : ℕ} (k : ℕ) (v0 : V) (c : Fin μ → V) :
    (if ∀ i : Fin μ, i.val < k → c i = v0 then (1 : F) else 0) =
      ∏ i : Fin μ, if i.val < k then (if c i = v0 then (1 : F) else 0) else 1 := by
  split_ifs with h
  · refine (Finset.prod_eq_one fun i _ => ?_).symm
    by_cases hi : i.val < k
    · simp [hi, h i hi]
    · simp [hi]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi, hne])).symm

theorem prefixTerm_congr {μ : ℕ} (k : ℕ) (t t' : Fin μ → F) (s : Fin μ → F → F) (jj : Fin μ)
    (h : ∀ i : Fin μ, i.val < k → t i = t' i) : prefixTerm k t s jj = prefixTerm k t' s jj := by
  unfold prefixTerm
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.val < k
  · simp only [hi, ite_true, h i hi]
  · simp only [hi, ite_false]

/-- the last prefix coordinate's own summand: `s_j(t_j)` -/
theorem prefixTerm_last {μ : ℕ} (t : Fin μ → F) (s : Fin μ → F → F) (j : Fin μ) :
    prefixTerm (j.val + 1) t s j = s j (t j) := by
  unfold prefixTerm
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hi : i.val < j.val + 1
    · simp only [hi, ite_true, hij, ite_false]
      rw [ite_eq_right (by omega)]
    · simp only [hi, ite_false]
  · intro h; exact absurd (mem_univ j) h

/-- an earlier summand is linear in the last bound coordinate `t_j` -/
theorem prefixTerm_lin {μ : ℕ} (t : Fin μ → F) (s : Fin μ → F → F) (j jj : Fin μ)
    (h : jj.val < j.val) :
    prefixTerm (j.val + 1) t s jj = t j * prefixTerm (j.val + 1) (Function.update t j 1) s jj := by
  unfold prefixTerm
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j)]
  have hjj : j ≠ jj := fun e => by rw [e] at h; exact lt_irrefl _ h
  simp only [Nat.lt_succ_self, ite_true, hjj, ite_false, h, Function.update_self, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- split of the prefix sum: `Σ_{jj ≤ j} = t_j · Σ_{jj < j} (…)[t_j := 1] + s_j(t_j)` -/
theorem sum_prefix_split {μ : ℕ} (t : Fin μ → F) (s : Fin μ → F → F) (j : Fin μ) :
    ∑ jj : Fin μ, (if jj.val < j.val + 1 then prefixTerm (j.val + 1) t s jj else 0) =
      t j * ∑ jj : Fin μ, (if jj.val < j.val then
          prefixTerm (j.val + 1) (Function.update t j 1) s jj else 0) + s j (t j) := by
  have hpt : ∀ jj : Fin μ, (if jj.val < j.val + 1 then prefixTerm (j.val + 1) t s jj else 0) =
      t j * (if jj.val < j.val then prefixTerm (j.val + 1) (Function.update t j 1) s jj else 0) +
        (if jj = j then s j (t j) else 0) := by
    intro jj
    by_cases hlt : jj.val < j.val
    · have hne : jj ≠ j := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      rw [ite_eq_left (by omega), ite_eq_left hlt, ite_eq_right hne, add_zero, prefixTerm_lin t s j jj hlt]
    · by_cases heq : jj = j
      · subst heq
        rw [ite_eq_left (by omega), ite_eq_right hlt, ite_eq_left rfl, mul_zero, zero_add, prefixTerm_last]
      · have : ¬ jj.val < j.val + 1 := fun h' => heq (Fin.ext (by omega))
        rw [ite_eq_right this, ite_eq_right hlt, ite_eq_right heq, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun jj _ => hpt jj, Finset.sum_add_distrib, Finset.mul_sum,
    Fintype.sum_ite_eq']

/-- the indicator of a value-index -/
theorem sum_ite_val_eq {M : Type*} [AddCommMonoid M] {μ : ℕ} (k : ℕ) (g : Fin μ → M) :
    ∑ jj : Fin μ, (if jj.val = k then g jj else 0) = if h : k < μ then g ⟨k, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro e; exact hb (Fin.ext e)
    · intro h'; exact absurd (mem_univ _) h'
  · refine Finset.sum_eq_zero fun jj _ => ?_
    rw [ite_eq_right]
    intro e; exact h (e ▸ jj.isLt)

/-! ### Every characteristic: summands that sum to zero over `{0, 1}` -/

/-- **Cube sum of one suffix-selector summand**, every characteristic. Coordinates before `jj`
that are free contribute `2` each, so summands after the bound prefix must sum to zero. -/
theorem cube_term_gen {V : Type*} [Fintype V] [DecidableEq V] (v0 : V) (bit : V → F)
    (hbit : ∀ f : F → F, ∑ v, f (bit v) = f 0 + f 1) {μ : ℕ} (k : ℕ) (t : Fin μ → F)
    (s : Fin μ → F → F) (jj : Fin μ) (hz : k < jj.val → s jj 0 + s jj 1 = 0) :
    ∑ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
        s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) =
      (if jj.val < k then prefixTerm k t s jj else 0) +
        (if jj.val = k then s jj 0 + s jj 1 else 0) := by
  set φ : (i : Fin μ) → V → F := fun i v =>
    (if i.val < k then (if v = v0 then (1 : F) else 0) else 1) *
      (if i = jj then s jj (if i.val < k then t i else bit v)
        else if jj.val < i.val then (if i.val < k then t i else bit v) else 1) with hφ
  have step1 : ∀ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
      s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) = ∏ i, φ i (c i) := by
    intro c
    rw [← prod_selector, ← boole_mul, ind_eq_prod k v0, ← Finset.prod_mul_distrib]
    rfl
  rw [Finset.sum_congr rfl fun c _ => step1 c, ← Fintype.prod_sum φ]
  have hfac : ∀ i : Fin μ, ∑ v : V, φ i v =
      if i.val < k then (if i = jj then s jj (t i) else if jj.val < i.val then t i else 1)
      else (if i = jj then s jj 0 + s jj 1 else if jj.val < i.val then 1 else 2) := by
    intro i
    by_cases hi : i.val < k
    · simp only [hφ, hi, ite_true, boole_mul]
      rw [Fintype.sum_ite_eq']
    · simp only [hφ, hi, ite_false, one_mul]
      rw [hbit (fun y => if i = jj then s jj y else if jj.val < i.val then y else 1)]
      by_cases hij : i = jj
      · simp [hij]
      · by_cases hlt : jj.val < i.val
        · simp [hij, hlt]
        · simp only [hij, hlt, ite_false]
          norm_num
  simp_rw [hfac]
  rcases lt_trichotomy jj.val k with hjk | hjk | hjk
  · rw [ite_eq_left hjk, ite_eq_right (by omega), add_zero]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.val < k
    · simp only [hi, ite_true]
    · have hne : i ≠ jj := fun e => hi (e ▸ hjk)
      simp only [hi, ite_false, hne, show jj.val < i.val by omega, ite_true]
  · rw [ite_eq_right (by omega), ite_eq_left hjk, zero_add, Finset.prod_eq_single jj]
    · simp [hjk]
    · intro i _ hij
      have hv : i.val ≠ jj.val := fun h => hij (Fin.ext h)
      by_cases hi : i.val < k
      · simp only [hi, ite_true, hij, ite_false]
        rw [ite_eq_right (by omega)]
      · simp only [hi, ite_false, hij]
        rw [ite_eq_left (by omega)]
    · intro h; exact absurd (mem_univ jj) h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    refine Finset.prod_eq_zero (mem_univ jj) ?_
    simp only [show ¬ jj.val < k by omega, ite_false, ite_true]
    exact hz hjk

/-- **Closed form of the partial cube sum of a zero-sum suffix-selector mask** (every
characteristic): the prefix of length `k` is bound to `t`, the remaining coordinates range over
the cube, and every summand after position `k` sums to zero over `{0, 1}`. -/
theorem cube_sufMask_gen {V : Type*} [Fintype V] [DecidableEq V] (v0 : V) (bit : V → F)
    (hbit : ∀ f : F → F, ∑ v, f (bit v) = f 0 + f 1) {μ : ℕ} (k : ℕ) (t : Fin μ → F)
    (s : Fin μ → F → F) (hz : ∀ jj : Fin μ, k < jj.val → s jj 0 + s jj 1 = 0) :
    ∑ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
        sufMask 0 s (cubePt k t bit c) else 0) =
      ∑ jj : Fin μ, ((if jj.val < k then prefixTerm k t s jj else 0) +
          (if jj.val = k then s jj 0 + s jj 1 else 0)) := by
  have hsplit : ∀ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
      sufMask 0 s (cubePt k t bit c) else 0) =
        ∑ jj : Fin μ, (if ∀ i : Fin μ, i.val < k → c i = v0 then
          s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) := by
    intro c
    unfold sufMask
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_comm]
  exact Finset.sum_congr rfl fun jj _ => cube_term_gen v0 bit hbit k t s jj (hz jj)

/-! ### Characteristic two -/

variable [CharP F 2]

/-- cube sum of the prefix indicator (the `tail` summand) -/
theorem cube_ind {V : Type*} [Fintype V] [DecidableEq V] (v0 : V) (bit : V → F)
    (hbit : ∀ f : F → F, ∑ v, f (bit v) = f 0 + f 1) {μ : ℕ} (k : ℕ) :
    ∑ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then (1 : F) else 0) =
      if k < μ then 0 else 1 := by
  simp_rw [ind_eq_prod k v0]
  rw [← Fintype.prod_sum (fun (i : Fin μ) (v : V) =>
    if i.val < k then (if v = v0 then (1 : F) else 0) else 1)]
  have hfac : ∀ i : Fin μ, (∑ v : V, if i.val < k then (if v = v0 then (1 : F) else 0) else 1) =
      if i.val < k then 1 else 0 := by
    intro i
    by_cases hi : i.val < k
    · simp [hi]
    · simp only [hi, ite_false]
      have := hbit (fun _ => (1 : F))
      rw [this, CharTwo.add_self_eq_zero]
  simp_rw [hfac]
  split_ifs with hk
  · exact Finset.prod_eq_zero (mem_univ ⟨k, hk⟩) (by simp)
  · exact Finset.prod_eq_one fun i _ => by rw [ite_eq_left (by omega)]

/-- **Cube sum of one suffix-selector summand** with a bound prefix of length `k`. -/
theorem cube_term {V : Type*} [Fintype V] [DecidableEq V] (v0 : V) (bit : V → F)
    (hbit : ∀ f : F → F, ∑ v, f (bit v) = f 0 + f 1) {μ : ℕ} (k : ℕ) (t : Fin μ → F)
    (s : Fin μ → F → F) (jj : Fin μ) (hs : s jj 0 = 0) :
    ∑ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
        s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) =
      (if jj.val < k then prefixTerm k t s jj else 0) + (if jj.val = k then s jj 1 else 0) := by
  -- per-coordinate factors
  set φ : (i : Fin μ) → V → F := fun i v =>
    (if i.val < k then (if v = v0 then (1 : F) else 0) else 1) *
      (if i = jj then s jj (if i.val < k then t i else bit v)
        else if jj.val < i.val then (if i.val < k then t i else bit v) else 1) with hφ
  have step1 : ∀ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
      s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) = ∏ i, φ i (c i) := by
    intro c
    rw [← prod_selector, ← boole_mul, ind_eq_prod k v0, ← Finset.prod_mul_distrib]
    rfl
  rw [Finset.sum_congr rfl fun c _ => step1 c, ← Fintype.prod_sum φ]
  have hfac : ∀ i : Fin μ, ∑ v : V, φ i v =
      if i.val < k then (if i = jj then s jj (t i) else if jj.val < i.val then t i else 1)
      else (if i = jj then s jj 1 else if jj.val < i.val then 1 else 0) := by
    intro i
    by_cases hi : i.val < k
    · simp only [hφ, hi, ite_true, boole_mul]
      rw [Fintype.sum_ite_eq']
    · simp only [hφ, hi, ite_false, one_mul]
      rw [hbit (fun y => if i = jj then s jj y else if jj.val < i.val then y else 1)]
      by_cases hij : i = jj
      · simp [hij, hs]
      · by_cases hlt : jj.val < i.val
        · simp [hij, hlt]
        · simp only [hij, hlt, ite_false]
          exact CharTwo.add_self_eq_zero 1
  simp_rw [hfac]
  rcases lt_trichotomy jj.val k with hjk | hjk | hjk
  · rw [ite_eq_left hjk, ite_eq_right (by omega), add_zero]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.val < k
    · simp only [hi, ite_true]
    · have hne : i ≠ jj := fun e => hi (e ▸ hjk)
      simp only [hi, ite_false, hne, show jj.val < i.val by omega, ite_true]
  · rw [ite_eq_right (by omega), ite_eq_left hjk, zero_add, Finset.prod_eq_single jj]
    · simp [hjk]
    · intro i _ hij
      have hv : i.val ≠ jj.val := fun h => hij (Fin.ext h)
      by_cases hi : i.val < k
      · simp only [hi, ite_true, hij, ite_false]
        rw [ite_eq_right (by omega)]
      · simp only [hi, ite_false, hij]
        rw [ite_eq_left (by omega)]
    · intro h; exact absurd (mem_univ jj) h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    have hk : k < μ := lt_trans hjk jj.isLt
    refine Finset.prod_eq_zero (mem_univ ⟨k, hk⟩) ?_
    have hne : (⟨k, hk⟩ : Fin μ) ≠ jj := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    simp only [lt_irrefl, ite_false, hne]
    rw [ite_eq_right (by simp; omega)]

/-- **Closed form of the partial cube sum of a suffix-selector mask** (characteristic two):
the prefix of length `k` is bound to `t`, the remaining coordinates range over the cube. -/
theorem cube_sufMask {V : Type*} [Fintype V] [DecidableEq V] (v0 : V) (bit : V → F)
    (hbit : ∀ f : F → F, ∑ v, f (bit v) = f 0 + f 1) {μ : ℕ} (k : ℕ) (t : Fin μ → F)
    (tail : F) (s : Fin μ → F → F) (hs : ∀ j, s j 0 = 0) :
    ∑ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
        sufMask tail s (cubePt k t bit c) else 0) =
      (if k < μ then 0 else tail) +
        ∑ jj : Fin μ, ((if jj.val < k then prefixTerm k t s jj else 0) +
          (if jj.val = k then s jj 1 else 0)) := by
  have hsplit : ∀ c : Fin μ → V, (if ∀ i : Fin μ, i.val < k → c i = v0 then
      sufMask tail s (cubePt k t bit c) else 0) =
      (if ∀ i : Fin μ, i.val < k → c i = v0 then (1 : F) else 0) * tail +
        ∑ jj : Fin μ, (if ∀ i : Fin μ, i.val < k → c i = v0 then
          s jj (cubePt k t bit c jj) * sufProd (cubePt k t bit c) jj else 0) := by
    intro c
    unfold sufMask
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun c _ => hsplit c, Finset.sum_add_distrib, ← Finset.sum_mul,
    cube_ind v0 bit hbit k, Finset.sum_comm]
  congr 1
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun jj _ => cube_term v0 bit hbit k t s jj (hs jj)

end Cube

/-! ## Big-endian bit reindexing of `Fin (2^r)` -/

/-- `Fin (2^r)`, read big-endian into coordinates `k, …, k+r−1`, is the prefix-`false` cube. -/
theorem sum_pow2_bits {M : Type*} [AddCommMonoid M] (k r μ : ℕ) (h : k + r = μ)
    (g : (Fin μ → Bool) → M) :
    ∑ b : Fin (2 ^ r), g (fun i => if i.val < k then false else b.val.testBit (k + r - 1 - i.val)) =
      ∑ c : Fin μ → Bool, if ∀ i : Fin μ, i.val < k → c i = false then g c else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun b _ => fun i : Fin μ => if i.val < k then false else b.val.testBit (k + r - 1 - i.val))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b _
    simp only [mem_filter, mem_univ, true_and]
    intro i hi
    simp [hi]
  · intro b₁ _ b₂ _ heq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < r
    · have := congrFun heq ⟨k + r - 1 - n, by omega⟩
      simp only at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
      have e : k + r - 1 - (k + r - 1 - n) = n := by omega
      rwa [e] at this
    · have hle : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le b₁.isLt hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le b₂.isLt hle)]
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    let d : Fin r → Fin 2 := fun m => if c ⟨k + r - 1 - m.val, by omega⟩ then 1 else 0
    refine ⟨finFunctionFinEquiv d, mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < k
    · simp [hi, hc i hi]
    · simp only [hi, ite_false]
      have hm : k + r - 1 - i.val < r := by omega
      have hval := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv d) ⟨k + r - 1 - i.val, hm⟩
      rw [Equiv.symm_apply_apply] at hval
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hval]
      have e : (⟨k + r - 1 - (k + r - 1 - i.val), by omega⟩ : Fin μ) = i := Fin.ext (by simp; omega)
      simp only [d, e]
      cases c i <;> simp

end LinearCodes.SuffixMask
