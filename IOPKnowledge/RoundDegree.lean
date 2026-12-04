import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import IOPKnowledge.PartialReduction

/-!
# Round-degree combinators and the hypercube round-function package

Two reusable pieces for sumcheck-style clients.

* `Deg d f` (`f : F → F` is evaluation of a univariate polynomial of `natDegree ≤ d`) with its
  closure combinators `const id mono add sub mul const_mul pow sum prod ite` and the coefficient
  form `Deg.coeffs`. Mathlib-only, `{F : Type*} [CommRing F]`.
* For `G : (Fin n → F) → F`, the **hypercube round function**
  `roundFn G j r Y = Σ_{b ∈ {0,1}^{n-j-1}} G (r₀ … r_{j-1}, Y, b)` together with its laws:
  `roundFn_deg` (per-line degree `d` of `G` gives `Deg d (roundFn G j r)`), `roundFn_endpoints`
  (endpoint sum = the claim entering round `j`, i.e. the hypercube sum at `j = 0` and
  `roundFn G (j-1) r (r (j-1))` after), `roundFn_last` (last round at the last challenge is `G r`),
  `roundFn_causal`; and `honest_structure` / `sumcheck_reduction`, which discharge the honest
  hypotheses of `IOPKnowledge.PartialReduction.adaptive_soundness` from the per-line degree of `G`.

**Encoding.** Cube points are `b : Fin n → Fin 2` restricted to the sub-cube
`prefixCube m = {b | b i = 0 for i < m}` (one representative per suffix assignment); the point
`cubePt m r b` takes `r i` for `i < m` and the Boolean cast of `b i` otherwise, and
`roundPt j r Y b` additionally puts `Y` at coordinate `j`. `prefixSum G r m` (the running claim
entering round `m`) is the same quantity as Zook's `frontSumAfter` and the held-out client's `Vm`.
-/

namespace IOPKnowledge.RoundDegree

open Polynomial Finset

/-! ## Univariate degree bookkeeping -/

section Deg
variable {F : Type*} [CommRing F]

/-- `f` is the evaluation of a univariate polynomial of `natDegree ≤ n` -/
def Deg (n : ℕ) (f : F → F) : Prop := ∃ p : F[X], p.natDegree ≤ n ∧ ∀ Y, f Y = p.eval Y

namespace Deg

theorem const (c : F) : Deg 0 (fun _ => c) := ⟨C c, by simp, fun _ => by simp⟩

theorem id : Deg 1 (fun Y : F => Y) := ⟨X, natDegree_X_le, fun _ => by simp⟩

theorem mono {n m : ℕ} {f : F → F} (h : n ≤ m) (hf : Deg n f) : Deg m f :=
  let ⟨p, hp, he⟩ := hf; ⟨p, hp.trans h, he⟩

theorem add {n : ℕ} {f g : F → F} (hf : Deg n f) (hg : Deg n g) : Deg n (fun Y => f Y + g Y) :=
  let ⟨p, hp, he⟩ := hf; let ⟨q, hq, he'⟩ := hg
  ⟨p + q, natDegree_add_le_of_degree_le hp hq, fun Y => by simp [he, he']⟩

theorem sub {n : ℕ} {f g : F → F} (hf : Deg n f) (hg : Deg n g) : Deg n (fun Y => f Y - g Y) :=
  let ⟨p, hp, he⟩ := hf; let ⟨q, hq, he'⟩ := hg
  ⟨p - q, (natDegree_sub_le_of_le hp hq).trans (by simp), fun Y => by simp [he, he']⟩

theorem mul {n m : ℕ} {f g : F → F} (hf : Deg n f) (hg : Deg m g) :
    Deg (n + m) (fun Y => f Y * g Y) :=
  let ⟨p, hp, he⟩ := hf; let ⟨q, hq, he'⟩ := hg
  ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), fun Y => by simp [he, he']⟩

theorem const_mul {n : ℕ} {f : F → F} (a : F) (hf : Deg n f) : Deg n (fun Y => a * f Y) :=
  let ⟨p, hp, he⟩ := hf
  ⟨C a * p, (natDegree_C_mul_le a p).trans hp, fun Y => by simp [he]⟩

theorem pow {n : ℕ} {f : F → F} (k : ℕ) (hf : Deg n f) : Deg (k * n) (fun Y => f Y ^ k) :=
  let ⟨p, hp, he⟩ := hf
  ⟨p ^ k, natDegree_pow_le.trans (Nat.mul_le_mul_left k hp), fun Y => by simp [he]⟩

theorem sum {ι : Type*} (s : Finset ι) {n : ℕ} {f : ι → F → F} (hf : ∀ i, Deg n (f i)) :
    Deg n (fun Y => ∑ i ∈ s, f i Y) := by
  choose p hp he using hf
  exact ⟨∑ i ∈ s, p i, natDegree_sum_le_of_forall_le s p fun i _ => hp i,
    fun Y => by simp [he, eval_finsetSum]⟩

theorem prod {ι : Type*} (s : Finset ι) {d : ι → ℕ} {f : ι → F → F} (hf : ∀ i, Deg (d i) (f i)) :
    Deg (∑ i ∈ s, d i) (fun Y => ∏ i ∈ s, f i Y) := by
  choose p hp he using hf
  exact ⟨∏ i ∈ s, p i, (natDegree_prod_le s p).trans (Finset.sum_le_sum fun i _ => hp i),
    fun Y => by simp [he, eval_prod]⟩

theorem ite (c : Prop) [Decidable c] {n : ℕ} {f : F → F} (hf : Deg n f) :
    Deg n (fun Y => if c then f Y else 0) := by
  by_cases h : c
  · simpa [h] using hf
  · simpa [h] using (const (0 : F)).mono (Nat.zero_le n)

/-- degree `≤ d` as the explicit coefficient form `Y ↦ Σ_{e ≤ d} c e · Y ^ e` -/
theorem coeffs {d : ℕ} {f : F → F} (hf : Deg d f) :
    ∃ c : Fin (d + 1) → F, ∀ Y, f Y = ∑ e : Fin (d + 1), c e * Y ^ (e : ℕ) := by
  obtain ⟨p, hp, he⟩ := hf
  refine ⟨fun e => p.coeff e, fun Y => ?_⟩
  rw [he, eval_eq_sum_range' (n := d + 1) (by omega),
    ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * Y ^ i)]

end Deg

end Deg

/-! ## The hypercube round function -/

section Round
variable {F : Type*} [CommRing F] {n : ℕ}

/-- The Boolean-hypercube sum of `G`. -/
def cubeSum (G : (Fin n → F) → F) : F := ∑ b : Fin n → Fin 2, G fun i => ((b i : ℕ) : F)

/-- Boolean assignments that vanish on the first `m` coordinates (one representative per
assignment of the remaining coordinates). -/
def prefixCube (n m : ℕ) : Finset (Fin n → Fin 2) :=
  univ.filter fun b => ∀ i : Fin n, i.val < m → b i = 0

/-- The challenges `r i` for `i < m`, Boolean casts of `b i` elsewhere. -/
def cubePt (m : ℕ) (r : Fin n → F) (b : Fin n → Fin 2) : Fin n → F :=
  fun i => if i.val < m then r i else ((b i : ℕ) : F)

/-- The running claim entering round `m`: `Σ_{b ∈ {0,1}^{n-m}} G (r_{<m}, b)`. -/
def prefixSum (G : (Fin n → F) → F) (r : Fin n → F) (m : ℕ) : F :=
  ∑ b ∈ prefixCube n m, G (cubePt m r b)

/-- The round-`j` evaluation point: challenges below `j`, the indeterminate `Y` at `j`, Boolean
casts of `b i` above `j`. -/
def roundPt (j : ℕ) (r : Fin n → F) (Y : F) (b : Fin n → Fin 2) : Fin n → F :=
  fun i => if i.val < j then r i else if i.val = j then Y else ((b i : ℕ) : F)

/-- The **true round function**
`roundFn G j r Y = Σ_{b ∈ {0,1}^{n-j-1}} G (r_{<j}, Y, b)`; depends on `r` below `j` only. -/
def roundFn (G : (Fin n → F) → F) (j : ℕ) (r : Fin n → F) (Y : F) : F :=
  ∑ b ∈ prefixCube n (j + 1), G (roundPt j r Y b)

/-! ### Cube bookkeeping -/

/-- split a prefix-cube sum on coordinate `j` -/
theorem cube_split (j : Fin n) (H : (Fin n → Fin 2) → F) :
    ∑ b ∈ prefixCube n j.val, H b =
    ∑ b ∈ prefixCube n (j.val + 1), (H (Function.update b j 0) + H (Function.update b j 1)) := by
  have h2 : ∀ b : Fin n → Fin 2, H (Function.update b j 0) + H (Function.update b j 1) =
      ∑ e : Fin 2, H (Function.update b j e) := fun b => by rw [Fin.sum_univ_two]
  simp only [h2]
  rw [← Finset.sum_product' (s := prefixCube n (j.val + 1)) (t := (univ : Finset (Fin 2)))
    (f := fun b e => H (Function.update b j e))]
  refine Finset.sum_nbij' (fun b => (Function.update b j 0, b j))
    (fun x => Function.update x.1 j x.2) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [prefixCube, mem_filter, mem_univ, true_and, mem_product, and_true] at hb ⊢
    refine fun i hi => ?_
    by_cases h : i = j
    · subst h; simp
    · rw [Function.update_of_ne h]
      exact hb i (by have := Fin.val_ne_of_ne h; omega)
  · intro x hx
    simp only [prefixCube, mem_filter, mem_univ, true_and, mem_product, and_true] at hx ⊢
    intro i hi
    have h : i ≠ j := fun h => by subst h; omega
    rw [Function.update_of_ne h]
    exact hx i (by omega)
  · intro b _
    simp
  · intro x hx
    simp only [prefixCube, mem_filter, mem_univ, true_and, mem_product, and_true] at hx
    have h0 : x.1 j = 0 := hx j (by omega)
    ext1 <;> simp [h0]
  · intro b _
    simp

theorem roundPt_cube (j : Fin n) (r : Fin n → F) (b : Fin n → Fin 2) (e : Fin 2) :
    roundPt j.val r ((e : ℕ) : F) b = cubePt j.val r (Function.update b j e) := by
  funext i
  unfold roundPt cubePt
  by_cases h1 : i.val < j.val
  · simp [h1]
  · by_cases h2 : i.val = j.val
    · have : i = j := Fin.ext h2
      subst this
      simp
    · have : i ≠ j := fun h => h2 (by rw [h])
      simp [h1, h2, Function.update_of_ne this]

/-- the round point at the `j`-th challenge is the point of the next prefix -/
theorem roundPt_chal (j : Fin n) (r : Fin n → F) (b : Fin n → Fin 2) :
    roundPt j.val r (r j) b = cubePt (j.val + 1) r b := by
  funext i
  unfold roundPt cubePt
  by_cases h1 : i.val < j.val
  · simp [h1, show i.val < j.val + 1 by omega]
  · by_cases h2 : i.val = j.val
    · have : i = j := Fin.ext h2
      subst this
      simp
    · simp [h1, h2, show ¬ i.val < j.val + 1 by omega]

theorem prefixSum_zero (G : (Fin n → F) → F) (r : Fin n → F) : prefixSum G r 0 = cubeSum G := by
  unfold prefixSum cubeSum prefixCube
  rw [Finset.filter_true_of_mem (fun b _ i hi => absurd hi (Nat.not_lt_zero _))]
  refine sum_congr rfl fun b _ => ?_
  exact congrArg G (funext fun i => by simp [cubePt])

theorem prefixSum_last (G : (Fin n → F) → F) (r : Fin n → F) : prefixSum G r n = G r := by
  have hs : prefixCube n n = {fun _ => 0} := by
    ext b
    simp only [prefixCube, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => by rw [h]⟩
  have hp : cubePt n r (fun _ => (0 : Fin 2)) = r := by
    funext i; simp [cubePt, i.isLt]
  rw [prefixSum, hs, sum_singleton, hp]

/-! ### The laws -/

/-- **Degree.** If every coordinate line of `G` has degree `≤ d`, every round function does. -/
theorem roundFn_deg {d : ℕ} (G : (Fin n → F) → F)
    (hG : ∀ (j : Fin n) (x : Fin n → F), Deg d fun Y => G (Function.update x j Y))
    {j : ℕ} (hj : j < n) (r : Fin n → F) : Deg d (roundFn G j r) := by
  refine Deg.sum _ fun b => ?_
  have h : ∀ Y, roundPt j r Y b = Function.update (roundPt j r 0 b) ⟨j, hj⟩ Y := fun Y => by
    funext i
    unfold roundPt
    by_cases hij : i = ⟨j, hj⟩
    · subst hij; simp
    · have h2 : i.val ≠ j := fun e => hij (Fin.ext e)
      simp [Function.update_of_ne hij, h2]
  have e : (fun Y => G (roundPt j r Y b)) =
      fun Y => G (Function.update (roundPt j r 0 b) ⟨j, hj⟩ Y) := funext fun Y => by rw [h Y]
  rw [e]
  exact hG ⟨j, hj⟩ _

/-- **Endpoints, summed form.** `h_j(0) + h_j(1)` is the running claim `prefixSum G r j`. -/
theorem roundFn_add_endpoints (G : (Fin n → F) → F) {j : ℕ} (hj : j < n) (r : Fin n → F) :
    roundFn G j r 0 + roundFn G j r 1 = prefixSum G r j := by
  have h := cube_split ⟨j, hj⟩ (fun b => G (cubePt j r b))
  simp only at h
  unfold roundFn prefixSum
  rw [← sum_add_distrib, h]
  refine sum_congr rfl fun b _ => ?_
  have h0 := roundPt_cube ⟨j, hj⟩ r b 0
  have h1 := roundPt_cube ⟨j, hj⟩ r b 1
  simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h0 h1
  rw [h0, h1]

/-- the round function at the `j`-th challenge is the next running claim -/
theorem roundFn_chal (G : (Fin n → F) → F) {j : ℕ} (hj : j < n) (r : Fin n → F) :
    roundFn G j r (r ⟨j, hj⟩) = prefixSum G r (j + 1) := by
  unfold roundFn prefixSum
  exact sum_congr rfl fun b _ => congrArg G (roundPt_chal ⟨j, hj⟩ r b)

end Round

section ReductionLaws
variable {F : Type*} [Field F] {n : ℕ}

/-- **Causality.** Round `j` depends on the challenges below `j` only. -/
theorem roundFn_causal (G : (Fin n → F) → F) :
    IOPKnowledge.PartialReduction.Causal (roundFn G) := fun j r r' h => by
  funext Y
  have hs : ∀ b, roundPt j r Y b = roundPt j r' Y b := fun b => by
    funext i
    unfold roundPt
    split_ifs with h1
    · exact h i h1
    · rfl
    · rfl
  simp only [roundFn, hs]

/-- the library's true running claim is `prefixSum` (for rounds up to `n`) -/
theorem truth_eq_prefixSum (G : (Fin n → F) → F) (r : Fin n → F) :
    ∀ m, m ≤ n → IOPKnowledge.PartialReduction.truth (cubeSum G) (roundFn G) r m =
      prefixSum G r m
  | 0, _ => by
    rw [IOPKnowledge.PartialReduction.truth, IOPKnowledge.PartialReduction.target_zero,
      prefixSum_zero]
  | m + 1, hm => by
    rw [IOPKnowledge.PartialReduction.truth_succ,
      IOPKnowledge.PartialReduction.chal_of_lt r (by omega : m < n)]
    exact roundFn_chal G (by omega) r

/-- **Endpoints.** For `j < n` the endpoint sum of the round function is the claim entering round
`j`: the hypercube sum at `j = 0`, and `roundFn G (j-1) r (r (j-1))` after
(`roundFn_endpoints_zero`, `roundFn_endpoints_succ`). -/
theorem roundFn_endpoints (G : (Fin n → F) → F) {j : ℕ} (hj : j < n) (r : Fin n → F) :
    roundFn G j r 0 + roundFn G j r 1 =
      IOPKnowledge.PartialReduction.truth (cubeSum G) (roundFn G) r j := by
  rw [truth_eq_prefixSum G r j hj.le]
  exact roundFn_add_endpoints G hj r

theorem roundFn_endpoints_zero (G : (Fin n → F) → F) (hn : 0 < n) (r : Fin n → F) :
    roundFn G 0 r 0 + roundFn G 0 r 1 = cubeSum G := by
  rw [roundFn_add_endpoints G hn r, prefixSum_zero]

theorem roundFn_endpoints_succ (G : (Fin n → F) → F) {j : ℕ} (hj : j + 1 < n) (r : Fin n → F) :
    roundFn G (j + 1) r 0 + roundFn G (j + 1) r 1 = roundFn G j r (r ⟨j, by omega⟩) := by
  rw [roundFn_add_endpoints G hj r, roundFn_chal G (by omega) r]

/-- **Last round.** For `n = j + 1`, the round function at the last challenge is `G r`. -/
theorem roundFn_last (G : (Fin n → F) → F) {j : ℕ} (hn : j + 1 = n) (r : Fin n → F) :
    roundFn G j r (IOPKnowledge.PartialReduction.chal r j) = G r := by
  have hj : j < n := by omega
  rw [IOPKnowledge.PartialReduction.chal_of_lt r hj, roundFn_chal G hj r, hn, prefixSum_last]

/-! ### Honest structure and the packaged reduction -/

/-- **Honest structure.** From per-line degree `≤ d` of `G`, the true round functions
`tr = roundFn G` satisfy every honest-structure hypothesis of
`IOPKnowledge.PartialReduction.adaptive_soundness` with `trueClaim = cubeSum G`: causality, degree
`≤ d` of every round function, and the endpoint identity against the true running claim. -/
theorem honest_structure {d : ℕ} (G : (Fin n → F) → F)
    (hG : ∀ (j : Fin n) (x : Fin n → F), Deg d fun Y => G (Function.update x j Y)) :
    IOPKnowledge.PartialReduction.Causal (fun j r => roundFn G j r) ∧
    (∀ j < n, ∀ r : Fin n → F, ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, roundFn G j r Y = p.eval Y) ∧
    (∀ j < n, ∀ r : Fin n → F, roundFn G j r 0 + roundFn G j r 1 =
      IOPKnowledge.PartialReduction.truth (cubeSum G) (fun j r => roundFn G j r) r j) :=
  ⟨roundFn_causal G, fun _ hj r => roundFn_deg G hG hj r, fun _ hj r => roundFn_endpoints G hj r⟩

open Classical in
/-- **Sumcheck claim reduction for a hypercube sum (S08).** `G` has degree `≤ d` along every
coordinate line, `claim` is not the hypercube sum of `G`, and `ms` are arbitrary adaptive causal
prover messages. The fraction of challenge vectors `r` for which the degree-`≤ d` and endpoint
checks of the first `k ≤ n` rounds all pass *and* the verifier's running claim entering round `k`
is the true residual `Σ_{b} G (r_{<k}, b)` is at most `k * d / |F|`. -/
theorem sumcheck_reduction {F : Type*} [Field F] [Fintype F] {n : ℕ} (G : (Fin n → F) → F)
    {d : ℕ} (hG : ∀ (j : Fin n) (x : Fin n → F), Deg d fun Y => G (Function.update x j Y))
    (k : ℕ) (hk : k ≤ n) {claim : F} (hne : claim ≠ cubeSum G)
    {ms : ℕ → (Fin n → F) → F → F} (hms : IOPKnowledge.PartialReduction.Causal ms) :
    ((univ.filter fun r : Fin n → F =>
        IOPKnowledge.PartialReduction.Checks k d claim ms r ∧
          IOPKnowledge.PartialReduction.target claim ms r k = prefixSum G r k).card : ℚ) /
        (Fintype.card F : ℚ) ^ n ≤ (k : ℚ) * d / Fintype.card F := by
  obtain ⟨hc, hd, hs⟩ := honest_structure G hG
  have key := IOPKnowledge.PartialReduction.adaptive_soundness k d hk hne hms hc
    (fun j hj r => hd j (lt_of_lt_of_le hj hk) r) (fun j hj r => hs j (lt_of_lt_of_le hj hk) r)
  rwa [Finset.filter_congr (q := fun r : Fin n → F =>
      IOPKnowledge.PartialReduction.Checks k d claim ms r ∧
        IOPKnowledge.PartialReduction.target claim ms r k = prefixSum G r k)
    (fun r _ => by rw [truth_eq_prefixSum G r k hk])] at key

end ReductionLaws

end IOPKnowledge.RoundDegree
