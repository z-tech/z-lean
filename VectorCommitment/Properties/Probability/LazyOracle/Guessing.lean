import VectorCommitment.Properties.Probability.LazyOracle.UntilBad

/-! # Guessing a hidden set

A program of `≤ q` calls independent of a secret set queries it with
probability `≤ q·δ`, where `δ` bounds the chance that a fixed point is secret
(`q·k/N` for `k` points spread over `N` equally likely values).
-/

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {σ : OracleSpec} {α β : Type}

/-! ## Guessing a hidden set -/

section Guessing

open MeasureTheory

/-- Weighted core of the guessing bound: for any weights `m` on secrets with
`∑ₜ m t · [x ∈ P t] ≤ δ` for every point `x`, a program of `≤ q` calls that does
not depend on the secret queries the secret set with weighted probability
`≤ q·δ`. -/
theorem hit_guess_weighted {T : Type} (m : T → ℝ≥0∞) (P : T → Set σ.Domain) {δ : ℝ≥0∞}
    (hδ : ∀ x, ∑' t, {t | x ∈ P t}.indicator m t ≤ δ) {c : AdaptiveComp σ α} {q : Nat}
    (hc : Within q c) (L : QueryLog σ) :
    ∑' t, m t * hit (P t) c L true ≤ q * δ := by
  induction c generalizing q L with
  | ret a => simp
  | call d k ih =>
      cases q with
      | zero => exact hc.elim
      | succ n =>
          have hstep : ∀ (G : T → ℝ≥0∞),
              (∀ t, d ∉ P t → hit (P t) (call d k) L true = G t) →
              ∑' t, m t * G t ≤ n * δ →
              ∑' t, m t * hit (P t) (call d k) L true ≤ ((n + 1 : Nat) : ℝ≥0∞) * δ := by
            intro G hG hsum
            calc ∑' t, m t * hit (P t) (call d k) L true
                ≤ ∑' t, ({t | d ∈ P t}.indicator m t + m t * G t) := by
                  refine ENNReal.tsum_le_tsum fun t => ?_
                  by_cases hd : d ∈ P t
                  · rw [hit_call_mem hd, Set.indicator_of_mem (by exact hd)]
                    simp
                  · rw [hG t hd, Set.indicator_of_notMem (by exact hd), zero_add]
              _ = ∑' t, {t | d ∈ P t}.indicator m t + ∑' t, m t * G t := ENNReal.tsum_add
              _ ≤ δ + n * δ := add_le_add (hδ d) hsum
              _ = ((n + 1 : Nat) : ℝ≥0∞) * δ := by push_cast; ring
          cases hlk : L.lookup d with
          | some r =>
              exact hstep (fun t => hit (P t) (k r) L true)
                (fun t hd => by rw [hit_call_some hd k hlk]) (ih r (hc r) L)
          | none =>
              refine hstep (fun t => ∑' r, uniformAnswer σ.Range r *
                  hit (P t) (k r) (L.append d r) true)
                (fun t hd => by rw [hit_call_none hd k hlk, PMF.bind_apply]) ?_
              calc ∑' t, m t * ∑' r, uniformAnswer σ.Range r * hit (P t) (k r) (L.append d r) true
                  = ∑' r, uniformAnswer σ.Range r *
                      ∑' t, m t * hit (P t) (k r) (L.append d r) true := by
                    simp_rw [← ENNReal.tsum_mul_left]
                    rw [ENNReal.tsum_comm]
                    exact tsum_congr fun r => tsum_congr fun t => by ring
                _ ≤ ∑' r, uniformAnswer σ.Range r * (n * δ) :=
                    ENNReal.tsum_le_tsum fun r => by gcongr; exact ih r (hc r) _
                _ = n * δ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Guessing one point.** A program of at most `q` calls queries `f y`, for
`y` uniform and `f` injective, with probability at most `q/|Y|`. -/
theorem tsum_bad_guess {Y : Type} [Fintype Y] [Nonempty Y] (f : Y → σ.Domain)
    (hf : Function.Injective f) :
    ∀ (c : AdaptiveComp σ α) (q : Nat), Within q c → ∀ L : QueryLog σ,
      ∑' y, uniformAnswer Y y * bad {f y} c L ≤ q * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  intro c q hc L
  refine hit_guess_weighted (uniformAnswer Y) (fun y => {f y}) (fun x => ?_) hc L
  by_cases hex : ∃ y₀, f y₀ = x
  · obtain ⟨y₀, rfl⟩ := hex
    rw [tsum_eq_single y₀]
    · rw [Set.indicator_of_mem (by simp), uniformAnswer_apply]
    · intro y hy
      refine Set.indicator_of_notMem (fun h => hy ?_) _
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at h
      exact (hf h).symm
  · have h0 : ∑' t, {t | x ∈ ({f t} : Set σ.Domain)}.indicator (uniformAnswer Y) t = 0 :=
      ENNReal.tsum_eq_zero.mpr fun y => Set.indicator_of_notMem (fun h => hex ⟨y, by
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at h; exact h.symm⟩) _
    rw [h0]; exact zero_le

/-- **Guessing** (conditional form, for programs that see part of the secret).
The program and its starting log may depend on the secret through a public
`view`; it is enough that, conditioned on each value of the view, every fixed
point is secret with probability `≤ δ`:
`Pr[view = v ∧ x ∈ P] ≤ δ · Pr[view = v]`. (For salted leaves: the view is the
opened salts and the observer's input, the secret points are the hidden
leaves' inputs.) -/
theorem hit_guess_view {T V : Type} (ν : PMF T) (view : T → V) (P : T → Set σ.Domain)
    (c : V → AdaptiveComp σ α) (L : V → QueryLog σ) {q : Nat} (hc : ∀ v, Within q (c v))
    {δ : ℝ≥0∞}
    (hδ : ∀ v x, ν.toOuterMeasure {t | view t = v ∧ x ∈ P t}
      ≤ δ * ν.toOuterMeasure {t | view t = v}) :
    (ν.bind fun t => hit (P t) (c (view t)) (L (view t))) true ≤ q * δ := by
  classical
  rw [PMF.bind_apply]
  have split : ∀ t, ν t * hit (P t) (c (view t)) (L (view t)) true
      = ∑' v, {t | view t = v}.indicator ν t * hit (P t) (c v) (L v) true := by
    intro t
    rw [tsum_eq_single (view t)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro v hv
      rw [Set.indicator_of_notMem (by simpa using Ne.symm hv), zero_mul]
  simp_rw [split]
  rw [ENNReal.tsum_comm]
  calc ∑' v, ∑' t, {t | view t = v}.indicator ν t * hit (P t) (c v) (L v) true
      ≤ ∑' v, q * (δ * ν.toOuterMeasure {t | view t = v}) := by
        refine ENNReal.tsum_le_tsum fun v => hit_guess_weighted _ P (fun x => ?_) (hc v) (L v)
        rw [Set.indicator_indicator, ← PMF.toOuterMeasure_apply]
        refine le_trans (le_of_eq ?_) (hδ v x)
        congr 1; ext t; simp [and_comm]
    _ = q * δ * ∑' v, ν.toOuterMeasure {t | view t = v} := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun v => by ring
    _ = q * δ := by
        have : ∑' v, ν.toOuterMeasure {t | view t = v} = 1 := by
          rw [← (ν.map view).tsum_coe]
          exact tsum_congr fun v => (map_apply_eq ν view v).symm
        rw [this, mul_one]

/-- **Guessing `k` points** (conditional form): the secret set is
`{pts i t | i : ι}`; if each point `pts i t` equals a fixed `x` with conditional
probability `≤ ε`, a `≤ q`-call program queries one of them with probability
`≤ q·(|ι|·ε)`, e.g. `q·k/2^s` for `k` hidden leaves with uniform `s`-bit
salts. -/
theorem hit_guess_points {T V ι : Type} [Fintype ι] (ν : PMF T) (view : T → V)
    (pts : ι → T → σ.Domain) (c : V → AdaptiveComp σ α) (L : V → QueryLog σ) {q : Nat}
    (hc : ∀ v, Within q (c v)) {ε : ℝ≥0∞}
    (hε : ∀ v i x, ν.toOuterMeasure {t | view t = v ∧ pts i t = x}
      ≤ ε * ν.toOuterMeasure {t | view t = v}) :
    (ν.bind fun t => hit {x | ∃ i, pts i t = x} (c (view t)) (L (view t))) true
      ≤ q * (Fintype.card ι * ε) := by
  refine hit_guess_view ν view _ c L hc fun v x => ?_
  calc ν.toOuterMeasure {t | view t = v ∧ x ∈ {x | ∃ i, pts i t = x}}
      = ν.toOuterMeasure (⋃ i, {t | view t = v ∧ pts i t = x}) := by
        congr 1; ext t; simp
    _ ≤ ∑ i, ν.toOuterMeasure {t | view t = v ∧ pts i t = x} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ε * ν.toOuterMeasure {t | view t = v} := Finset.sum_le_sum fun i _ => hε v i x
    _ = Fintype.card ι * ε * ν.toOuterMeasure {t | view t = v} := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Symmetric coordinates are uniform.** If for all values `a, a'` some
`ν`-preserving permutation of the secrets maps the fibre `g = a` onto `g = a'`
while preserving an event `W`, then `Pr[W ∧ g = a] = Pr[W]/|A|`. -/
theorem prob_fiber_inter {T A : Type} [Fintype A] (ν : PMF T) (g : T → A) (W : Set T)
    (hsym : ∀ a a', ∃ e : T ≃ T, (∀ t, ν (e t) = ν t) ∧ (∀ t, e t ∈ W ↔ t ∈ W) ∧
      ∀ t, g (e t) = a' ↔ g t = a) (a : A) :
    ν.toOuterMeasure (W ∩ {t | g t = a}) = (Fintype.card A : ℝ≥0∞)⁻¹ * ν.toOuterMeasure W := by
  classical
  have heq : ∀ a', ν.toOuterMeasure (W ∩ {t | g t = a'}) = ν.toOuterMeasure (W ∩ {t | g t = a}) := by
    intro a'
    obtain ⟨e, hν, hW, hg⟩ := hsym a a'
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← e.tsum_eq]
    refine tsum_congr fun t => ?_
    by_cases ht : t ∈ W ∩ {t | g t = a}
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (by exact ⟨(hW t).2 ht.1, (hg t).2 ht.2⟩),
        hν]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
      rintro ⟨h1, h2⟩
      exact ht ⟨(hW t).1 h1, (hg t).1 h2⟩
  have hsum : ∑ a', ν.toOuterMeasure (W ∩ {t | g t = a'}) = ν.toOuterMeasure W := by
    simp_rw [PMF.toOuterMeasure_apply]
    rw [← tsum_fintype (L := SummationFilter.unconditional A), ENNReal.tsum_comm]
    refine tsum_congr fun t => ?_
    rw [tsum_eq_single (g t)]
    · by_cases ht : t ∈ W
      · rw [Set.indicator_of_mem (by exact ⟨ht, rfl⟩), Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem (by exact fun h => ht h.1), Set.indicator_of_notMem ht]
    · intro a' ha'
      rw [Set.indicator_of_notMem (by exact fun h => ha' h.2.symm)]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hA : (Fintype.card A : ℝ≥0∞) ≠ 0 := by
    have : Nonempty A := ⟨a⟩
    simp [Fintype.card_ne_zero]
  rw [← hsum, ← mul_assoc, ENNReal.inv_mul_cancel hA (ENNReal.natCast_ne_top _), one_mul]

/-- **A uniform vector's coordinate is uniform, conditionally on the other
coordinates.** For `ν` uniform on `Vector A n` (all points equally likely, as
`huniform` in the hiding statements), and an event `W` that does not look at
coordinate `i`, `Pr[W ∧ t[i] = a] = Pr[W]/|A|`. -/
theorem vector_coord_prob {A : Type} [Fintype A] [DecidableEq A] {n : Nat} (ν : PMF (Vector A n))
    (hν : ∀ a b, ν a = ν b) (i : Fin n) (W : Set (Vector A n))
    (hW : ∀ t b, t.set i.1 b i.2 ∈ W ↔ t ∈ W) (a : A) :
    ν.toOuterMeasure (W ∩ {t | t[i] = a}) = (Fintype.card A : ℝ≥0∞)⁻¹ * ν.toOuterMeasure W := by
  refine prob_fiber_inter ν (fun t => t[i]) W (fun a a' => ?_) a
  let f : Vector A n → Vector A n := fun t => t.set i.1 (Equiv.swap a a' t[i]) i.2
  have hf : ∀ t, f (f t) = t := by
    intro t
    apply Vector.ext
    intro j hj
    simp only [f, Vector.getElem_set]
    split
    · subst_vars; simp
    · rfl
  refine ⟨⟨f, f, hf, hf⟩, fun t => hν _ _, fun t => hW t _, fun t => ?_⟩
  change (t.set i.1 (Equiv.swap a a' t[i]) i.2)[i] = a' ↔ t[i] = a
  simp [Equiv.swap_apply_eq_iff]

/-- **Guessing salted points.** Secrets are uniform vectors of salts; the
`j`-th hidden point is `enc j (t[pos j])` for injective encodings (e.g.
`x ↦ sep ‖ x ‖ symbol`) at any positions `pos j`; the program
depends on the salts only through a `view` that ignores the hidden positions.
Then it queries a hidden point with probability `≤ q·(k/|A|)`. -/
theorem hit_guess_salted {A V ι : Type} [Fintype A] [DecidableEq A] [Fintype ι] {n : Nat}
    (ν : PMF (Vector A n)) (hν : ∀ a b, ν a = ν b) (view : Vector A n → V)
    (pos : ι → Fin n) (enc : ι → A → σ.Domain) (henc : ∀ j, Function.Injective (enc j))
    (hview : ∀ j t b, view (t.set (pos j).1 b (pos j).2) = view t)
    (c : V → AdaptiveComp σ α) (L : V → QueryLog σ) {q : Nat} (hc : ∀ v, Within q (c v)) :
    (ν.bind fun t => hit {x | ∃ j, enc j (t[pos j]) = x} (c (view t)) (L (view t))) true
      ≤ q * (Fintype.card ι * (Fintype.card A : ℝ≥0∞)⁻¹) := by
  refine hit_guess_points ν view (fun j t => enc j (t[pos j])) c L hc fun v j x => ?_
  by_cases hx : ∃ a, enc j a = x
  · obtain ⟨a, rfl⟩ := hx
    have hset : {t : Vector A n | view t = v ∧ enc j t[pos j] = enc j a}
        = {t | view t = v} ∩ {t | t[pos j] = a} := by
      ext t; simp [(henc j).eq_iff]
    rw [hset, vector_coord_prob ν hν (pos j) _ (fun t b => by simp [hview]) a]
  · have hset : {t : Vector A n | view t = v ∧ enc j t[pos j] = x} = ∅ := by
      ext t; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun h => hx ⟨_, h.2⟩
    rw [hset, measure_empty]
    exact zero_le

end Guessing

end LazyOracle
