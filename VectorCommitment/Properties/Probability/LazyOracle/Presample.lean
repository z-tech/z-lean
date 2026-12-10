import VectorCommitment.Properties.Probability.LazyOracle.Basic

/-! # Pre-sampling the lazy oracle

`run` depends on the starting log only through its lookups (`run_congr`);
pre-sampling fresh points (`presample`) does not change the result
distribution (`presample_run`); facts about pre-sampled tables; and two
openings of one non-programmed commitment (`two_openings_le`).
-/

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {σ : OracleSpec} {α : Type}

/-! ## Lazy random-oracle lemmas -/

/-- `run` depends on the starting log only through its lookups (result marginal). -/
theorem run_congr (c : AdaptiveComp σ α) : ∀ (L₁ L₂ : QueryLog σ), L₁.lookup = L₂.lookup →
    (c.run L₁).map Prod.fst = (c.run L₂).map Prod.fst := by
  induction c with
  | ret a => intro L₁ L₂ _; rw [AdaptiveComp.run_ret, AdaptiveComp.run_ret, PMF.pure_map, PMF.pure_map]
  | call d k ih =>
    intro L₁ L₂ h
    have hd : L₁.lookup d = L₂.lookup d := congrFun h d
    simp only [AdaptiveComp.run, hd]
    cases hl : L₂.lookup d with
    | some r => exact ih r L₁ L₂ h
    | none =>
      simp only [PMF.map_bind]
      congr 1; funext r
      exact ih r _ _ (by funext x; simp only [lookup_append, h])

/-- Pre-sampling one fresh point does not change the result distribution. -/
theorem presample_one (c : AdaptiveComp σ α) : ∀ (L : QueryLog σ) (d : σ.Domain), L.lookup d = none →
    (c.run L).map Prod.fst =
      (uniformAnswer σ.Range).bind fun h => (c.run (L.append d h)).map Prod.fst := by
  induction c with
  | ret a =>
    intro L d _
    simp only [AdaptiveComp.run_ret, PMF.pure_map, PMF.bind_const]
  | call d' k ih =>
    intro L d hd
    simp only [AdaptiveComp.run]
    cases hL : L.lookup d' with
    | some r =>
      have : ∀ h, (L.append d h).lookup d' = some r := by
        intro h; rw [lookup_append]; split_ifs with e
        · subst e; rw [hd] at hL; cases hL
        · exact hL
      simp only [this]
      exact ih r L d hd
    | none =>
      by_cases e : d' = d
      · subst e
        simp only [lookup_append, ite_true, PMF.map_bind]
      · have h1 : ∀ h, (L.append d h).lookup d' = none := by
          intro h; rw [lookup_append, ite_eq_right (Ne.symm e)]; exact hL
        simp only [h1, PMF.map_bind]
        have h2 : ∀ r, (L.append d' r).lookup d = none := by
          intro r; rw [lookup_append, ite_eq_right e]; exact hd
        simp only [fun r => ih r (L.append d' r) d (h2 r)]
        rw [PMF.bind_comm]
        congr 1; funext h; congr 1; funext r
        exact run_congr _ _ _ (by
          funext x; simp only [lookup_append]
          by_cases h3 : d' = x <;> by_cases h4 : d = x <;> simp_all)

/-- Sample fresh uniform answers for the points `ds`, in order, onto `L`. -/
noncomputable def presample : List σ.Domain → QueryLog σ → PMF (QueryLog σ)
  | [], L => PMF.pure L
  | d :: ds, L => (uniformAnswer σ.Range).bind fun h => presample ds (L.append d h)

theorem presample_run (c : AdaptiveComp σ α) : ∀ (ds : List σ.Domain) (L : QueryLog σ),
    ds.Nodup → (∀ d ∈ ds, L.lookup d = none) →
    (c.run L).map Prod.fst = (presample ds L).bind fun T => (c.run T).map Prod.fst := by
  intro ds
  induction ds with
  | nil => intro L _ _; simp [presample]
  | cons d ds ih =>
    intro L hnd hL
    rw [presample_one c L d (hL d (by simp))]
    simp only [presample, PMF.bind_bind]
    congr 1; funext h
    refine ih _ (List.nodup_cons.mp hnd).2 fun d' hd' => ?_
    have : d ≠ d' := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hd')
    rw [lookup_append, ite_eq_right this]; exact hL d' (by simp [hd'])

theorem presample_lookup_not_mem : ∀ (ds : List σ.Domain) (L T : QueryLog σ),
    T ∈ (presample ds L).support → ∀ x ∉ ds, T.lookup x = L.lookup x := by
  intro ds
  induction ds with
  | nil => intro L T hT x _; simp [presample] at hT; rw [hT]
  | cons d ds ih =>
    intro L T hT x hx
    simp only [presample, PMF.support_bind, Set.mem_iUnion] at hT
    obtain ⟨h, _, hT⟩ := hT
    rw [ih _ _ hT x (fun m => hx (by simp [m])), lookup_append,
      ite_eq_right (fun e => hx (by simp [e]))]

theorem presample_lookup_mem : ∀ (ds : List σ.Domain) (L T : QueryLog σ),
    T ∈ (presample ds L).support → ∀ x ∈ ds, ∃ v, T.lookup x = some v := by
  intro ds
  induction ds with
  | nil => intro L T _ x hx; simp at hx
  | cons d ds ih =>
    intro L T hT x hx
    simp only [presample, PMF.support_bind, Set.mem_iUnion] at hT
    obtain ⟨h, _, hT⟩ := hT
    by_cases hm : x ∈ ds
    · exact ih _ _ hT x hm
    · have : x = d := by simpa [hm] using hx
      subst this
      exact ⟨h, by rw [presample_lookup_not_mem _ _ _ hT x hm, lookup_append, ite_eq_left rfl]⟩

/-- Runs only extend the cache. -/
theorem run_lookup_of_mem (c : AdaptiveComp σ α) : ∀ (L : QueryLog σ) (p : α × QueryLog σ),
    p ∈ (c.run L).support → ∀ x v, L.lookup x = some v → p.2.lookup x = some v := by
  induction c with
  | ret a => intro L p hp x v h; simp at hp; rw [hp]; exact h
  | call d k ih =>
    intro L p hp x v h
    simp only [AdaptiveComp.run] at hp
    cases hL : L.lookup d with
    | some r => rw [hL] at hp; exact ih r L p hp x v h
    | none =>
      rw [hL] at hp
      simp only [PMF.support_bind, Set.mem_iUnion] at hp
      obtain ⟨r, _, hp⟩ := hp
      refine ih r _ p hp x v ?_
      rw [lookup_append, ite_eq_right]; · exact h
      rintro rfl; rw [hL] at h; cases h

theorem toOuterMeasure_le_of_support {β : Type} (p : PMF β) {s t : Set β}
    (h : ∀ x ∈ p.support, x ∈ s → x ∈ t) : p.toOuterMeasure s ≤ p.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ s
  · by_cases hp : x ∈ p.support
    · simp [Set.indicator, hx, h x hp hx]
    · rw [PMF.mem_support_iff, not_not] at hp; simp [Set.indicator, hp]
  · simp [Set.indicator, hx]

open Classical in
/-- A fresh pre-sampled point hits a fixed value with probability `1/|R|`. -/
theorem presample_hit : ∀ (ds : List σ.Domain) (L : QueryLog σ) (b : σ.Domain) (v : σ.Range),
    ds.Nodup → b ∈ ds →
    (presample ds L).toOuterMeasure {T | T.lookup b = some v} ≤ (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ hb; simp at hb
  | cons d ds ih =>
    intro L b v hnd hb
    simp only [presample, PMF.toOuterMeasure_bind_apply]
    have hnd' := List.nodup_cons.mp hnd
    by_cases e : b = d
    · subst e
      calc ∑' h, uniformAnswer σ.Range h *
            (presample ds (L.append b h)).toOuterMeasure {T | T.lookup b = some v}
          ≤ ∑' h, uniformAnswer σ.Range h * (if h = v then 1 else 0) := by
            refine ENNReal.tsum_le_tsum fun h => ?_
            gcongr
            split_ifs with hv
            · exact (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
                (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))
            · refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr ?_)
              rw [Set.disjoint_left]
              intro T hT hT'
              rw [Set.mem_ofPred_eq, presample_lookup_not_mem _ _ _ hT b hnd'.1, lookup_append,
                ite_eq_left rfl] at hT'
              exact hv (Option.some.inj hT')
        _ = (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
            rw [tsum_fintype]; simp [uniformAnswer_apply]
    · have hb' : b ∈ ds := by simpa [e] using hb
      calc ∑' h, uniformAnswer σ.Range h *
            (presample ds (L.append d h)).toOuterMeasure {T | T.lookup b = some v}
          ≤ ∑' h, uniformAnswer σ.Range h * (Fintype.card σ.Range : ℝ≥0∞)⁻¹ :=
            ENNReal.tsum_le_tsum fun h => by gcongr; exact ih _ b v hnd'.2 hb'
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Two distinct fresh pre-sampled points agree with probability `≤ 1/|R|`. -/
theorem presample_eq_le : ∀ (ds : List σ.Domain) (L : QueryLog σ) (a b : σ.Domain),
    ds.Nodup → a ∈ ds → b ∈ ds → a ≠ b →
    (presample ds L).toOuterMeasure {T | T.lookup a = T.lookup b} ≤
      (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ ha; simp at ha
  | cons d ds ih =>
    intro L a b hnd ha hb hab
    simp only [presample, PMF.toOuterMeasure_bind_apply]
    have hnd' := List.nodup_cons.mp hnd
    have key : ∀ (a b : σ.Domain), a = d → b ∈ ds →
        ∑' h, uniformAnswer σ.Range h *
          (presample ds (L.append d h)).toOuterMeasure {T | T.lookup a = T.lookup b} ≤
          (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
      intro a b ea hb2
      subst ea
      calc ∑' h, uniformAnswer σ.Range h *
            (presample ds (L.append a h)).toOuterMeasure {T | T.lookup a = T.lookup b}
          ≤ ∑' h, uniformAnswer σ.Range h * (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
            refine ENNReal.tsum_le_tsum fun h => ?_
            gcongr
            refine le_trans (toOuterMeasure_le_of_support _ (t := {T | T.lookup b = some h})
              fun T hT hT' => ?_) (presample_hit _ _ b h hnd'.2 hb2)
            simp only [Set.mem_ofPred_eq] at hT' ⊢
            rw [← hT', presample_lookup_not_mem _ _ _ hT a hnd'.1, lookup_append, ite_eq_left rfl]
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    by_cases ea : a = d
    · exact key a b ea (by simpa [ea ▸ hab |>.symm] using hb)
    by_cases eb : b = d
    · have := key b a eb (by simpa [ea] using ha)
      simpa only [eq_comm] using this
    · calc ∑' h, uniformAnswer σ.Range h *
            (presample ds (L.append d h)).toOuterMeasure {T | T.lookup a = T.lookup b}
          ≤ ∑' h, uniformAnswer σ.Range h * (Fintype.card σ.Range : ℝ≥0∞)⁻¹ :=
            ENNReal.tsum_le_tsum fun h => by
              gcongr; exact ih _ a b hnd'.2 (by simpa [ea] using ha) (by simpa [eb] using hb) hab
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- An opening stage followed by one query of a cached point, accepting iff the
cached answer passes `g`, accepts only if `P` holds. -/
theorem final_query_le {Pf : Type} (op : AdaptiveComp σ Pf) (x : Pf → σ.Domain)
    (g : Pf → σ.Range → Bool) (L : QueryLog σ) (t : Pf → σ.Range)
    (hL : ∀ pf, L.lookup (x pf) = some (t pf)) (P : Prop) [Decidable P]
    (hP : ∀ pf, g pf (t pf) = true → P) :
    ((op.bind fun pf => AdaptiveComp.call (x pf) fun h => AdaptiveComp.ret (g pf h)).run L).map
      Prod.fst true ≤ if P then 1 else 0 := by
  split_ifs with hp
  · exact PMF.coe_le_one _ _
  · refine le_of_eq ((PMF.apply_eq_zero_iff _ _).mpr ?_)
    rw [PMF.support_map]
    rintro ⟨w, hw, hw1⟩
    rw [AdaptiveComp.run_bind, PMF.support_bind] at hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨u, hu, hw⟩ := hw
    have hl := run_lookup_of_mem op L u hu (x u.1) (t u.1) (hL u.1)
    simp only [AdaptiveComp.run, hl, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact hp (hP u.1 hw1)

open Classical in
/-- **Two openings of one non-programmed commitment.** A commitment stage
followed, in two separate experiments, by openings that must hit the cap under
two disjoint families of oracle points (`d₀ r`, `d₁ r` for salts `r`): the two
acceptance probabilities sum to at most `1 + |Salt|²/|R|`. -/
theorem two_openings_le {Salt C S Pf : Type} [Fintype Salt]
    (d₀ d₁ : Salt → σ.Domain) (ds : List σ.Domain) (hnd : ds.Nodup)
    (h₀ : ∀ r, d₀ r ∈ ds) (h₁ : ∀ r, d₁ r ∈ ds) (hne : ∀ r r', d₀ r ≠ d₁ r')
    (acc : C → σ.Range → Bool) (hacc : ∀ c a b, acc c a = true → acc c b = true → a = b)
    (salt : Pf → Salt)
    (prog : AdaptiveComp σ (C × S)) (op₀ op₁ : S → AdaptiveComp σ Pf) :
    simulateQ ((prog.bind fun p => (op₀ p.2).bind fun pf => AdaptiveComp.ret (p.1, pf)).bind
        fun v => AdaptiveComp.call (d₀ (salt v.2)) fun h => AdaptiveComp.ret (acc v.1 h))
        true +
    simulateQ ((prog.bind fun p => (op₁ p.2).bind fun pf => AdaptiveComp.ret (p.1, pf)).bind
        fun v => AdaptiveComp.call (d₁ (salt v.2)) fun h => AdaptiveComp.ret (acc v.1 h))
        true ≤
      1 + (Fintype.card Salt : ℝ≥0∞) ^ 2 * (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
  set N := (Fintype.card σ.Range : ℝ≥0∞)⁻¹
  -- reassociate
  have e : ∀ (d : Salt → σ.Domain) (op : S → AdaptiveComp σ Pf),
      ((prog.bind fun p => (op p.2).bind fun pf => AdaptiveComp.ret (p.1, pf)).bind
        fun v => AdaptiveComp.call (d (salt v.2)) fun h => AdaptiveComp.ret (acc v.1 h)) =
      prog.bind fun p => (op p.2).bind fun pf =>
        AdaptiveComp.call (d (salt pf)) fun h => AdaptiveComp.ret (acc p.1 h) := by
    intro d op
    rw [bind_assoc']
    congr 1; funext p
    rw [bind_assoc']
    rfl
  rw [e, e]
  set π := presample ds (QueryLog.empty : QueryLog σ)
  have hpre : ∀ {β : Type} (c : AdaptiveComp σ β),
      simulateQ c = π.bind fun T => (c.run T).map Prod.fst := fun c =>
    presample_run c ds _ hnd fun _ _ => rfl
  rw [hpre, hpre, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  set B : Set (QueryLog σ) := {T | ∃ r r', T.lookup (d₀ r) = T.lookup (d₁ r')}
  -- per table
  have hT : ∀ T ∈ π.support,
      ((prog.bind fun p => (op₀ p.2).bind fun pf =>
          AdaptiveComp.call (d₀ (salt pf)) fun h => AdaptiveComp.ret (acc p.1 h)).run T).map
          Prod.fst true +
      ((prog.bind fun p => (op₁ p.2).bind fun pf =>
          AdaptiveComp.call (d₁ (salt pf)) fun h => AdaptiveComp.ret (acc p.1 h)).run T).map
          Prod.fst true ≤ 1 + B.indicator 1 T := by
    intro T hTs
    have hv : ∀ (d : Salt → σ.Domain), (∀ r, d r ∈ ds) → ∃ tv : Salt → σ.Range,
        ∀ r, T.lookup (d r) = some (tv r) := by
      intro d hd
      exact ⟨fun r => Classical.choose (presample_lookup_mem ds _ T hTs (d r) (hd r)),
        fun r => Classical.choose_spec (presample_lookup_mem ds _ T hTs (d r) (hd r))⟩
    obtain ⟨t₀, ht₀⟩ := hv d₀ h₀
    obtain ⟨t₁, ht₁⟩ := hv d₁ h₁
    set μ := prog.run T
    have hstage : ∀ (d : Salt → σ.Domain) (op : S → AdaptiveComp σ Pf) (tv : Salt → σ.Range),
        (∀ r, T.lookup (d r) = some (tv r)) →
        ((prog.bind fun p => (op p.2).bind fun pf =>
          AdaptiveComp.call (d (salt pf)) fun h => AdaptiveComp.ret (acc p.1 h)).run T).map
          Prod.fst true ≤
          ∑' u, μ u * (if ∃ r, acc u.1.1 (tv r) = true then 1 else 0) := by
      intro d op tv htv
      rw [AdaptiveComp.run_bind, PMF.map_bind, PMF.bind_apply]
      refine ENNReal.tsum_le_tsum fun u => ?_
      by_cases hu : u ∈ μ.support
      · gcongr
        exact final_query_le (op u.1.2) (fun pf => d (salt pf))
          (fun _ h => acc u.1.1 h) u.2 (fun pf => tv (salt pf))
          (fun pf => run_lookup_of_mem prog T u hu _ _ (htv _)) _
          (fun pf hpf => ⟨salt pf, hpf⟩)
      · rw [PMF.mem_support_iff, not_not] at hu
        have hu' : prog.run T u = 0 := hu
        simp [hu']
    refine (add_le_add (hstage d₀ op₀ t₀ ht₀) (hstage d₁ op₁ t₁ ht₁)).trans ?_
    rw [← ENNReal.tsum_add]
    calc ∑' u, (μ u * (if ∃ r, acc u.1.1 (t₀ r) = true then 1 else 0) +
            μ u * (if ∃ r, acc u.1.1 (t₁ r) = true then 1 else 0))
        ≤ ∑' u, μ u * (1 + B.indicator 1 T) := by
          refine ENNReal.tsum_le_tsum fun u => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          by_cases a : ∃ r, acc u.1.1 (t₀ r) = true <;> by_cases b : ∃ r, acc u.1.1 (t₁ r) = true
          · obtain ⟨r, hr⟩ := a; obtain ⟨r', hr'⟩ := b
            have hB : T ∈ B := ⟨r, r', by rw [ht₀, ht₁, hacc _ _ _ hr hr']⟩
            rw [ite_eq_left ⟨r, hr⟩, ite_eq_left ⟨r', hr'⟩, Set.indicator_of_mem hB]
            simp
          all_goals simp [a, b]
      _ = 1 + B.indicator 1 T := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  calc ∑' T, (π T * ((prog.bind fun p => (op₀ p.2).bind fun pf =>
          AdaptiveComp.call (d₀ (salt pf)) fun h => AdaptiveComp.ret (acc p.1 h)).run T).map
          Prod.fst true +
        π T * ((prog.bind fun p => (op₁ p.2).bind fun pf =>
          AdaptiveComp.call (d₁ (salt pf)) fun h => AdaptiveComp.ret (acc p.1 h)).run T).map
          Prod.fst true)
      ≤ ∑' T, π T * (1 + B.indicator 1 T) := by
        refine ENNReal.tsum_le_tsum fun T => ?_
        rw [← mul_add]
        by_cases hTs : T ∈ π.support
        · exact mul_le_mul_of_nonneg_left (hT T hTs) zero_le
        · rw [PMF.mem_support_iff, not_not] at hTs; simp [hTs]
    _ = 1 + π.toOuterMeasure B := by
        simp only [mul_add, mul_one, ENNReal.tsum_add, PMF.tsum_coe, PMF.toOuterMeasure_apply]
        congr 1
        refine tsum_congr fun T => ?_
        by_cases h : T ∈ B <;> simp [h]
    _ ≤ 1 + (Fintype.card Salt : ℝ≥0∞) ^ 2 * N := by
        gcongr
        have hB : B = ⋃ r, ⋃ r', {T : QueryLog σ | T.lookup (d₀ r) = T.lookup (d₁ r')} := by
          ext T; simp [B]
        rw [hB]
        refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
        calc ∑ r, π.toOuterMeasure (⋃ r', {T : QueryLog σ | T.lookup (d₀ r) = T.lookup (d₁ r')})
            ≤ ∑ _r : Salt, ∑ _r' : Salt, N := by
              refine Finset.sum_le_sum fun r _ => (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
              exact Finset.sum_le_sum fun r' _ =>
                presample_eq_le ds _ _ _ hnd (h₀ r) (h₁ r') (hne r r')
          _ = (Fintype.card Salt : ℝ≥0∞) ^ 2 * N := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, mul_assoc]

end LazyOracle
