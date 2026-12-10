import VectorCommitment.Instances.ArkMc.Security
import VectorCommitment.Instances.ArkMc.Privacy
import VectorCommitment.Instances.ArkMc.Oracle

/-! # Equivocation of the based construction

## `equivocation_rom` is false

`Equivocation` (Security.lean) uses the lazy random oracle with **no
programming**. The simulator is a distribution over oracle programs. It may
query the oracle as much as it likes but cannot choose answers, and the
observer then queries the same oracle. The simulator must fix the cap `C`
before it learns the values. To open to a value `x` it needs salts and
siblings that verify against `C`. With no internal level (the leaf digests
are the cap) that means some salt `r` with `H(sep ‖ r ‖ x) = C`, and nothing
else is free.

Take two values `x₀ ≠ x₁`. Pre-sample the `2·2^s` leaf points (`presample`).
For every table, the commitment stage is the same program in both
experiments, and opening `xᵢ` is accepted only if `C ∈ {H(sep‖r‖xᵢ)}`. These
two sets are disjoint unless two pre-sampled points collide. So the two
acceptance probabilities sum to at most `1 + 2^{2s}/2^κ`
(`two_openings_le`), however much the simulator searches. The honest opening
is always accepted. Equivocation with error `ε` would therefore force
`2 - 2ε ≤ 1 + 2^{2s}/2^κ`.

`Counter` instantiates this with one symbol, no internal level, `s = 2`,
`κ = 8` and a one-call observer that recomputes the opened leaf and compares
it with the cap. The book's error is `n·q/2^s + V·q/2^κ = 1/4 + 0`, while the
two experiments sum to `≤ 1 + 1/16`. Then `2 - 1/2 ≤ 17/16` is false:
`Counter.not_equivocation`, and `equivocation_rom_false` refutes the
universally quantified statement, even with the extra hypotheses of
`privacy_rom'`.

The same argument works for any parameters with `ε < 1/2 - 2^{2s-κ-1}`, so it
covers every realistic choice. With internal levels the free sibling digests
help the simulator but do not save the statement. For example, a batch that
opens every position leaves no free sibling, and only `2^{sn}` salt choices
remain against the fixed `κ`-bit cap.

The book's proof conditions "the hidden labels" on the cap. That is oracle
programming.

## The corrected statement: programmable random oracle

`ProgEquivocation` gives the simulator, at opening time, a query log that the
observer's oracle answers from (`simulateQFrom`), with fresh answers
elsewhere. The equivocator works as follows (`simCommit`, `simOpen`):

* Commit: sample honest coins and a table on a finite set covering every
  honest run and every leaf input (`eqDset`). Commit honestly to an all-zero
  dummy message.
* Open at `qs` with values `vs`: let `msg'` be the dummy updated at `qs` with
  `vs`. Rename the table by the involution `sig` that exchanges the leaf
  inputs of the dummy with those of `msg'` (same salts). Output the honest
  opening of `msg'` and the renamed table.

Renaming fixes every internal-vertex input (`leafPt_ne_internal`, which needs
`depth < 2^16`). It moves leaf inputs of distinct positions apart
(`leafPt_index`, which needs `n < 2^64`). It also preserves the uniform table
(`presample_rename_inv`). So the cap is unchanged (`view_relabel`). The joint
distribution is then **exactly** the real world for `msg'` (`ideal_eq_real`).
This uses lazy = eager sampling (`eager`).

`msg'` agrees with the real message on `qs`. Selective-opening privacy
therefore puts both real worlds within `ε` of the same simulator, which gives
error `2ε` (`progEquivocation_of_privacy`). `equivocation_prom` instantiates
this with `privacy_rom'`'s bound and hypotheses:

* `hcoins`: the coins are the salts under every oracle. Without it,
  `coinsAt` may depend on the oracle and the salts need not be uniform.
* `hfit`: the separators fit their byte widths.

The privacy conclusion is taken as the hypothesis `hpriv`;
`equivocation_prom_closed` discharges it with `privacy_rom'`.

**The tight error.** Going through the privacy simulator twice costs `2ε`.
The book's error is reached directly (`progEquivocation_tight`): the opening
stage `simOpen₂` also erases, from the handed-out table, every leaf input of an
unopened position (`unopPts`). After a second relabelling (`ideal_tau`), the
ideal world is the honest world of `msg` with those entries erased. The real
world keeps only the entries its honest run reads (`hidPts`), so the two worlds
agree until the observer queries `hidPts` (`Oracle.untilBad_bind`). A third
relabelling moves the unopened salts to `fixed` (`hit_rho`), so the view no
longer depends on them, and `Oracle.hit_guess_salted` bounds that event by
`q·(#unopened)/2^s ≤ n·q/2^s`. `equivocation_prom_tight` states the book's
bound `n·q/2^s + V·q/2^κ`, with no privacy hypothesis.
-/

namespace ArkMc.Equiv

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {σ : OracleSpec} {α : Type}

/-! ## Lazy random-oracle lemmas -/

theorem lookup_append (L : QueryLog σ) (d : σ.Domain) (r : σ.Range) (x : σ.Domain) :
    (L.append d r).lookup x = if d = x then some r else L.lookup x := by
  by_cases h : d = x
  · subst h; simp [QueryLog.lookup, QueryLog.append]
  · simp [QueryLog.lookup, QueryLog.append, h]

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
    rw [ArkMc.bind_assoc']
    congr 1; funext p
    rw [ArkMc.bind_assoc']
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

/-! ## Eager tables -/

section Eager

variable {β : Type}

/-- Every oracle input appearing anywhere in a program (finite: finite answers). -/
noncomputable def points : AdaptiveComp σ α → Finset σ.Domain
  | .ret _ => ∅
  | .call d k => insert d (Finset.univ.biUnion fun r => points (k r))

theorem evalAt_congr (c : AdaptiveComp σ α) : ∀ (H H' : σ.Domain → σ.Range),
    (∀ x ∈ points c, H x = H' x) → evalAt H c = evalAt H' c := by
  induction c with
  | ret a => intro _ _ _; rfl
  | call d k ih =>
    intro H H' h
    have hd : H d = H' d := h d (by simp [points])
    change evalAt H (k (H d)) = evalAt H' (k (H' d))
    rw [hd]
    exact ih _ H H' fun x hx => h x
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨H' d, Finset.mem_univ _, hx⟩)))

/-- The oracle a log defines (default off the log). -/
noncomputable def tableFn (T : QueryLog σ) : σ.Domain → σ.Range := fun x => (T.lookup x).getD default

theorem run_full (c : AdaptiveComp σ α) : ∀ T : QueryLog σ, (∀ x ∈ points c, (T.lookup x).isSome) →
    (c.run T).map Prod.fst = PMF.pure (evalAt (tableFn T) c) := by
  induction c with
  | ret a => intro T _; rw [AdaptiveComp.run_ret, PMF.pure_map]; rfl
  | call d k ih =>
    intro T h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h d (by simp [points]))
    simp only [AdaptiveComp.run, hv]
    have : tableFn T d = v := by simp [tableFn, hv]
    change _ = PMF.pure (evalAt (tableFn T) (k (tableFn T d)))
    rw [this]
    exact ih v T fun x hx => h x
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩)))

theorem points_bind (c : AdaptiveComp σ α) (f : α → AdaptiveComp σ β) (H : σ.Domain → σ.Range) :
    points (f (evalAt H c)) ⊆ points (c.bind f) := by
  induction c with
  | ret a => exact subset_rfl
  | call d k ih =>
    intro x hx
    have := ih (H d) hx
    simp only [AdaptiveComp.bind, points, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact Or.inr ⟨H d, this⟩

theorem lookup_append_log (T L : QueryLog σ) (x : σ.Domain) :
    QueryLog.lookup (T ++ L) x = (T.lookup x).or (L.lookup x) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    by_cases h : e.1 = x
    · simp [QueryLog.lookup, h]
    · simp only [QueryLog.lookup, List.cons_append, List.find?_cons, h, decide_false] at ih ⊢
      exact ih

theorem presample_eq_map : ∀ (ds : List σ.Domain) (L : QueryLog σ),
    presample ds L = (presample ds []).map (· ++ L) := by
  intro ds
  induction ds with
  | nil => intro L; simp only [presample, PMF.pure_map, List.nil_append]
  | cons d ds ih =>
    intro L
    simp only [presample, PMF.map_bind]
    congr 1; funext h
    rw [ih, ih (QueryLog.append [] d h), PMF.map_comp]
    congr 1; funext T; simp [QueryLog.append]

/-- A function of logs that depends only on their lookups. -/
def LookupInv (F : QueryLog σ → β) : Prop := ∀ L₁ L₂ : QueryLog σ, L₁.lookup = L₂.lookup → F L₁ = F L₂

theorem presample_bind_congr (ds : List σ.Domain) {L₁ L₂ : QueryLog σ} (h : L₁.lookup = L₂.lookup)
    {F : QueryLog σ → PMF β} (hF : LookupInv F) :
    (presample ds L₁).bind F = (presample ds L₂).bind F := by
  rw [presample_eq_map ds L₁, presample_eq_map ds L₂, PMF.bind_map, PMF.bind_map]
  congr 1; funext T
  exact hF _ _ (by funext x; simp only [lookup_append_log, h])

theorem presample_perm {ds₁ ds₂ : List σ.Domain} (hp : ds₁.Perm ds₂) :
    ∀ (L : QueryLog σ) {F : QueryLog σ → PMF β}, LookupInv F →
      (presample ds₁ L).bind F = (presample ds₂ L).bind F := by
  induction hp with
  | nil => intro _ _ _; rfl
  | cons x _ ih =>
    intro L F hF
    simp only [presample, PMF.bind_bind]
    congr 1; funext h
    exact ih _ hF
  | swap x y l =>
    intro L F hF
    by_cases e : x = y
    · subst e; rfl
    simp only [presample, PMF.bind_bind]
    rw [PMF.bind_comm]
    congr 1; funext h; congr 1; funext h'
    apply presample_bind_congr _ _ hF
    funext z
    simp only [lookup_append]
    by_cases h1 : y = z <;> by_cases h2 : x = z <;> simp_all
  | trans _ _ ih₁ ih₂ => intro L F hF; exact (ih₁ L hF).trans (ih₂ L hF)

/-- Rename the inputs of a log. -/
def rename (τ : σ.Domain → σ.Domain) (L : QueryLog σ) : QueryLog σ := L.map fun e => (τ e.1, e.2)

theorem lookup_rename (τ : Equiv.Perm σ.Domain) (L : QueryLog σ) (x : σ.Domain) :
    (rename τ L).lookup x = L.lookup (τ.symm x) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases h : e.1 = τ.symm x
    · have h' : τ e.1 = x := by rw [h]; simp
      simp [rename, QueryLog.lookup, h]
    · have h' : ¬ τ e.1 = x := fun e' => h (by rw [← e']; simp)
      simp only [rename, QueryLog.lookup, List.map_cons, List.find?_cons, h, h', decide_false] at ih ⊢
      exact ih

theorem presample_map_rename (τ : σ.Domain → σ.Domain) : ∀ (ds : List σ.Domain) (L : QueryLog σ),
    (presample ds L).map (rename τ) = presample (ds.map τ) (rename τ L) := by
  intro ds
  induction ds with
  | nil => intro L; simp only [presample, PMF.pure_map, List.map_nil]
  | cons d ds ih =>
    intro L
    simp only [presample, PMF.map_bind, List.map_cons]
    congr 1; funext h
    rw [ih]; rfl

theorem presample_rename_inv (τ : Equiv.Perm σ.Domain) (ds : List σ.Domain) (hnd : ds.Nodup)
    (hτ : ∀ x, τ x ∈ ds ↔ x ∈ ds) {F : QueryLog σ → PMF β} (hF : LookupInv F) :
    (presample ds []).bind (fun T => F (rename τ T)) = (presample ds []).bind F := by
  have h1 : (presample ds []).bind (fun T => F (rename τ T)) =
      ((presample ds []).map (rename τ)).bind F := by rw [PMF.bind_map]; rfl
  rw [h1, presample_map_rename]
  refine presample_perm ?_ _ hF
  rw [List.perm_ext_iff_of_nodup (hnd.map τ.injective) hnd]
  intro a
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact (hτ b).mpr hb
  · intro ha; exact ⟨τ.symm a, (hτ _).mp (by simpa using ha), by simp⟩

theorem presample_append_list : ∀ (ds₁ ds₂ : List σ.Domain) (L : QueryLog σ),
    presample (ds₁ ++ ds₂) L = (presample ds₁ L).bind (presample ds₂) := by
  intro ds₁
  induction ds₁ with
  | nil => intro ds₂ L; simp [presample]
  | cons d ds ih =>
    intro ds₂ L
    simp only [List.cons_append, presample, PMF.bind_bind, ih]

theorem bind_congr_support {γ : Type} (p : PMF γ) (f g : γ → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]

theorem simulateQFrom_lookupInv (c : AdaptiveComp σ α) :
    LookupInv fun L => AdaptiveComp.simulateQFrom c L :=
  fun L₁ L₂ h => run_congr c L₁ L₂ h

end Eager

/-! ## Erasing log entries and splitting a pre-sampled table -/

section Erase

variable {β : Type}

theorem lookup_cons_ne (e : σ.Domain × σ.Range) (L : QueryLog σ) {x : σ.Domain} (h : e.1 ≠ x) :
    QueryLog.lookup (e :: L) x = L.lookup x := by
  simp [QueryLog.lookup, h]

theorem lookup_cons_self (e : σ.Domain × σ.Range) (L : QueryLog σ) :
    QueryLog.lookup (e :: L) e.1 = some e.2 := by
  simp [QueryLog.lookup]

open Classical in
/-- Drop the entries of a log at the points of `U`. -/
noncomputable def eraseL (U : Set σ.Domain) (L : QueryLog σ) : QueryLog σ :=
  L.filter fun e => !decide (e.1 ∈ U)

open Classical in
theorem lookup_eraseL (U : Set σ.Domain) (L : QueryLog σ) (x : σ.Domain) :
    (eraseL U L).lookup x = if x ∈ U then none else L.lookup x := by
  classical
  induction L with
  | nil => simp [eraseL, QueryLog.lookup]
  | cons e L ih =>
    by_cases he : e.1 ∈ U
    · have h1 : eraseL U (e :: L) = eraseL U L := by simp [eraseL, he]
      rw [h1, ih]
      by_cases hx : x ∈ U
      · simp [hx]
      · have : e.1 ≠ x := fun h => hx (h ▸ he)
        simp [hx, lookup_cons_ne e L this]
    · have h1 : eraseL U (e :: L) = e :: eraseL U L := by simp [eraseL, he]
      rw [h1]
      by_cases hex : e.1 = x
      · subst hex
        simp only [lookup_cons_self, he, ite_false]
      · rw [lookup_cons_ne e _ hex, lookup_cons_ne e _ hex, ih]

theorem eraseL_congr (U : Set σ.Domain) {L₁ L₂ : QueryLog σ} (h : L₁.lookup = L₂.lookup) :
    (eraseL U L₁).lookup = (eraseL U L₂).lookup := by
  funext x; rw [lookup_eraseL, lookup_eraseL, h]

theorem presample_bind_const (ds : List σ.Domain) (L : QueryLog σ) (K : QueryLog σ → PMF β)
    (h : ∀ T ∈ (presample ds L).support, K T = K L) : (presample ds L).bind K = K L := by
  rw [bind_congr_support _ K (fun _ => K L) h, PMF.bind_const]

theorem presample_simulateQFrom (c : AdaptiveComp σ α) (ds : List σ.Domain) (L : QueryLog σ)
    (hnd : ds.Nodup) (hL : ∀ d ∈ ds, L.lookup d = none) :
    (presample ds L).bind (fun T => AdaptiveComp.simulateQFrom c T) = AdaptiveComp.simulateQFrom c L :=
  (presample_run c ds L hnd hL).symm

open Classical in
/-- Split a pre-sampled table into its part outside `E` and its part inside `E`. -/
theorem presample_split (D : List σ.Domain) (E : Set σ.Domain) {K : QueryLog σ → PMF β}
    (hK : LookupInv K) :
    (presample D []).bind K = (presample (D.filter fun x => !decide (x ∈ E)) []).bind fun T₁ =>
      (presample (D.filter fun x => decide (x ∈ E)) T₁).bind K := by
  have hp : ((D.filter fun x => !decide (x ∈ E)) ++ D.filter fun x => decide (x ∈ E)).Perm D :=
    List.perm_append_comm.trans (List.filter_append_perm (fun x => decide (x ∈ E)) D)
  rw [← presample_perm hp [] hK, presample_append_list, PMF.bind_bind]

open Classical in
theorem split_out (D : List σ.Domain) (E : Set σ.Domain) {T₁ : QueryLog σ}
    (hT₁ : T₁ ∈ (presample (D.filter fun x => !decide (x ∈ E)) []).support) :
    ∀ x ∈ E, T₁.lookup x = none := by
  intro x hx
  refine (presample_lookup_not_mem _ [] T₁ hT₁ x fun hm => ?_).trans rfl
  have := (List.mem_filter.mp hm).2
  simp [hx] at this

open Classical in
theorem split_agree (D : List σ.Domain) (E : Set σ.Domain) {T₁ T : QueryLog σ}
    (hT : T ∈ (presample (D.filter fun x => decide (x ∈ E)) T₁).support) :
    ∀ x ∉ E, T.lookup x = T₁.lookup x := by
  intro x hx
  refine presample_lookup_not_mem _ T₁ T hT x fun hm => ?_
  have := (List.mem_filter.mp hm).2
  simp [hx] at this

open Classical in
theorem presample_split_eq (D : List σ.Domain) (E : Set σ.Domain) {K K' : QueryLog σ → PMF β}
    (hK : LookupInv K)
    (h : ∀ T₁ ∈ (presample (D.filter fun x => !decide (x ∈ E)) []).support,
      (presample (D.filter fun x => decide (x ∈ E)) T₁).bind K = K' T₁) :
    (presample D []).bind K = (presample (D.filter fun x => !decide (x ∈ E)) []).bind K' := by
  rw [presample_split D E hK]; exact bind_congr_support _ _ _ h

theorem hit_congr (S : Set σ.Domain) (c : AdaptiveComp σ α) {L₁ L₂ : QueryLog σ}
    (h : L₁.lookup = L₂.lookup) : Oracle.hit S c L₁ = Oracle.hit S c L₂ := by
  rw [Oracle.hit_eq_track, Oracle.hit_eq_track, run_congr _ L₁ L₂ h]

end Erase

/-! ## Finiteness -/

theorem finite_vector (β : Type) [Finite β] (n : Nat) : Finite (Vector β n) := by
  have := Fintype.ofFinite β
  refine Finite.of_injective (β := List.Vector β n) (fun v => ⟨v.toList, by simp⟩) ?_
  intro u v h
  have h' : u.toList = v.toList := congrArg Subtype.val h
  exact Vector.toList_inj.mp h'

theorem finite_batch (n : Nat) : Finite (Batch n) := by
  refine Finite.of_injective (β := Fin n → Bool) (fun qs => fun i => decide (i ∈ qs.val)) ?_
  intro u v h
  apply Subtype.ext
  have hm : ∀ i, i ∈ u.val ↔ i ∈ v.val := fun i => by simpa using congrFun h i
  have hp : u.val.Perm v.val :=
    (List.perm_ext_iff_of_nodup (u.2.imp ne_of_lt) (v.2.imp ne_of_lt)).mpr hm
  exact List.Perm.eq_of_pairwise (le := (· < ·))
    (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _)) u.2 v.2 hp

/-! ## Hash agreement for the tree -/

section TreeCongr

variable {γ β : Type}

theorem hashBlocks_congr (L L' : Level γ) (sep : Nat → Nat → Sep)
    (h : ∀ i k cs, L.hash (sep i k) cs = L'.hash (sep i k) cs) :
    ∀ i bs, hashBlocks L sep i bs = hashBlocks L' sep i bs
  | _, [] => rfl
  | i, b :: bs => by simp only [hashBlocks, h, hashBlocks_congr L L' sep h (i + 1) bs]

theorem openBlocks_congr (L L' : Level γ) (sep : Nat → Nat → Sep)
    (h : ∀ i k cs, L.hash (sep i k) cs = L'.hash (sep i k) cs) :
    ∀ i bs, openBlocks L sep i bs = openBlocks L' sep i bs
  | _, [] => rfl
  | i, b :: bs => by simp only [openBlocks, h, openBlocks_congr L L' sep h (i + 1) bs]

/-- Two plans that agree on numbers, carries and arities, and whose hashers
agree at every separator of their level. -/
def PlanAgree (c : Config γ) (n : Nat) (e e' : Nat × Level γ × Bool) : Prop :=
  e.1 = e'.1 ∧ e.2.2 = e'.2.2 ∧ e.2.1.arity = e'.2.1.arity ∧
    ∀ i k cs, e.2.1.hash (c.sep n e.1 i k) cs = e'.2.1.hash (c.sep n e.1 i k) cs

theorem commitUp_congr (c c' : Config γ) (hs : c.sep = c'.sep) (n : Nat) (f₁ f₂ : β → Nat × Level γ × Bool) :
    ∀ (base : List β), (∀ e ∈ base, PlanAgree c n (f₁ e) (f₂ e)) →
      ∀ xs, commitUp c n (base.map f₁) xs = commitUp c' n (base.map f₂) xs := by
  intro base
  induction base with
  | nil => intro _ xs; rfl
  | cons e base ih =>
    intro h xs
    obtain ⟨h1, h2, h3, h4⟩ := h e (by simp)
    simp only [List.map_cons]
    rcases hf₁ : f₁ e with ⟨j, L, b⟩
    rcases hf₂ : f₂ e with ⟨j', L', b'⟩
    rw [hf₁, hf₂] at h1 h2 h3
    rw [hf₁, hf₂] at h4
    simp only at h1 h2 h3 h4
    subst h1 h2
    simp only [commitUp]
    rw [ih (fun e' he' => h e' (by simp [he'])), ← hs]
    simp only [stepCommit, h3, hashBlocks_congr L L' (c.sep n j) h4]

theorem openUp_congr (c c' : Config γ) (hs : c.sep = c'.sep) (n : Nat) (f₁ f₂ : β → Nat × Level γ × Bool) :
    ∀ (base : List β), (∀ e ∈ base, PlanAgree c n (f₁ e) (f₂ e)) →
      ∀ ps, openUp c n (base.map f₁) ps = openUp c' n (base.map f₂) ps := by
  intro base
  induction base with
  | nil => intro _ ps; rfl
  | cons e base ih =>
    intro h ps
    obtain ⟨h1, h2, h3, h4⟩ := h e (by simp)
    simp only [List.map_cons]
    rcases hf₁ : f₁ e with ⟨j, L, b⟩
    rcases hf₂ : f₂ e with ⟨j', L', b'⟩
    rw [hf₁, hf₂] at h1 h2 h3
    rw [hf₁, hf₂] at h4
    simp only at h1 h2 h3 h4
    subst h1 h2
    simp only [openUp]
    rw [← hs]
    have hst : stepOpen L (c.sep n j) b ps = stepOpen L' (c.sep n j) b ps := by
      simp only [stepOpen, h3, openBlocks_congr L L' (c.sep n j) h4]
    rw [hst, ih (fun e' he' => h e' (by simp [he']))]

theorem rom_plan {κ : Nat} (rc : RomConfig κ) (H : List UInt8 → Digest κ) (cs : List Bool) :
    (rc.at H).plan cs = (((List.range rc.arities.length).zip (rc.arities.zip cs)).reverse).map
      fun e => (e.1, romLevel rc.enc rc.width H e.2.1, e.2.2) := by
  simp only [Config.plan, Config.depth, RomConfig.at, List.length_map, List.map_reverse]
  congr 1
  rw [List.zip_map_left, List.zip_map_right]
  rfl

/-- The commitment and every opening only use the level hashers at separators
of the internal levels. -/
theorem rom_congr {κ : Nat} (rc : RomConfig κ) (H H' : List UInt8 → Digest κ)
    (h : ∀ s : Sep, s.level < rc.arities.length → ∀ bs, H (s.bytes ++ bs) = H' (s.bytes ++ bs))
    (xs : List (Digest κ)) :
    commit (rc.at H) xs = commit (rc.at H') xs ∧ ∀ qs, openProof (rc.at H) xs qs = openProof (rc.at H') xs qs := by
  have hagree : ∀ e ∈ ((List.range rc.arities.length).zip (rc.arities.zip (rc.carry xs.length))).reverse,
      PlanAgree (rc.at H) xs.length (e.1, romLevel rc.enc rc.width H e.2.1, e.2.2)
        (e.1, romLevel rc.enc rc.width H' e.2.1, e.2.2) := by
    intro e he
    refine ⟨rfl, rfl, rfl, fun i k cs => ?_⟩
    have hlt : e.1 < rc.arities.length := by
      have := List.of_mem_zip (List.mem_reverse.mp he)
      simpa using this.1
    simp only [romLevel, List.append_assoc]
    exact h _ hlt _
  have hs : (rc.at H).sep = (rc.at H').sep := rfl
  refine ⟨?_, fun qs => ?_⟩
  · simp only [commit]
    rw [show (rc.at H).carry = rc.carry from rfl, show (rc.at H').carry = rc.carry from rfl,
      rom_plan, rom_plan, commitUp_congr (rc.at H) (rc.at H') hs _ _ _ _ hagree]
  · simp only [openProof]
    rw [show (rc.at H).carry = rc.carry from rfl, show (rc.at H').carry = rc.carry from rfl,
      rom_plan, rom_plan, openUp_congr (rc.at H) (rc.at H') hs _ _ _ _ hagree]

end TreeCongr

/-! ## Separator bytes -/

theorem sep_bytes_parts {s t : Sep} (h : s.bytes = t.bytes) :
    le 2 s.level = le 2 t.level ∧ le 8 s.index = le 8 t.index := by
  obtain ⟨pid, sid, n, j, i, k⟩ := s
  obtain ⟨pid', sid', n', j', i', k'⟩ := t
  simp only [Sep.bytes, List.append_assoc] at h
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨h4, h⟩ := List.append_inj h (by simp)
  obtain ⟨h5, _⟩ := List.append_inj h (by simp)
  exact ⟨h4, h5⟩

theorem sep_prefix {s t : Sep} {a b : List UInt8} (h : s.bytes ++ a = t.bytes ++ b) : s.bytes = t.bytes :=
  (List.append_inj h (by simp)).1

/-! ## The based construction: relabelling leaves -/

section Based

variable {κ m s : Nat} (rc : RomConfig κ) (n : Nat) (sb : List.Vector Bool s → List UInt8)
  (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ)

/-- The public key of the based instance. -/
abbrev BK : BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s) :=
  ⟨rc.at H₀, romLeaf (m := m) H₀ sb, n, fixed⟩

/-- The oracle input of leaf `i` with salt `r` and symbol `x`. -/
def leafPt (i : Nat) (r : List.Vector Bool s) (x : Vector UInt8 m) : List UInt8 :=
  (Sep.mk rc.pid rc.sid n rc.arities.length i 1).bytes ++ sb r ++ x.toList

variable {rc n sb fixed H₀}

/-- The honest view as a function of the oracle. -/
theorem view_eq {vm : VerifierModel (basedInstance (BK (m := m) rc n sb fixed H₀)) (byteOracle κ)}
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList) (H : (byteOracle κ).Domain → (byteOracle κ).Range)
    (msg : Message (basedInstance (BK (m := m) rc n sb fixed H₀)))
    (c : HidingVectorCommitment.Randomness (basedInstance (BK (m := m) rc n sb fixed H₀)).ck)
    (qs : Batch (basedInstance (BK (m := m) rc n sb fixed H₀)).length) :
    evalAt H (pm.honest msg c qs) =
      ((commitBased (rc.at H) (romLeaf H sb) msg.toList c.toList).1,
        openBased (rc.at H) (romLeaf H sb) msg.toList c.toList
          (indices (basedInstance (BK (m := m) rc n sb fixed H₀)) qs)) := by
  rw [pm.faithful]
  change ((commitBased (pm.ckAt H).cfg (pm.ckAt H).leaf msg.toList (pm.coinsAt H c).toList).1,
    openBased (pm.ckAt H).cfg (pm.ckAt H).leaf msg.toList
      (commitBased (pm.ckAt H).cfg (pm.ckAt H).leaf msg.toList (pm.coinsAt H c).toList).2.1
      (indices (basedInstance (BK (m := m) rc n sb fixed H₀)) qs)) = _
  rw [hcoins, hck]
  rfl

theorem leafDigests_relabel (H : List UInt8 → Digest κ) (τ : List UInt8 → List UInt8)
    (l₁ l₂ : List (Vector UInt8 m)) (cs : List (List.Vector Bool s)) (hl : l₁.length = l₂.length)
    (h : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length) (h3 : i < cs.length),
      τ (leafPt rc n sb i cs[i] l₁[i]) = leafPt rc n sb i cs[i] l₂[i]) :
    leafDigests (rc.at (H ∘ τ)) (romLeaf (H ∘ τ) sb) n l₁ cs =
      leafDigests (rc.at H) (romLeaf H sb) n l₂ cs := by
  unfold leafDigests
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_map, List.length_zipIdx, List.length_zip] at h1
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, romLeaf, Function.comp,
    Config.sep, Config.depth, RomConfig.at, List.length_map, Nat.zero_add]
  rw [show ∀ x : Vector UInt8 m, ∀ r, (Sep.mk rc.pid rc.sid n rc.arities.length i 1).bytes ++ sb r ++ x.toList
    = leafPt rc n sb i r x from fun _ _ => rfl]
  rw [h i (by omega) (by omega) (by omega)]
  rfl

/-- **Relabelling.** If `τ` sends the leaf inputs of `msg₁` to those of `msg₂`
(same salts) and fixes every internal-vertex input, then the honest view of
`msg₁` under `H ∘ τ` is the honest view of `msg₂` under `H`. -/
theorem view_relabel {vm : VerifierModel (basedInstance (BK (m := m) rc n sb fixed H₀)) (byteOracle κ)}
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList) (H : (byteOracle κ).Domain → (byteOracle κ).Range)
    (τ : List UInt8 → List UInt8)
    (msg₁ msg₂ : Message (basedInstance (BK (m := m) rc n sb fixed H₀)))
    (c : HidingVectorCommitment.Randomness (basedInstance (BK (m := m) rc n sb fixed H₀)).ck)
    (h_leaf : ∀ i (h1 : i < msg₁.toList.length) (h2 : i < msg₂.toList.length)
      (h3 : i < (c.toList : List (List.Vector Bool s)).length),
      τ (leafPt rc n sb i c.toList[i] msg₁.toList[i]) = leafPt rc n sb i c.toList[i] msg₂.toList[i])
    (h_int : ∀ t : Sep, t.level < rc.arities.length → ∀ bs, τ (t.bytes ++ bs) = t.bytes ++ bs)
    (qs : Batch (basedInstance (BK (m := m) rc n sb fixed H₀)).length) :
    evalAt (H ∘ τ) (pm.honest msg₁ c qs) = evalAt H (pm.honest msg₂ c qs) := by
  rw [view_eq pm hck hcoins, view_eq pm hck hcoins]
  have hl₁ : msg₁.toList.length = n := Vector.length_toList
  have hl₂ : msg₂.toList.length = n := Vector.length_toList
  have hleaf := leafDigests_relabel (rc := rc) (n := n) (sb := sb) H τ msg₁.toList msg₂.toList c.toList
    (hl₁.trans hl₂.symm) h_leaf
  have hcong := rom_congr rc (H ∘ τ) H (fun t ht bs => by
    show H (τ _) = _; rw [h_int t ht bs])
  simp only [commitBased, openBased, hl₁, hl₂]
  erw [hleaf, (hcong _).1, (hcong _).2]

theorem leafDigests_gen (H₁ H₂ : List UInt8 → Digest κ)
    (l₁ l₂ : List (Vector UInt8 m)) (cs₁ cs₂ : List (List.Vector Bool s)) (hl : l₁.length = l₂.length)
    (hc : cs₁.length = cs₂.length)
    (h : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length) (h3 : i < cs₁.length) (h4 : i < cs₂.length),
      H₁ (leafPt rc n sb i cs₁[i] l₁[i]) = H₂ (leafPt rc n sb i cs₂[i] l₂[i])) :
    leafDigests (rc.at H₁) (romLeaf H₁ sb) n l₁ cs₁ =
      leafDigests (rc.at H₂) (romLeaf H₂ sb) n l₂ cs₂ := by
  unfold leafDigests
  apply List.ext_getElem (by simp [hl, hc])
  intro i h1 h2
  simp only [List.length_map, List.length_zipIdx, List.length_zip] at h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, romLeaf,
    Config.sep, Config.depth, RomConfig.at, List.length_map, Nat.zero_add]
  rw [show ∀ x : Vector UInt8 m, ∀ r, (Sep.mk rc.pid rc.sid n rc.arities.length i 1).bytes ++ sb r ++ x.toList
    = leafPt rc n sb i r x from fun _ _ => rfl]
  exact h i (by omega) (by omega) (by omega) (by omega)

/-- **General relabelling.** Two honest views agree when the two oracles agree
on internal-vertex inputs, map leaf inputs to leaf inputs pointwise, and the
salts agree at the opened positions. -/
theorem view_gen {vm : VerifierModel (basedInstance (BK (m := m) rc n sb fixed H₀)) (byteOracle κ)}
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (H₁ H₂ : (byteOracle κ).Domain → (byteOracle κ).Range)
    (msg₁ msg₂ : Message (basedInstance (BK (m := m) rc n sb fixed H₀)))
    (c₁ c₂ : HidingVectorCommitment.Randomness (basedInstance (BK (m := m) rc n sb fixed H₀)).ck)
    (qs : Batch (basedInstance (BK (m := m) rc n sb fixed H₀)).length)
    (h_leaf : ∀ i (h1 : i < msg₁.toList.length) (h2 : i < msg₂.toList.length)
      (h3 : i < (c₁.toList : List (List.Vector Bool s)).length)
      (h4 : i < (c₂.toList : List (List.Vector Bool s)).length),
      H₁ (leafPt rc n sb i c₁.toList[i] msg₁.toList[i]) = H₂ (leafPt rc n sb i c₂.toList[i] msg₂.toList[i]))
    (h_int : ∀ t : Sep, t.level < rc.arities.length → ∀ bs, H₁ (t.bytes ++ bs) = H₂ (t.bytes ++ bs))
    (h_salt : ∀ j ∈ qs.val,
      (c₁.toList : List (List.Vector Bool s))[j.val]? = (c₂.toList : List (List.Vector Bool s))[j.val]?) :
    evalAt H₁ (pm.honest msg₁ c₁ qs) = evalAt H₂ (pm.honest msg₂ c₂ qs) := by
  rw [view_eq pm hck hcoins, view_eq pm hck hcoins]
  have hl₁ : msg₁.toList.length = n := Vector.length_toList
  have hl₂ : msg₂.toList.length = n := Vector.length_toList
  have hc₁ : (c₁.toList : List (List.Vector Bool s)).length = n := Vector.length_toList
  have hc₂ : (c₂.toList : List (List.Vector Bool s)).length = n := Vector.length_toList
  have hleaf := leafDigests_gen (rc := rc) (n := n) (sb := sb) H₁ H₂ msg₁.toList msg₂.toList
    c₁.toList c₂.toList (hl₁.trans hl₂.symm) (hc₁.trans hc₂.symm) h_leaf
  have hcong := rom_congr rc H₁ H₂ h_int
  have hval : ArkMc.values (c₁.toList : List (List.Vector Bool s))
      (indices (basedInstance (BK (m := m) rc n sb fixed H₀)) qs) =
      ArkMc.values (c₂.toList : List (List.Vector Bool s))
      (indices (basedInstance (BK (m := m) rc n sb fixed H₀)) qs) := by
    unfold ArkMc.values indices
    erw [List.filterMap_map, List.filterMap_map]
    exact List.filterMap_congr fun j hj => h_salt j hj
  simp only [commitBased, openBased, hl₁, hl₂]
  erw [hleaf, (hcong _).1, (hcong _).2, hval]

end Based

/-! ## The counterexample -/

/-- Query a list of points, in order. -/
def queryList : List σ.Domain → AdaptiveComp σ (List σ.Range)
  | [] => AdaptiveComp.ret []
  | d :: ds => AdaptiveComp.call d fun h => (queryList ds).bind fun hs => AdaptiveComp.ret (h :: hs)

theorem evalAt_queryList (H : σ.Domain → σ.Range) :
    ∀ ds : List σ.Domain, evalAt H (queryList ds) = ds.map H
  | [] => rfl
  | d :: ds => by
    change evalAt H ((queryList ds).bind fun hs => AdaptiveComp.ret (H d :: hs)) = _
    rw [show ((queryList ds).bind fun hs => AdaptiveComp.ret (H d :: hs)) =
      (queryList ds >>= fun hs => AdaptiveComp.ret (H d :: hs)) from rfl, evalAt_bind,
      evalAt_queryList H ds]
    rfl

theorem evalAt_bind' {β γ : Type} (H : σ.Domain → σ.Range) (c : AdaptiveComp σ β)
    (f : β → AdaptiveComp σ γ) : evalAt H (c.bind f) = evalAt H (f (evalAt H c)) :=
  evalAt_bind H c f

theorem simulateQ_call_call (P : σ.Domain) (f : σ.Range → σ.Range → Bool) :
    AdaptiveComp.simulateQ (AdaptiveComp.call P fun h => AdaptiveComp.call P fun h' =>
      AdaptiveComp.ret (f h h')) = (uniformAnswer σ.Range).map fun h => f h h := by
  unfold AdaptiveComp.simulateQ
  rw [AdaptiveComp.run, QueryLog.lookup_empty]
  simp only [PMF.map_bind]
  rw [PMF.map]
  congr 1; funext h
  rw [AdaptiveComp.run, lookup_append, ite_eq_left rfl]
  simp [AdaptiveComp.run_ret, PMF.pure_map]

namespace Counter

/-- Bits as bytes, one byte per bit. -/
def bitBytes {k : Nat} (v : List.Vector Bool k) : List UInt8 := v.toList.map fun b => if b then 1 else 0

theorem bitBytes_length {k : Nat} (v : List.Vector Bool k) : (bitBytes v).length = k := by
  simp [bitBytes]

theorem bitBytes_injective {k : Nat} : Function.Injective (bitBytes (k := k)) := by
  intro u v h
  apply List.Vector.toList_injective
  refine (List.map_injective_iff.mpr ?_) h
  intro a b hab; cases a <;> cases b <;> simp_all

def zeroId : Id := Vector.replicate 32 0

/-- One leaf, no internal level (the leaf digest is the cap), `κ = 8`. -/
def rEx : RomConfig 8 where
  pid := zeroId
  sid := zeroId
  arities := []
  capWidth := 1
  carry := fun _ => []
  enc := bitBytes
  width := 8
  enc_length := bitBytes_length
  enc_injective := bitBytes_injective

abbrev Salt := List.Vector Bool 2
abbrev Sym := Vector UInt8 1

def fixedEx : Salt := List.Vector.replicate 2 false
def H₀ : List UInt8 → Digest 8 := fun _ => List.Vector.replicate 8 false

abbrev keyAt (H : List UInt8 → Digest 8) : BasedKey (Digest 8) Sym Salt :=
  ⟨rEx.at H, romLeaf H bitBytes, 1, fixedEx⟩

abbrev IEx := basedInstance (keyAt H₀)

theorem at_eq (H H' : List UInt8 → Digest 8) : rEx.at H = rEx.at H' := rfl

/-- The leaf input of position `i`. -/
def leafIn (i : Nat) (x : Sym) (r : Salt) : List UInt8 :=
  ((rEx.at H₀).sep 1 0 i 1).bytes ++ bitBytes r ++ x.toList

noncomputable def vmEx : VerifierModel IEx (byteOracle 8) where
  vkAt H := keyAt H
  reference := H₀
  reference_eq := rfl
  verify cm claim :=
    (queryList (((indices IEx claim.qs).zip (claim.answers.toList.zip claim.proof.1)).map
      fun p => leafIn p.1 p.2.1 p.2.2)).bind fun hs =>
      AdaptiveComp.ret (if (indices IEx claim.qs).isEmpty then claim.answers.toList.isEmpty else
        (claim.answers.toList.length == (indices IEx claim.qs).length &&
          claim.proof.1.length == (indices IEx claim.qs).length &&
          verify (rEx.at H₀) cm 1 (indices IEx claim.qs) hs claim.proof.2))
  faithful H cm claim := by
    rw [evalAt_bind', evalAt_queryList]
    change _ = checkBased (keyAt H) cm _ _ _
    simp only [checkBased, verifyBased, queriedLeaves, evalAt]
    rw [at_eq H₀ H]
    erw [List.map_map]
    rfl

theorem toList_one {β : Type} (v : Vector β 1) : v.toList = [v[0]] := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [a], _ => rfl

def coinsV (c : HidingVectorCommitment.Randomness IEx.ck) : Vector Salt 1 := c

noncomputable def pmEx : ProverModel IEx vmEx where
  ckAt H := keyAt H
  reference_eq := rfl
  coinsAt _ c := c
  coins_reference _ := rfl
  honestCoins := (uniformAnswer Salt).map fun r => #v[r]
  honest msg coins qs := AdaptiveComp.call (leafIn 0 msg[0] (coinsV coins)[0]) fun h =>
    AdaptiveComp.ret ([h], (ArkMc.values (coinsV coins).toList (indices IEx qs), []))
  faithful H msg coins qs := by
    change _ = ((commitBased (rEx.at H) (romLeaf H bitBytes) msg.toList (coinsV coins).toList).1,
      openBased (rEx.at H) (romLeaf H bitBytes) msg.toList (coinsV coins).toList (indices IEx qs))
    obtain ⟨⟨lm⟩, hlm⟩ := msg
    obtain ⟨⟨lc⟩, hlc⟩ := coins
    obtain ⟨x, rfl⟩ : ∃ x, lm = [x] := List.length_eq_one_iff.mp hlm
    obtain ⟨r, rfl⟩ : ∃ r, lc = [r] := List.length_eq_one_iff.mp hlc
    simp [coinsV, evalAt, commitBased, openBased, commit, commitUp, openProof, openUp, leafDigests, Config.plan,
      Config.depth, RomConfig.at, rEx, romLeaf, leafIn, Config.sep]
    rfl

theorem honestCoins_apply (a : HidingVectorCommitment.Randomness IEx.ck) :
    pmEx.honestCoins a = (Fintype.card Salt : ℝ≥0∞)⁻¹ := by
  change ((uniformAnswer Salt).map fun r => (#v[r] : Vector Salt 1)) (coinsV a) = _
  rw [PMF.map_apply, tsum_eq_single (coinsV a)[0]]
  · have : coinsV a = #v[(coinsV a)[0]] := by
      obtain ⟨⟨l⟩, hl⟩ := coinsV a
      obtain ⟨x, rfl⟩ : ∃ x, l = [x] := List.length_eq_one_iff.mp hl
      rfl
    rw [ite_eq_left this, uniformAnswer_apply]
  · intro r hr
    rw [ite_eq_right]
    rintro h
    apply hr
    rw [h]; rfl

theorem huniformEx : ∀ a b, pmEx.honestCoins a = pmEx.honestCoins b := fun a b => by
  rw [honestCoins_apply, honestCoins_apply]

/-- The observer: recompute the opened leaf from the revealed salt and compare
with the cap (the leaf part of verification; one oracle call). -/
def obs (x : Sym) (v : View (BasedScheme (keyAt H₀))) : AdaptiveComp (byteOracle 8) Bool :=
  AdaptiveComp.call (leafIn 0 x (v.2.1.headD fixedEx)) fun (h : Digest 8) =>
    AdaptiveComp.ret (decide (v.1.head? = some h))

theorem within_obs (x : Sym) (v : View (BasedScheme (keyAt H₀))) : Within 1 (obs x v) :=
  fun _ => trivial

def qs0 : Batch IEx.length := ⟨[⟨0, show 0 < 1 from Nat.one_pos⟩], List.pairwise_singleton _ _⟩

def msgOf (x : Sym) : Message IEx := #v[x]

/-- The honest commitment and opening always pass the observer. -/
theorem real_eq_one (x : Sym) :
    (pmEx.honestCoins.bind fun c =>
      AdaptiveComp.simulateQ ((pmEx.honest (msgOf x) c qs0).bind (obs x))) true = 1 := by
  have : ∀ c, AdaptiveComp.simulateQ ((pmEx.honest (msgOf x) c qs0).bind (obs x)) = PMF.pure true := by
    intro c
    have e : (pmEx.honest (msgOf x) c qs0).bind (obs x) =
        AdaptiveComp.call (leafIn 0 x (coinsV c)[0]) fun (h : Digest 8) =>
          AdaptiveComp.call (leafIn 0 x (coinsV c)[0]) fun (h' : Digest 8) =>
            AdaptiveComp.ret (decide (some h = some h')) := by
      obtain ⟨⟨lc⟩, hlc⟩ := c
      obtain ⟨r, rfl⟩ : ∃ r, lc = [r] := List.length_eq_one_iff.mp hlc
      rfl
    rw [e]
    refine (simulateQ_call_call (σ := byteOracle 8) _ (fun (h h' : Digest 8) => decide (some h = some h'))).trans ?_
    simp only [decide_true]
    exact PMF.map_const _ _
  simp only [this, PMF.bind_const, PMF.pure_apply, ite_true]

theorem card_salt : Fintype.card Salt = 4 := by simp [card_vector]
theorem card_range : Fintype.card (byteOracle 8).Range = 256 := by
  change Fintype.card (List.Vector Bool 8) = 256
  simp [card_vector]

def x₀ : Sym := #v[0]
def x₁ : Sym := #v[1]

theorem leafIn_ne (r r' : Salt) : leafIn 0 x₀ r ≠ leafIn 0 x₁ r' := by
  intro h
  have := (List.append_inj' h (by simp [x₀, x₁])).2
  simp [x₀, x₁] at this

theorem leafIn_injective (x : Sym) : Function.Injective (leafIn 0 x) := by
  intro r r' h
  have h1 := (List.append_inj' h rfl).1
  exact bitBytes_injective (List.append_cancel_left h1)

/-- **The counterexample.** For one leaf, no internal level, `s = 2`, `κ = 8`,
`q = 1`, no simulator achieves the claimed equivocation error
`n·q/2^s + V·q/2^κ = 1/4 + 1/256`. -/
theorem not_equivocation :
    ¬ Equivocation pmEx 1 (((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 +
      ((rEx.at H₀).vertexCount 1 * (1 : Nat) : ℝ≥0∞) / 2 ^ 8) := by
  rintro ⟨S, sc, so, h⟩
  have hV : (rEx.at H₀).vertexCount 1 = 0 := by
    simp [Config.vertexCount, Config.plan, Config.depth, RomConfig.at, rEx]
  rw [hV] at h
  have h0 := h (msgOf x₀) qs0 (obs x₀) (within_obs x₀)
  have h1 := h (msgOf x₁) qs0 (obs x₁) (within_obs x₁)
  dsimp only at h0 h1
  rw [real_eq_one] at h0 h1
  obtain ⟨h0, -⟩ := h0
  obtain ⟨h1, -⟩ := h1
  set ds : List (List UInt8) :=
    (Finset.univ.toList.map (leafIn 0 x₀)) ++ (Finset.univ.toList.map (leafIn 0 x₁))
  have hnd : ds.Nodup := by
    refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map (leafIn_injective _),
      (Finset.nodup_toList _).map (leafIn_injective _), ?_⟩
    intro a ha b hb
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r', -, rfl⟩ := List.mem_map.mp hb
    exact leafIn_ne r r'
  have hsum := fun prog => two_openings_le (σ := byteOracle 8) (leafIn 0 x₀) (leafIn 0 x₁) ds hnd
    (fun r => List.mem_append_left _ (List.mem_map.mpr ⟨r, by simp, rfl⟩))
    (fun r => List.mem_append_right _ (List.mem_map.mpr ⟨r, by simp, rfl⟩))
    leafIn_ne (fun (cap : List (Digest 8)) (h : Digest 8) => decide (cap.head? = some h))
    (fun c a b ha hb => by simp at ha hb; exact Option.some.inj (ha.symm.trans hb)) (fun pf : Proof (BasedScheme (keyAt H₀)) => pf.1.headD fixedEx) prog
    (fun st => so st qs0 (VCContract.values (msgOf x₀) qs0)) (fun st => so st qs0 (VCContract.values (msgOf x₁) qs0))
  rw [card_salt, card_range] at hsum
  have htot : (sc.bind fun prog => AdaptiveComp.simulateQ
        ((prog.bind fun p => (so p.2 qs0 (VCContract.values (msgOf x₀) qs0)).bind fun pf =>
          AdaptiveComp.ret (p.1, pf)).bind (obs x₀))) true +
      (sc.bind fun prog => AdaptiveComp.simulateQ
        ((prog.bind fun p => (so p.2 qs0 (VCContract.values (msgOf x₁) qs0)).bind fun pf =>
          AdaptiveComp.ret (p.1, pf)).bind (obs x₁))) true ≤
      1 + ((4 : Nat) : ℝ≥0∞) ^ 2 * ((256 : Nat) : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
    calc _ ≤ ∑' prog, sc prog * (1 + ((4 : Nat) : ℝ≥0∞) ^ 2 * ((256 : Nat) : ℝ≥0∞)⁻¹) :=
          ENNReal.tsum_le_tsum fun prog => by
            rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ zero_le; exact hsum prog
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h2 := add_le_add h0 h1
  rw [add_add_add_comm] at h2
  have h3 := h2.trans (add_le_add htot le_rfl)
  have e : (1 + ((4 : Nat) : ℝ≥0∞) ^ 2 * ((256 : Nat) : ℝ≥0∞)⁻¹ +
      ((((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 + ((0 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 8) +
       (((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 + ((0 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 8))) =
      ((1 + 4^2 * 256⁻¹ + 2 * (1/2^2) : NNReal) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_div (by norm_num), ENNReal.coe_inv (by norm_num)]
    norm_num
    ring
  rw [e, show (1 : ℝ≥0∞) + 1 = ((2:NNReal):ℝ≥0∞) by norm_num, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at h3
  norm_num at h3

end Counter

/-- **`equivocation_rom` is false**, even with the extra hypotheses `hcoins`
and `hfit` of `privacy_rom'`: its statement, universally quantified, fails at
the instance of `Counter` (`κ = 8`, `m = 1`, `s = 2`, `n = 1`, no internal
level, `q = 1`). -/
theorem equivocation_rom_false :
    ¬ (∀ (κ m s : Nat) (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
      (_hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ)
      (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
        BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (byteOracle κ))
      (_hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
      (pm : ProverModel _ vm) (_hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
      (_hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
      (_hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
      (_huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat),
      Equivocation pm q ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ)) :=
  fun h => Counter.not_equivocation (h 8 1 2 Counter.rEx 1 Counter.bitBytes Counter.bitBytes_injective
    Counter.fixedEx Counter.H₀ Counter.vmEx (fun _ => rfl) Counter.pmEx (fun _ => rfl) (fun _ _ => rfl)
    ⟨by norm_num, by norm_num [Counter.rEx]⟩ Counter.huniformEx 1)


/-! ## Eager evaluation of an honest program followed by an observer -/

/-- Lazy sampling = eager sampling of a table covering the honest program: the
honest program followed by an observer is the observer run, from a pre-sampled
table `T` on `D`, on the view `evalAt (tableFn T) hp`. -/
theorem eager {β γ : Type} (hp : AdaptiveComp σ β) (obs : β → AdaptiveComp σ γ) (D : List σ.Domain)
    (hnd : D.Nodup) (hD : ∀ x ∈ points hp, x ∈ D) :
    AdaptiveComp.simulateQ (hp.bind obs) =
      (presample D []).bind fun T => AdaptiveComp.simulateQFrom (obs (evalAt (tableFn T) hp)) T := by
  classical
  set X := hp.bind obs
  set Dx := (points X).toList.filter fun x => x ∉ D
  have hDx : Dx.Nodup := (Finset.nodup_toList _).filter _
  have hdisj : ∀ x ∈ Dx, x ∉ D := fun x hx => by simpa using (List.mem_filter.mp hx).2
  have hfull : (D ++ Dx).Nodup :=
    List.nodup_append.mpr ⟨hnd, hDx, fun a ha b hb e => hdisj b hb (e ▸ ha)⟩
  have hXD : ∀ x ∈ points X, x ∈ D ++ Dx := by
    intro x hx
    by_cases h : x ∈ D
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨Finset.mem_toList.mpr hx, by simpa using h⟩)
  unfold AdaptiveComp.simulateQ AdaptiveComp.simulateQFrom
  rw [show (QueryLog.empty : QueryLog σ) = [] from rfl, presample_run X (D ++ Dx) [] hfull (fun _ _ => rfl), presample_append_list, PMF.bind_bind]
  refine bind_congr_support _ _ _ fun T hT => ?_
  have hTD : ∀ x ∉ D, T.lookup x = none := fun x hx =>
    (presample_lookup_not_mem D [] T hT x hx).trans rfl
  rw [presample_run (obs (evalAt (tableFn T) hp)) Dx T hDx (fun d hd => hTD d (hdisj d hd))]
  refine bind_congr_support _ _ _ fun T₂ hT₂ => ?_
  have hsome : ∀ x ∈ D ++ Dx, (T₂.lookup x).isSome := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · by_cases hx' : x ∈ Dx
      · obtain ⟨v, hv⟩ := presample_lookup_mem Dx T T₂ hT₂ x hx'; simp [hv]
      · rw [presample_lookup_not_mem Dx T T₂ hT₂ x hx']
        obtain ⟨v, hv⟩ := presample_lookup_mem D [] T hT x h; simp [hv]
    · obtain ⟨v, hv⟩ := presample_lookup_mem Dx T T₂ hT₂ x h; simp [hv]
  have hagree : evalAt (tableFn T) hp = evalAt (tableFn T₂) hp := by
    refine evalAt_congr hp _ _ fun x hx => ?_
    have hx' : x ∉ Dx := fun h => hdisj x h (hD x hx)
    simp [tableFn, presample_lookup_not_mem Dx T T₂ hT₂ x hx']
  rw [run_full X T₂ fun x hx => hsome x (hXD x hx), hagree,
    run_full _ T₂ fun x hx => hsome x (hXD x (points_bind hp obs _ hx))]
  rw [show X = hp.bind obs from rfl, evalAt_bind']

/-! ## A swap of two disjoint families of points -/

section Swap

variable {X : Type} (k : Nat) (a b : Nat → X)

/-- Exchange `a i` and `b i` for every `i < k`. -/
noncomputable def swapFn (x : X) : X := by
  classical
  exact if h : ∃ i, i < k ∧ x = a i then b h.choose
    else if h' : ∃ i, i < k ∧ x = b i then a h'.choose else x

variable {k a b}

theorem swapFn_a (hinj : ∀ i j, i < k → j < k → (a i = a j ∨ b i = b j ∨ a i = b j) → i = j)
    (i : Nat) (hi : i < k) : swapFn k a b (a i) = b i := by
  have h : ∃ j, j < k ∧ a i = a j := ⟨i, hi, rfl⟩
  unfold swapFn
  rw [dite_eq_left h]
  have := h.choose_spec
  rw [hinj _ _ this.1 hi (Or.inl this.2.symm)]

theorem swapFn_b (hinj : ∀ i j, i < k → j < k → (a i = a j ∨ b i = b j ∨ a i = b j) → i = j)
    (i : Nat) (hi : i < k) : swapFn k a b (b i) = a i := by
  unfold swapFn
  by_cases h : ∃ j, j < k ∧ b i = a j
  · rw [dite_eq_left h]
    have := h.choose_spec
    have e := hinj _ _ this.1 hi (Or.inr (Or.inr this.2.symm))
    rw [e]; rw [e] at this; exact this.2
  · rw [dite_eq_right h]
    have h' : ∃ j, j < k ∧ b i = b j := ⟨i, hi, rfl⟩
    rw [dite_eq_left h']
    have := h'.choose_spec
    rw [hinj _ _ this.1 hi (Or.inr (Or.inl this.2.symm))]

theorem swapFn_other (x : X) (h : ∀ i, i < k → x ≠ a i ∧ x ≠ b i) : swapFn k a b x = x := by
  unfold swapFn
  rw [dite_eq_right (fun ⟨i, hi, e⟩ => (h i hi).1 e), dite_eq_right (fun ⟨i, hi, e⟩ => (h i hi).2 e)]

theorem swapFn_invol (hinj : ∀ i j, i < k → j < k → (a i = a j ∨ b i = b j ∨ a i = b j) → i = j) :
    Function.Involutive (swapFn k a b) := by
  intro x
  by_cases ha : ∃ i, i < k ∧ x = a i
  · obtain ⟨i, hi, rfl⟩ := ha; rw [swapFn_a hinj i hi, swapFn_b hinj i hi]
  by_cases hb : ∃ i, i < k ∧ x = b i
  · obtain ⟨i, hi, rfl⟩ := hb; rw [swapFn_b hinj i hi, swapFn_a hinj i hi]
  have h : ∀ i, i < k → x ≠ a i ∧ x ≠ b i := fun i hi => ⟨fun e => ha ⟨i, hi, e⟩, fun e => hb ⟨i, hi, e⟩⟩
  rw [swapFn_other x h, swapFn_other x h]

end Swap

theorem leafPt_index {κ m s : Nat} (rc : RomConfig κ) (n : Nat) (sb : List.Vector Bool s → List UInt8)
    {i j : Nat} {r r' : List.Vector Bool s} {x x' : Vector UInt8 m}
    (h : leafPt rc n sb i r x = leafPt rc n sb j r' x') (hi : i < 256 ^ 8) (hj : j < 256 ^ 8) : i = j := by
  unfold leafPt at h
  simp only [List.append_assoc] at h
  exact le_inj hi hj (sep_bytes_parts (sep_prefix h)).2

theorem leafPt_ne_internal {κ m s : Nat} (rc : RomConfig κ) (n : Nat) (sb : List.Vector Bool s → List UInt8)
    (hd : rc.arities.length < 256 ^ 2) (t : Sep) (ht : t.level < rc.arities.length) (bs : List UInt8)
    (i : Nat) (r : List.Vector Bool s) (x : Vector UInt8 m) : t.bytes ++ bs ≠ leafPt rc n sb i r x := by
  intro h
  unfold leafPt at h
  simp only [List.append_assoc] at h
  have h2 : t.level = rc.arities.length := le_inj (by omega) hd (sep_bytes_parts (sep_prefix h)).1
  omega

end ArkMc.Equiv

namespace ArkMc

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

/-! ## Equivocation in the programmable random-oracle model -/

section ProgDef

variable {W : Type} [HidingVectorCommitment W]

/-- **Equivocation in the programmable random-oracle model.** As `Equivocation`,
but the simulator also *programs* the oracle: at opening time it outputs, with
the proof, a query log; the observer's oracle answers from that log and samples
fresh answers elsewhere (`simulateQFrom`). The commitment stage knows nothing of
the message or the batch; the opening stage knows the batch and the opened
values only. (The simulator samples its own oracle answers, so it needs no
oracle access of its own.) -/
def ProgEquivocation {I : Instance W} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) (q : Nat) (ε : ℝ≥0∞) : Prop :=
  ∃ (S : Type) (simCommit : PMF (Commitment W × S))
    (simOpen : S → Batch I.length → List (Alphabet W) → PMF (Proof W × QueryLog σ)),
    ∀ (msg : Message I) (qs : Batch I.length) (observe : View W → AdaptiveComp σ Bool),
      (∀ v, Within q (observe v)) →
      let real := pm.honestCoins.bind fun c =>
        AdaptiveComp.simulateQ ((pm.honest msg c qs).bind observe)
      let ideal := simCommit.bind fun p => (simOpen p.2 qs (VCContract.values msg qs)).bind fun o =>
        AdaptiveComp.simulateQFrom (observe (p.1, o.1)) o.2
      real true ≤ ideal true + ε ∧ ideal true ≤ real true + ε

end ProgDef

end ArkMc

namespace ArkMc.Equiv

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

/-! ## The programmable equivocator for the based construction -/

section Equivocator

variable {κ m s : Nat} {rc : RomConfig κ} {n : Nat} {sb : List.Vector Bool s → List UInt8}
  {fixed : List.Vector Bool s} {H₀ : List UInt8 → Digest κ}
  {vm : VerifierModel (basedInstance (BK (m := m) rc n sb fixed H₀)) (byteOracle κ)}

set_option hygiene false in
local notation "BI" => basedInstance (BK (m := m) rc n sb fixed H₀)

set_option hygiene false in
local notation "Coins" => HidingVectorCommitment.Randomness (basedInstance (BK (m := m) rc n sb fixed H₀)).ck

variable (pm : ProverModel BI vm)

theorem finite_uint8 : Finite UInt8 :=
  Finite.of_injective (fun x : UInt8 => x.toFin) fun _ _ h => UInt8.toFin_inj.mp h

omit pm in
@[instance_reducible] noncomputable def fintypeSym : Fintype (Vector UInt8 m) :=
  @Fintype.ofFinite _ (@finite_vector UInt8 finite_uint8 m)

omit pm in
@[instance_reducible] noncomputable def fintypeMsg : Fintype (Message BI) :=
  @Fintype.ofFinite _ (@finite_vector (Vector UInt8 m) (@Finite.of_fintype _ fintypeSym) n)

omit pm in
@[instance_reducible] noncomputable def fintypeCoins : Fintype Coins :=
  @Fintype.ofFinite _ (finite_vector (List.Vector Bool s) n)

@[instance_reducible] noncomputable def fintypeBatch (k : Nat) : Fintype (Batch k) := @Fintype.ofFinite _ (finite_batch k)

attribute [local instance] fintypeSym fintypeMsg fintypeCoins fintypeBatch

/-- The points the equivocator pre-samples: every point any honest run could
query, and every leaf input. -/
noncomputable def eqDset : Finset (List UInt8) :=
  (Finset.univ.biUnion fun t : Message BI × Coins × Batch n =>
      (points (pm.honest t.1 t.2.1 t.2.2) : Finset (List UInt8))) ∪
    Finset.univ.image fun t : Fin n × List.Vector Bool s × Vector UInt8 m =>
      leafPt rc n sb t.1 t.2.1 t.2.2

theorem mem_eqDset_points (msg : Message BI) (c : Coins) (qs : Batch n) (x : List UInt8)
    (hx : x ∈ points (pm.honest msg c qs)) : x ∈ eqDset pm := by
  unfold eqDset
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(msg, c, qs), Finset.mem_univ _, hx⟩)

omit pm in
theorem mem_eqDset_leaf (pm : ProverModel BI vm) (i : Nat) (hi : i < n) (r : List.Vector Bool s)
    (x : Vector UInt8 m) : leafPt rc n sb i r x ∈ eqDset pm := by
  unfold eqDset
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(⟨i, hi⟩, r, x), Finset.mem_univ _, rfl⟩)

/-- The all-zero symbol. -/
def zeroSym : Vector UInt8 m := Vector.replicate m 0

omit pm in
/-- The dummy message the equivocator commits to. -/
def msgStar : Message BI := (Vector.replicate n zeroSym : Vector (Vector UInt8 m) n)

omit pm in
/-- The dummy message with the opened positions set to the opened values. -/
def update (qs : Batch n) (vals : List (Vector UInt8 m)) : Message BI :=
  (Vector.ofFn fun i : Fin n => ((qs.val.zip vals).lookup i).getD zeroSym : Vector (Vector UInt8 m) n)

theorem lookup_zip_map {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) :
    ∀ (l : List α) (i : α), i ∈ l → (l.zip (l.map f)).lookup i = some (f i)
  | [], _, h => by simp at h
  | j :: l, i, h => by
    by_cases e : i = j
    · subst e; simp
    · have : i ∈ l := by simpa [e] using h
      have hb : (i == j) = false := by simp [e]
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, hb, lookup_zip_map f l i this]

omit pm in
theorem values_update (msg : Message BI) (qs : Batch n) :
    VCContract.values (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
      (VCContract.values msg qs)) qs = VCContract.values msg qs := by
  unfold VCContract.values
  refine List.map_congr_left fun i hi => ?_
  have hget : ∀ (f : Fin n → Vector UInt8 m) (i : Fin n), (Vector.ofFn f).get i = f i :=
    fun f i => by simp [Vector.get]; rfl
  simp only [update]
  erw [hget]
  erw [lookup_zip_map _ _ _ hi]
  rfl

omit pm in
/-- The leaf inputs of the updated message (to be relabelled). -/
def ptA (c : Coins) (qs : Batch n) (vals : List (Vector UInt8 m)) (i : Nat) : List UInt8 :=
  leafPt rc n sb i (c.toList.getD i fixed)
    ((update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs vals).toList.getD i zeroSym)

omit pm in
/-- The leaf inputs of the dummy message. -/
def ptB (c : Coins) (i : Nat) : List UInt8 :=
  leafPt rc n sb i (c.toList.getD i fixed)
    ((msgStar (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m)).toList.getD i zeroSym)

omit pm in
theorem ptAB_inj (hn : n < 256 ^ 8) (c : Coins) (qs : Batch n) (vals : List (Vector UInt8 m)) :
    ∀ i j, i < n → j < n → (ptA c qs vals i = ptA c qs vals j ∨ ptB c i = ptB c j ∨
      ptA c qs vals i = ptB c j) → i = j := by
  rintro i j hi hj (h | h | h) <;> exact leafPt_index rc n sb h (by omega) (by omega)

omit pm in
/-- The relabelling: exchange the leaf inputs of the dummy and the updated message. -/
noncomputable def sig (hn : n < 256 ^ 8) (c : Coins) (qs : Batch n) (vals : List (Vector UInt8 m)) :
    _root_.Equiv.Perm (List UInt8) :=
  Function.Involutive.toPerm _ (swapFn_invol (ptAB_inj (rc := rc) (sb := sb) (fixed := fixed)
    (H₀ := H₀) hn c qs vals))

/-- The empty batch. -/
def qsE : Batch n := ⟨[], List.Pairwise.nil⟩

/-- Commitment stage: commit honestly to the dummy message under a pre-sampled table. -/
noncomputable def simCommit : PMF (List (Digest κ) × (Coins × QueryLog (byteOracle κ))) :=
  pm.honestCoins.bind fun c => (presample (eqDset pm).toList []).map fun T =>
    ((evalAt (tableFn T) (pm.honest msgStar c qsE)).1, (c, T))

/-- Opening stage, with a post-processing `post` of the handed-out log:
relabel the opened leaves and open the updated message. -/
noncomputable def simOpenP (post : Batch n → QueryLog (byteOracle κ) → QueryLog (byteOracle κ))
    (hn : n < 256 ^ 8) (st : Coins × QueryLog (byteOracle κ)) (qs : Batch n)
    (vals : List (Vector UInt8 m)) :
    PMF ((List (List.Vector Bool s) × List (List (Digest κ))) × QueryLog (byteOracle κ)) :=
  PMF.pure ((evalAt (tableFn (rename (sig hn st.1 qs vals) st.2))
      (pm.honest (update qs vals) st.1 qs)).2, post qs (rename (sig hn st.1 qs vals) st.2))

/-- Opening stage: relabel the opened leaves and open the updated message. -/
noncomputable def simOpen (hn : n < 256 ^ 8) (st : Coins × QueryLog (byteOracle κ)) (qs : Batch n)
    (vals : List (Vector UInt8 m)) :
    PMF ((List (List.Vector Bool s) × List (List (Digest κ))) × QueryLog (byteOracle κ)) :=
  simOpenP pm (fun _ L => L) hn st qs vals

theorem tableFn_rename (τ : _root_.Equiv.Perm (List UInt8)) (hτ : τ.symm = τ)
    (T : QueryLog (byteOracle κ)) : tableFn (rename τ T) = tableFn T ∘ τ := by
  funext x
  simp only [tableFn, Function.comp]
  erw [lookup_rename (σ := byteOracle κ) τ T x, hτ]
  rfl

theorem cap_indep (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList) (H : (byteOracle κ).Domain → (byteOracle κ).Range)
    (msg : Message BI) (c : Coins) (qs qs' : Batch n) :
    (evalAt H (pm.honest msg c qs)).1 = (evalAt H (pm.honest msg c qs')).1 := by
  erw [view_eq pm hck hcoins H msg c qs, view_eq pm hck hcoins H msg c qs']

/-- **The ideal world as a pre-sampled table**, for any lookup-respecting
post-processing of the handed-out log. -/
theorem ideal_eq_table (post : Batch n → QueryLog (byteOracle κ) → QueryLog (byteOracle κ))
    (hpost : ∀ qs (L₁ L₂ : QueryLog (byteOracle κ)), L₁.lookup = L₂.lookup →
      (post qs L₁).lookup = (post qs L₂).lookup)
    (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (qs : Batch n) (obs : View (BasedScheme (BK (m := m) rc n sb fixed H₀)) →
      AdaptiveComp (byteOracle κ) Bool) :
    ((simCommit pm).bind fun p => (simOpenP pm post hfit.1 p.2 qs (VCContract.values msg qs)).bind fun o =>
        AdaptiveComp.simulateQFrom (obs (p.1, o.1)) o.2) =
      pm.honestCoins.bind fun c => (presample (eqDset pm).toList []).bind fun T =>
        AdaptiveComp.simulateQFrom
          (obs (evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs))) (post qs T) := by
  unfold simCommit
  rw [PMF.bind_bind]
  congr 1; funext c
  rw [PMF.bind_map]
  set vals := VCContract.values msg qs
  set msg' : Message BI := update qs vals
  set τ := sig (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) hfit.1 c qs vals
  set D := (eqDset pm).toList
  have hτsymm : τ.symm = τ := Function.Involutive.toPerm_symm _
  have hτapp : ∀ x, τ x = swapFn n (ptA (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) c qs vals)
      (ptB (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m) c) x := fun _ => rfl
  have hinj := ptAB_inj (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) hfit.1 c qs vals
  have hlen₁ : msg'.toList.length = n := Vector.length_toList
  have hlen₂ : (msgStar (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m)).toList.length = n :=
    Vector.length_toList
  -- the relabelled view
  have hrel : ∀ T : QueryLog (byteOracle κ),
      evalAt (tableFn T ∘ τ) (pm.honest msg' c qs) = evalAt (tableFn T) (pm.honest msgStar c qs) := by
    intro T
    refine view_relabel pm hck hcoins (tableFn T) τ msg' msgStar c ?_ ?_ qs
    · intro i h1 h2 h3
      have hi : i < n := by omega
      have e := swapFn_a hinj i hi
      have h1' : i < (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs vals).toList.length := by
        rw [Vector.length_toList]; exact hi
      simp only [ptA, ptB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1',
        List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some] at e
      rw [hτapp]; exact e
    · intro t ht bs
      rw [hτapp]
      refine swapFn_other _ fun i _ => ⟨?_, ?_⟩
      · exact leafPt_ne_internal rc n sb hfit.2 t ht bs i _ _
      · exact leafPt_ne_internal rc n sb hfit.2 t ht bs i _ _
  set F : QueryLog (byteOracle κ) → PMF Bool := fun L =>
    AdaptiveComp.simulateQFrom (obs (evalAt (tableFn L) (pm.honest msg' c qs))) (post qs L)
  have hstep : ∀ T : QueryLog (byteOracle κ),
      (simOpenP pm post hfit.1 (c, T) qs vals).bind (fun o =>
        AdaptiveComp.simulateQFrom (obs ((evalAt (tableFn T) (pm.honest msgStar c qsE)).1, o.1)) o.2) =
      F (rename τ T) := by
    intro T
    have hv : ((evalAt (tableFn T) (pm.honest msgStar c qsE)).1,
        (evalAt (tableFn (rename τ T)) (pm.honest msg' c qs)).2) =
        evalAt (tableFn (rename τ T)) (pm.honest msg' c qs) := by
      refine Prod.ext ?_ rfl
      rw [tableFn_rename τ hτsymm]
      show (evalAt (tableFn T) (pm.honest msgStar c qsE)).1 = (evalAt (tableFn T ∘ τ) (pm.honest msg' c qs)).1
      rw [hrel, cap_indep pm hck hcoins (tableFn T) msgStar c qs qsE]
      rfl
    simp only [simOpenP, PMF.pure_bind]
    exact congrArg (fun v => AdaptiveComp.simulateQFrom (obs v) (post qs (rename τ T))) hv
  have hF : LookupInv F := by
    intro L₁ L₂ h
    have : tableFn L₁ = tableFn L₂ := funext fun x => by simp only [tableFn, h]
    simp only [F, this]
    exact simulateQFrom_lookupInv _ _ _ (hpost qs L₁ L₂ h)
  have hτD : ∀ x, τ x ∈ D ↔ x ∈ D := by
    have hA : ∀ i, i < n → ptA (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) c qs vals i ∈ D :=
      fun i hi => Finset.mem_toList.mpr (mem_eqDset_leaf pm i hi _ _)
    have hB : ∀ i, i < n → ptB (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m) c i ∈ D :=
      fun i hi => Finset.mem_toList.mpr (mem_eqDset_leaf pm i hi _ _)
    intro x
    rw [hτapp]
    by_cases ha : ∃ i, i < n ∧ x = ptA (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) c qs vals i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [swapFn_a hinj i hi]; exact ⟨fun _ => hA i hi, fun _ => hB i hi⟩
    by_cases hb : ∃ i, i < n ∧ x = ptB (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m) c i
    · obtain ⟨i, hi, rfl⟩ := hb
      rw [swapFn_b hinj i hi]; exact ⟨fun _ => hB i hi, fun _ => hA i hi⟩
    rw [swapFn_other x fun i hi => ⟨fun e => ha ⟨i, hi, e⟩, fun e => hb ⟨i, hi, e⟩⟩]
  calc ((presample D []).bind fun T => (simOpenP pm post hfit.1 (c, T) qs vals).bind fun o =>
          AdaptiveComp.simulateQFrom (obs ((evalAt (tableFn T) (pm.honest msgStar c qsE)).1, o.1)) o.2)
      = (presample D []).bind fun T => F (rename τ T) := by simp only [hstep]
    _ = (presample D []).bind F :=
        presample_rename_inv τ D (Finset.nodup_toList _) hτD hF

/-- **The ideal world is the real world of the updated message.** -/
theorem ideal_eq_real (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (qs : Batch n) (obs : View (BasedScheme (BK (m := m) rc n sb fixed H₀)) →
      AdaptiveComp (byteOracle κ) Bool) :
    ((simCommit pm).bind fun p => (simOpen pm hfit.1 p.2 qs (VCContract.values msg qs)).bind fun o =>
        AdaptiveComp.simulateQFrom (obs (p.1, o.1)) o.2) =
      pm.honestCoins.bind fun c => AdaptiveComp.simulateQ
        ((pm.honest (update qs (VCContract.values msg qs)) c qs).bind obs) := by
  refine (ideal_eq_table pm (fun _ L => L) (fun _ _ _ h => h) hck hcoins hfit msg qs obs).trans ?_
  congr 1; funext c
  exact (eager _ obs _ (Finset.nodup_toList _) fun x hx =>
    Finset.mem_toList.mpr (mem_eqDset_points pm _ c qs x hx)).symm


/-- **Programmable equivocation from selective-opening privacy.** The
equivocator commits honestly to a dummy message under a pre-sampled table; at
opening it reprograms the opened leaves' oracle inputs to the requested
values. Its joint output is *exactly* the real world for the dummy message
updated at the opened positions (`ideal_eq_real`), which privacy relates to
the real world of the actual message through the privacy simulator: error `2ε`. -/
theorem progEquivocation_of_privacy (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2) {q : Nat} {ε : ℝ≥0∞}
    (hpriv : SelectiveOpeningPrivacy pm q ε) : ProgEquivocation pm q (2 * ε) := by
  obtain ⟨sim, hsim⟩ := hpriv
  refine ⟨Coins × QueryLog (byteOracle κ), simCommit pm, simOpen pm hfit.1, fun msg qs obs hw => ?_⟩
  dsimp only
  erw [ideal_eq_real pm hck hcoins hfit msg qs obs]
  have h1 := hsim msg qs obs hw
  have h2 := hsim (update qs (VCContract.values msg qs)) qs obs hw
  dsimp only at h1 h2
  erw [values_update] at h2
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  rw [two_mul, ← add_assoc, ← add_assoc]
  exact ⟨a1.trans (add_le_add b2 le_rfl), a2.trans (add_le_add b1 le_rfl)⟩

/-! ### The tight error: no detour through the privacy simulator

The equivocator `simOpen₂` hands out the relabelled table with every leaf input
of an unopened position erased. Its ideal world is then the honest world of
`msg` with those entries erased, except the ones the honest run reads
(`hidPts`): the two worlds agree until the observer queries `hidPts`. After
relabelling the unopened salts to `fixed`, the view no longer depends on them,
and the guessing bound gives `q·(#unopened)/2^s`. -/

omit pm in
/-- Every leaf input of an unopened position (any salt, any symbol). -/
def unopPts (qs : Batch n) : Set (List UInt8) :=
  {y | ∃ i, i < n ∧ i ∉ qs.val.map Fin.val ∧ ∃ (r : List.Vector Bool s) (x : Vector UInt8 m),
    y = leafPt rc n sb i r x}

/-- The unopened positions. -/
abbrev Unop (qs : Batch n) := {i : Fin n // i.val ∉ qs.val.map Fin.val}

omit pm in
/-- The leaf inputs that the honest run of `msg` queries at unopened positions. -/
def hidPts (msg : Message BI) (c : Coins) (qs : Batch n) : Set (List UInt8) :=
  {y | ∃ j : Unop qs, leafPt rc n sb j.1.val ((show Vector (List.Vector Bool s) n from c)[j.1])
    ((show Vector (Vector UInt8 m) n from msg).get j.1) = y}

omit pm in
/-- The coins with every unopened salt replaced by `fixed`. -/
def hideC (qs : Batch n) (c : Coins) : Coins :=
  (Vector.ofFn fun i : Fin n => if i.val ∈ qs.val.map Fin.val then (show Vector (List.Vector Bool s) n from c)[i]
    else fixed : Vector (List.Vector Bool s) n)

/-- Opening stage of the tight equivocator: erase the unopened leaf inputs. -/
noncomputable def simOpen₂ (hn : n < 256 ^ 8) (st : Coins × QueryLog (byteOracle κ)) (qs : Batch n)
    (vals : List (Vector UInt8 m)) :
    PMF ((List (List.Vector Bool s) × List (List (Digest κ))) × QueryLog (byteOracle κ)) :=
  simOpenP pm (fun qs L => eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L) hn st qs vals

omit pm in
theorem leafSwap_inj (hn : n < 256 ^ 8) (r₁ r₂ : Nat → List.Vector Bool s) (x₁ x₂ : Nat → Vector UInt8 m) :
    ∀ i j, i < n → j < n →
      (leafPt rc n sb i (r₁ i) (x₁ i) = leafPt rc n sb j (r₁ j) (x₁ j) ∨
        leafPt rc n sb i (r₂ i) (x₂ i) = leafPt rc n sb j (r₂ j) (x₂ j) ∨
        leafPt rc n sb i (r₁ i) (x₁ i) = leafPt rc n sb j (r₂ j) (x₂ j)) → i = j := by
  rintro i j hi hj (h | h | h) <;> exact leafPt_index rc n sb h (by omega) (by omega)

omit pm in
/-- Exchange two families of leaf inputs, position by position. -/
noncomputable def leafSwap (hn : n < 256 ^ 8) (r₁ r₂ : Nat → List.Vector Bool s)
    (x₁ x₂ : Nat → Vector UInt8 m) : _root_.Equiv.Perm (List UInt8) :=
  Function.Involutive.toPerm _ (swapFn_invol (leafSwap_inj (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂))

section LeafSwap

variable (hn : n < 256 ^ 8) (r₁ r₂ : Nat → List.Vector Bool s) (x₁ x₂ : Nat → Vector UInt8 m)

omit pm in
theorem leafSwap_symm : (leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂).symm =
    leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ :=
  Function.Involutive.toPerm_symm _

omit pm in
theorem leafSwap_a (i : Nat) (hi : i < n) :
    leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ (leafPt rc n sb i (r₁ i) (x₁ i)) =
      leafPt rc n sb i (r₂ i) (x₂ i) :=
  swapFn_a (leafSwap_inj (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂) i hi

omit pm in
theorem leafSwap_int (hd : rc.arities.length < 256 ^ 2) (t : Sep) (ht : t.level < rc.arities.length)
    (bs : List UInt8) : leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ (t.bytes ++ bs) = t.bytes ++ bs :=
  swapFn_other _ fun i _ => ⟨leafPt_ne_internal rc n sb hd t ht bs i _ _,
    leafPt_ne_internal rc n sb hd t ht bs i _ _⟩

omit pm in
theorem leafSwap_fix (qs : Batch n)
    (hopen : ∀ i, i < n → i ∈ qs.val.map Fin.val → r₁ i = r₂ i ∧ x₁ i = x₂ i)
    (x : List UInt8) (hx : x ∉ unopPts (rc := rc) (sb := sb) (m := m) qs) :
    leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ x = x := by
  have hinj := leafSwap_inj (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂
  have key : ∀ i, i < n → ∀ (r : List.Vector Bool s) (y : Vector UInt8 m), x = leafPt rc n sb i r y → i ∈ qs.val.map Fin.val := by
    intro i hi r y e
    by_contra hni
    exact hx ⟨i, hi, hni, r, y, e⟩
  show swapFn n _ _ x = x
  by_cases ha : ∃ i, i < n ∧ x = leafPt rc n sb i (r₁ i) (x₁ i)
  · obtain ⟨i, hi, rfl⟩ := ha
    rw [swapFn_a hinj i hi]
    obtain ⟨h1, h2⟩ := hopen i hi (key i hi _ _ rfl)
    rw [h1, h2]
  by_cases hb : ∃ i, i < n ∧ x = leafPt rc n sb i (r₂ i) (x₂ i)
  · obtain ⟨i, hi, rfl⟩ := hb
    rw [swapFn_b hinj i hi]
    obtain ⟨h1, h2⟩ := hopen i hi (key i hi _ _ rfl)
    rw [h1, h2]
  exact swapFn_other x fun i hi => ⟨fun e => ha ⟨i, hi, e⟩, fun e => hb ⟨i, hi, e⟩⟩

theorem leafSwap_D (x : List UInt8) :
    leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ x ∈ (eqDset pm).toList ↔ x ∈ (eqDset pm).toList := by
  have hinj := leafSwap_inj (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂
  have hL : ∀ i, i < n → ∀ (r : List.Vector Bool s) (y : Vector UInt8 m), leafPt rc n sb i r y ∈ (eqDset pm).toList :=
    fun i hi r y => Finset.mem_toList.mpr (mem_eqDset_leaf pm i hi r y)
  show swapFn n _ _ x ∈ _ ↔ _
  by_cases ha : ∃ i, i < n ∧ x = leafPt rc n sb i (r₁ i) (x₁ i)
  · obtain ⟨i, hi, rfl⟩ := ha
    rw [swapFn_a hinj i hi]; exact ⟨fun _ => hL _ hi _ _, fun _ => hL _ hi _ _⟩
  by_cases hb : ∃ i, i < n ∧ x = leafPt rc n sb i (r₂ i) (x₂ i)
  · obtain ⟨i, hi, rfl⟩ := hb
    rw [swapFn_b hinj i hi]; exact ⟨fun _ => hL _ hi _ _, fun _ => hL _ hi _ _⟩
  rw [swapFn_other x fun i hi => ⟨fun e => ha ⟨i, hi, e⟩, fun e => hb ⟨i, hi, e⟩⟩]

omit pm in
theorem eraseL_leafSwap (qs : Batch n)
    (hopen : ∀ i, i < n → i ∈ qs.val.map Fin.val → r₁ i = r₂ i ∧ x₁ i = x₂ i)
    (L : QueryLog (byteOracle κ)) :
    (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs)
      (rename (leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂) L)).lookup =
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L).lookup := by
  funext x
  erw [lookup_eraseL (σ := byteOracle κ), lookup_eraseL (σ := byteOracle κ)]
  split_ifs with hx
  · rfl
  · erw [lookup_rename (σ := byteOracle κ), leafSwap_symm, leafSwap_fix hn r₁ r₂ x₁ x₂ qs hopen x hx]

end LeafSwap

omit pm in
theorem update_getD (msg : Message BI) (qs : Batch n) (i : Nat) (hi : i < n)
    (ho : i ∈ qs.val.map Fin.val) :
    (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
      (VCContract.values msg qs)).toList.getD i zeroSym = msg.toList.getD i zeroSym := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
  have hget : ∀ (f : Fin n → Vector UInt8 m) (i : Fin n), (Vector.ofFn f).get i = f i :=
    fun f i => by simp [Vector.get]; rfl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi),
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi),
    Option.getD_some, Option.getD_some, Vector.getElem_toList, Vector.getElem_toList]
  show (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs (VCContract.values msg qs)).get j =
    (msg : Vector (Vector UInt8 m) n).get j
  simp only [update]
  erw [hget]
  erw [lookup_zip_map _ _ _ hj]
  rfl

omit pm in
theorem getD_toList {β : Type} (v : Vector β n) (d : β) (i : Nat) (h : i < v.toList.length) :
    v.toList.getD i d = v.toList[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem view_out (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (c : Coins) (qs : Batch n) (L L' : QueryLog (byteOracle κ))
    (h : ∀ x ∉ unopPts (rc := rc) (sb := sb) (m := m) qs \ hidPts msg c qs, L.lookup x = L'.lookup x) :
    evalAt (tableFn L) (pm.honest msg c qs) = evalAt (tableFn L') (pm.honest msg c qs) := by
  refine view_gen pm hck hcoins _ _ msg msg c c qs ?_ ?_ (fun _ _ => rfl)
  · intro i h1 _ h3 _
    have hi : i < n := by rw [Vector.length_toList] at h1; exact h1
    simp only [tableFn]
    rw [h]
    rintro ⟨⟨i', hi', hni, r, y, e⟩, hnh⟩
    have hii := leafPt_index rc n sb e (by omega) (by omega)
    subst hii
    refine hnh ⟨⟨⟨i, hi⟩, hni⟩, ?_⟩
    simp only [Vector.getElem_toList]
    rfl
  · intro t ht bs
    have hx : (t.bytes ++ bs) ∉ unopPts (rc := rc) (sb := sb) (m := m) qs \ hidPts msg c qs := by
      rintro ⟨⟨i', _, _, r, y, e⟩, _⟩
      exact leafPt_ne_internal rc n sb hfit.2 t ht bs i' r y e
    simp only [tableFn]
    exact congrArg (fun o => Option.getD o default) (h _ hx)

theorem ideal_tau (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (qs : Batch n) (obs : View (BasedScheme (BK (m := m) rc n sb fixed H₀)) →
      AdaptiveComp (byteOracle κ) Bool) (c : Coins) :
    ((presample (eqDset pm).toList []).bind fun T => AdaptiveComp.simulateQFrom
        (obs (evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs)))
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T)) =
      (presample (eqDset pm).toList []).bind fun T => AdaptiveComp.simulateQFrom
        (obs (evalAt (tableFn T) (pm.honest msg c qs)))
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T) := by
  have hopen : ∀ i, i < n → i ∈ qs.val.map Fin.val →
      (c.toList.getD i fixed = c.toList.getD i fixed) ∧
      msg.toList.getD i zeroSym = (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
        (VCContract.values msg qs)).toList.getD i zeroSym :=
    fun i hi ho => ⟨rfl, (update_getD msg qs i hi ho).symm⟩
  let τ := leafSwap (rc := rc) (sb := sb) hfit.1 (fun i => c.toList.getD i fixed)
    (fun i => c.toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
    (fun i => (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
      (VCContract.values msg qs)).toList.getD i zeroSym)
  let G : QueryLog (byteOracle κ) → PMF Bool := fun L => AdaptiveComp.simulateQFrom
    (obs (evalAt (tableFn L) (pm.honest msg c qs))) (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L)
  have hG : LookupInv G := by
    intro L₁ L₂ h
    have : tableFn L₁ = tableFn L₂ := funext fun x => by simp only [tableFn, h]
    simp only [G, this]
    exact simulateQFrom_lookupInv _ _ _ (eraseL_congr _ h)
  have hstep : ∀ T : QueryLog (byteOracle κ), AdaptiveComp.simulateQFrom
      (obs (evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs)))
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T) = G (rename τ T) := by
    intro T
    have hv : evalAt (tableFn (rename τ T)) (pm.honest msg c qs) =
        evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs) := by
      rw [tableFn_rename τ (leafSwap_symm _ _ _ _ _)]
      refine view_relabel pm hck hcoins (tableFn T) τ msg _ c ?_ ?_ qs
      · intro i h1 h2 h3
        have hi : i < n := by rw [Vector.length_toList] at h1; exact h1
        have e := leafSwap_a (rc := rc) (sb := sb) hfit.1 (fun i => c.toList.getD i fixed)
          (fun i => c.toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
          (fun i => (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
            (VCContract.values msg qs)).toList.getD i zeroSym) i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some] at e
        exact e
      · exact leafSwap_int hfit.1 _ _ _ _ hfit.2
    show AdaptiveComp.simulateQFrom _ _ = AdaptiveComp.simulateQFrom
      (obs (evalAt (tableFn (rename τ T)) (pm.honest msg c qs)))
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) (rename τ T))
    rw [hv]
    exact simulateQFrom_lookupInv _ _ _ (eraseL_leafSwap hfit.1 _ _ _ _ qs hopen T).symm
  refine (congrArg (fun f => (presample (eqDset pm).toList []).bind f) (funext hstep)).trans ?_
  have hτD : ∀ x, τ x ∈ (eqDset pm).toList ↔ x ∈ (eqDset pm).toList :=
    leafSwap_D pm hfit.1 (fun i => c.toList.getD i fixed)
      (fun i => c.toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
      (fun i => (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
        (VCContract.values msg qs)).toList.getD i zeroSym)
  exact presample_rename_inv (F := G) τ (eqDset pm).toList (Finset.nodup_toList _) hτD hG

omit pm in
theorem hideC_getElem (qs : Batch n) (c : Coins) (i : Nat) (hi : i < n) (ho : i ∈ qs.val.map Fin.val) :
    ((hideC (fixed := fixed) qs c).toList : List (List.Vector Bool s))[i]? =
      (c.toList : List (List.Vector Bool s))[i]? := by
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi),
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi)]
  simp only [hideC]
  erw [Vector.getElem_toList, Vector.getElem_ofFn]
  split_ifs with h
  · erw [Vector.getElem_toList]
  · exact absurd ho h

theorem hit_rho (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (qs : Batch n) (obs : View (BasedScheme (BK (m := m) rc n sb fixed H₀)) →
      AdaptiveComp (byteOracle κ) Bool) (c : Coins) :
    ((presample (eqDset pm).toList []).bind fun T => Oracle.hit (hidPts msg c qs)
        (obs (evalAt (tableFn T) (pm.honest msg c qs)))
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T)) =
      (presample (eqDset pm).toList []).bind fun T => Oracle.hit (hidPts msg c qs)
        (obs (evalAt (tableFn T) (pm.honest msg (hideC qs c) qs)))
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T) := by
  have hopen : ∀ i, i < n → i ∈ qs.val.map Fin.val →
      (c.toList.getD i fixed = (hideC (fixed := fixed) qs c).toList.getD i fixed) ∧
      msg.toList.getD i zeroSym = msg.toList.getD i zeroSym := by
    intro i hi ho
    refine ⟨?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hideC_getElem qs c i hi ho]
  let ρ := leafSwap (rc := rc) (sb := sb) hfit.1 (fun i => c.toList.getD i fixed)
    (fun i => (hideC (fixed := fixed) qs c).toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
    (fun i => msg.toList.getD i zeroSym)
  let K : QueryLog (byteOracle κ) → PMF Bool := fun L => Oracle.hit (hidPts msg c qs)
    (obs (evalAt (tableFn L) (pm.honest msg c qs))) (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L)
  have hK : LookupInv K := by
    intro L₁ L₂ h
    have : tableFn L₁ = tableFn L₂ := funext fun x => by simp only [tableFn, h]
    simp only [K, this]
    exact hit_congr _ _ (eraseL_congr _ h)
  have hstep : ∀ T : QueryLog (byteOracle κ), Oracle.hit (hidPts msg c qs)
      (obs (evalAt (tableFn T) (pm.honest msg (hideC qs c) qs)))
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T) = K (rename ρ T) := by
    intro T
    have hv : evalAt (tableFn (rename ρ T)) (pm.honest msg c qs) =
        evalAt (tableFn T) (pm.honest msg (hideC qs c) qs) := by
      rw [tableFn_rename ρ (leafSwap_symm _ _ _ _ _)]
      refine view_gen pm hck hcoins _ _ msg msg c (hideC qs c) qs ?_ ?_ ?_
      · intro i h1 _ h3 h4
        have hi : i < n := by rw [Vector.length_toList] at h1; exact h1
        have e := leafSwap_a (rc := rc) (sb := sb) hfit.1 (fun i => c.toList.getD i fixed)
          (fun i => (hideC (fixed := fixed) qs c).toList.getD i fixed)
          (fun i => msg.toList.getD i zeroSym) (fun i => msg.toList.getD i zeroSym) i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4, Option.getD_some] at e
        exact congrArg (tableFn T) e
      · intro t ht bs
        exact congrArg (tableFn T) (leafSwap_int hfit.1 _ _ _ _ hfit.2 t ht bs)
      · intro j hj
        exact (hideC_getElem qs c j.val j.isLt (List.mem_map_of_mem hj)).symm
    show _ = Oracle.hit (hidPts msg c qs) (obs (evalAt (tableFn (rename ρ T)) (pm.honest msg c qs)))
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) (rename ρ T))
    rw [hv]
    exact hit_congr _ _ (eraseL_leafSwap hfit.1 _ _ _ _ qs hopen T).symm
  refine Eq.trans ?_ (congrArg (fun f => (presample (eqDset pm).toList []).bind f) (funext hstep)).symm
  have hρD : ∀ x, ρ x ∈ (eqDset pm).toList ↔ x ∈ (eqDset pm).toList :=
    leafSwap_D pm hfit.1 (fun i => c.toList.getD i fixed)
      (fun i => (hideC (fixed := fixed) qs c).toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
      (fun i => msg.toList.getD i zeroSym)
  exact (presample_rename_inv (F := K) ρ (eqDset pm).toList (Finset.nodup_toList _) hρD hK).symm

/-- **Programmable equivocation with the salt-guessing error alone.** The
tight equivocator (`simCommit`, `simOpen₂`) is `n·q/2^s`-close to the honest
world, with no detour through a privacy simulator. -/
theorem progEquivocation_tight (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2) (hsalt : Function.Injective sb)
    (huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat) :
    ProgEquivocation pm q ((n * q : ℝ≥0∞) / 2 ^ s) := by
  classical
  refine ⟨Coins × QueryLog (byteOracle κ), simCommit pm, simOpen₂ pm hfit.1, fun msg qs obs hw => ?_⟩
  dsimp only
  have hpost : ∀ (qs : Batch n) (L₁ L₂ : QueryLog (byteOracle κ)), L₁.lookup = L₂.lookup →
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L₁).lookup =
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L₂).lookup :=
    fun qs _ _ h => eraseL_congr _ h
  erw [ideal_eq_table pm (fun qs L => eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L) hpost
    hck hcoins hfit msg qs obs]
  set D := (eqDset pm).toList with hD
  set U := unopPts (rc := rc) (sb := sb) (m := m) qs with hU
  have hDnd : D.Nodup := Finset.nodup_toList _
  let E : Coins → Set (List UInt8) := fun c => U \ hidPts msg c qs
  let D1 : Coins → List (List UInt8) := fun c =>
    D.filter fun x => !(@decide (x ∈ E c) (Classical.propDecidable _))
  let v : Coins → QueryLog (byteOracle κ) → View (BasedScheme (BK (m := m) rc n sb fixed H₀)) :=
    fun c L => evalAt (tableFn L) (pm.honest msg c qs)
  let ν : PMF (Coins × QueryLog (byteOracle κ)) :=
    pm.honestCoins.bind fun c => (presample (D1 c) []).map fun T => (c, T)
  have hν : ∀ f : Coins × QueryLog (byteOracle κ) → PMF Bool,
      ν.bind f = pm.honestCoins.bind fun c => (presample (D1 c) []).bind fun T => f (c, T) := by
    intro f; simp only [ν, PMF.bind_bind, PMF.bind_map]; rfl
  have hEU : ∀ c x, x ∈ E c → x ∈ U := fun _ _ h => h.1
  -- the inner part of a split table agrees with the outer part off `E c`
  have hview : ∀ c (T T₁ : QueryLog (byteOracle κ)),
      (∀ x ∉ E c, T.lookup x = T₁.lookup x) → v c T = v c T₁ :=
    fun c T T₁ h => view_out pm hck hcoins hfit msg c qs T T₁ h
  have hvinv : ∀ c (L₁ L₂ : QueryLog (byteOracle κ)), L₁.lookup = L₂.lookup → v c L₁ = v c L₂ := by
    intro c L₁ L₂ h
    have : tableFn L₁ = tableFn L₂ := funext fun x => by simp only [tableFn, h]
    simp only [v, this]
  have hEr : ∀ c (T T₁ : QueryLog (byteOracle κ)), (∀ x ∉ E c, T.lookup x = T₁.lookup x) →
      (eraseL U T).lookup = (eraseL U T₁).lookup := by
    intro c T T₁ h
    funext x
    erw [lookup_eraseL (σ := byteOracle κ), lookup_eraseL (σ := byteOracle κ)]
    split_ifs with hx
    · rfl
    · exact h x fun h' => hx h'.1
  -- the real world
  have hreal : (pm.honestCoins.bind fun c => AdaptiveComp.simulateQ ((pm.honest msg c qs).bind obs)) =
      ν.bind fun w => AdaptiveComp.simulateQFrom (obs (v w.1 w.2)) (eraseL (E w.1) w.2) := by
    rw [hν]
    congr 1; funext c
    rw [eager _ obs D hDnd fun x hx => Finset.mem_toList.mpr (mem_eqDset_points pm msg c qs x hx)]
    refine presample_split_eq (σ := byteOracle κ)
      (K := fun T => AdaptiveComp.simulateQFrom (obs (v c T)) T)
      (K' := fun T => AdaptiveComp.simulateQFrom (obs (v c T)) (eraseL (E c) T)) D (E c) ?_ ?_
    · intro L₁ L₂ h
      show AdaptiveComp.simulateQFrom (obs (v c L₁)) L₁ = AdaptiveComp.simulateQFrom (obs (v c L₂)) L₂
      rw [hvinv c L₁ L₂ h]
      exact simulateQFrom_lookupInv _ _ _ h
    · intro T₁ hT₁
      have hout := split_out (σ := byteOracle κ) D (E c) hT₁
      rw [bind_congr_support _ _ (fun T => AdaptiveComp.simulateQFrom (obs (v c T₁)) T)
        fun T hT => by
          show AdaptiveComp.simulateQFrom (obs (v c T)) T = _
          rw [hview c T T₁ (split_agree (σ := byteOracle κ) D (E c) hT)]]
      rw [presample_simulateQFrom _ _ _ (hDnd.filter _) fun d hd =>
        hout d (of_decide_eq_true (List.mem_filter.mp hd).2)]
      refine simulateQFrom_lookupInv _ _ _ (funext fun x => ?_)
      erw [lookup_eraseL (σ := byteOracle κ)]
      split_ifs with hx
      · exact hout x hx
      · rfl
  -- the ideal world
  have hideal : (pm.honestCoins.bind fun c => (presample D []).bind fun T =>
        AdaptiveComp.simulateQFrom
          (obs (evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs))) (eraseL U T)) =
      ν.bind fun w => AdaptiveComp.simulateQFrom (obs (v w.1 w.2)) (eraseL U w.2) := by
    rw [hν]
    congr 1; funext c
    refine (ideal_tau pm hck hcoins hfit msg qs obs c).trans ?_
    refine presample_split_eq (σ := byteOracle κ)
      (K := fun T => AdaptiveComp.simulateQFrom (obs (v c T)) (eraseL U T))
      (K' := fun T => AdaptiveComp.simulateQFrom (obs (v c T)) (eraseL U T)) D (E c) ?_ ?_
    · intro L₁ L₂ h
      show AdaptiveComp.simulateQFrom (obs (v c L₁)) (eraseL U L₁) =
        AdaptiveComp.simulateQFrom (obs (v c L₂)) (eraseL U L₂)
      rw [hvinv c L₁ L₂ h]
      exact simulateQFrom_lookupInv _ _ _ (eraseL_congr _ h)
    · intro T₁ _
      refine presample_bind_const _ _ _ fun T hT => ?_
      have hag := split_agree (σ := byteOracle κ) D (E c) hT
      show AdaptiveComp.simulateQFrom (obs (v c T)) (eraseL U T) =
        AdaptiveComp.simulateQFrom (obs (v c T₁)) (eraseL U T₁)
      rw [hview c T T₁ hag]
      exact simulateQFrom_lookupInv _ _ _ (hEr c T T₁ hag)
  -- the bad event
  have hhit : ∀ c, ((presample (D1 c) []).bind fun T =>
        Oracle.hit (hidPts msg c qs) (obs (v c T)) (eraseL U T)) =
      (presample D []).bind fun T =>
        Oracle.hit (hidPts msg c qs) (obs (evalAt (tableFn T) (pm.honest msg (hideC qs c) qs)))
          (eraseL U T) := by
    intro c
    refine Eq.trans ?_ (hit_rho pm hck hcoins hfit msg qs obs c)
    refine (presample_split_eq (σ := byteOracle κ)
      (K := fun T => Oracle.hit (hidPts msg c qs) (obs (v c T)) (eraseL U T))
      (K' := fun T => Oracle.hit (hidPts msg c qs) (obs (v c T)) (eraseL U T)) D (E c) ?_ ?_).symm
    · intro L₁ L₂ h
      show Oracle.hit _ (obs (v c L₁)) (eraseL U L₁) = Oracle.hit _ (obs (v c L₂)) (eraseL U L₂)
      rw [hvinv c L₁ L₂ h]
      exact hit_congr _ _ (eraseL_congr _ h)
    · intro T₁ _
      refine presample_bind_const _ _ _ fun T hT => ?_
      have hag := split_agree (σ := byteOracle κ) D (E c) hT
      show Oracle.hit _ (obs (v c T)) (eraseL U T) = Oracle.hit _ (obs (v c T₁)) (eraseL U T₁)
      rw [hview c T T₁ hag]
      exact hit_congr _ _ (hEr c T T₁ hag)
  have hA : Fintype.card (List.Vector Bool s) = 2 ^ s := by simp [card_vector]
  have hε : (ν.bind fun w => Oracle.hit (hidPts msg w.1 qs) (obs (v w.1 w.2)) (eraseL U w.2)) true ≤
      (n * q : ℝ≥0∞) / 2 ^ s := by
    rw [hν]
    rw [show (fun c => (presample (D1 c) []).bind fun T =>
        Oracle.hit (hidPts msg (c, T).1 qs) (obs (v (c, T).1 (c, T).2)) (eraseL U (c, T).2)) =
      fun c => (presample D []).bind fun T =>
        Oracle.hit (hidPts msg c qs) (obs (evalAt (tableFn T) (pm.honest msg (hideC qs c) qs)))
          (eraseL U T) from funext hhit]
    rw [PMF.bind_comm]
    refine Oracle.bind_apply_le _ fun T => ?_
    have henc : ∀ j : Unop qs, Function.Injective fun b : List.Vector Bool s =>
        leafPt rc n sb j.1.val b ((show Vector (Vector UInt8 m) n from msg).get j.1) := by
      intro j b b' h
      simp only [leafPt] at h
      exact hsalt (List.append_cancel_left (List.append_cancel_right h))
    have hvw : ∀ (j : Unop qs) (t : Vector (List.Vector Bool s) n) (b : List.Vector Bool s),
        hideC (m := m) (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs (t.set j.1.val b j.1.isLt) =
          hideC (m := m) (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs t := by
      intro j t b
      simp only [hideC]
      congr 1; funext k
      split_ifs with hk
      · refine Vector.getElem_set_ne _ _ fun e => j.2 ?_
        rw [e]; exact hk
      · rfl
    refine (Oracle.hit_guess_salted (σ := byteOracle κ) (A := List.Vector Bool s) (ι := Unop qs)
      pm.honestCoins huniform (hideC (m := m) (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs) Subtype.val
      (fun j b => leafPt rc n sb j.1.val b ((show Vector (Vector UInt8 m) n from msg).get j.1))
      henc hvw (fun c' => obs (evalAt (tableFn T) (pm.honest msg c' qs))) (fun _ => eraseL U T)
      (fun _ => hw _)).trans ?_
    have hι : Fintype.card (Unop qs) ≤ n :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans (Fintype.card_fin n).le
    rw [hA]
    calc (q : ℝ≥0∞) * ((Fintype.card (Unop qs) : ℝ≥0∞) * (((2 ^ s : ℕ) : ℝ≥0∞))⁻¹)
        ≤ (q : ℝ≥0∞) * ((n : ℝ≥0∞) * (((2 ^ s : ℕ) : ℝ≥0∞))⁻¹) := by
          gcongr
      _ = (n * q : ℝ≥0∞) / 2 ^ s := by
          rw [div_eq_mul_inv]; push_cast; ring
  have hL : ∀ w : Coins × QueryLog (byteOracle κ), ∀ x ∉ hidPts msg w.1 qs,
      (eraseL (E w.1) w.2).lookup x = (eraseL U w.2).lookup x := by
    intro w x hx
    erw [lookup_eraseL (σ := byteOracle κ), lookup_eraseL (σ := byteOracle κ)]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, hx⟩ h1
    · rfl
  rw [hreal]
  erw [hideal]
  exact Oracle.untilBad_bind (σ := byteOracle κ) ν (fun w => hidPts msg w.1 qs)
    (fun w => obs (v w.1 w.2)) (fun w => obs (v w.1 w.2)) (fun w => eraseL (E w.1) w.2)
    (fun w => eraseL U w.2) (fun w => Oracle.SameUntil.refl _ _) (fun w x hx => hL w x hx) true hε

end Equivocator

end ArkMc.Equiv

namespace ArkMc

open VCContract VectorCommitment
open scoped ENNReal

variable {κ : Nat}

/-- **Equivocation** (book, Lemma "equivocation") for the based construction,
corrected: in the programmable random-oracle model (`ProgEquivocation`), with
the extra hypotheses of `privacy_rom'` (honest coins interpreted as the salts
under every oracle; separators fit their byte widths), and twice the privacy
error. `hpriv` is the conclusion of `privacy_rom'` for the same arguments; the
hypotheses `hsalt`, `hvk`, `huniform` are those of `privacy_rom'`, kept so
that the two statements line up. -/
theorem equivocation_prom {m s : Nat} (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (_hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) {H₀ : List UInt8 → Digest κ}
    (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
      BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (VectorCommitment.Probability.byteOracle κ))
    (_hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (_huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat)
    (hpriv : SelectiveOpeningPrivacy pm q
      ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ)) :
    ProgEquivocation pm q
      (2 * ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ)) :=
  Equiv.progEquivocation_of_privacy pm hck hcoins hfit hpriv

/-- **Equivocation, closed** (twice the privacy error): `equivocation_prom`
applied to `privacy_rom'`. No privacy hypothesis. -/
theorem equivocation_prom_closed {m s : Nat} (r : RomConfig κ) (n : Nat)
    (saltBytes : List.Vector Bool s → List UInt8)
    (hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) {H₀ : List UInt8 → Digest κ}
    (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
      BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (VectorCommitment.Probability.byteOracle κ))
    (hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat) :
    ProgEquivocation pm q
      (2 * ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ)) :=
  equivocation_prom r n saltBytes hsalt fixed vm hvk pm hck hcoins hfit huniform q
    (privacy_rom' r n saltBytes hsalt fixed vm hvk pm hck hcoins hfit huniform q)

theorem ProgEquivocation.mono {W : Type} [HidingVectorCommitment W] {I : Instance W} {σ : OracleSpec}
    {vm : VerifierModel I σ} {pm : ProverModel I vm} {q : Nat} {ε ε' : ℝ≥0∞} (hε : ε ≤ ε')
    (h : ProgEquivocation pm q ε) : ProgEquivocation pm q ε' := by
  obtain ⟨S, sc, so, h⟩ := h
  refine ⟨S, sc, so, fun msg qs obs hw => ?_⟩
  obtain ⟨h1, h2⟩ := h msg qs obs hw
  exact ⟨h1.trans (add_le_add le_rfl hε), h2.trans (add_le_add le_rfl hε)⟩

/-- **Equivocation with the book's error** (book, Lemma "equivocation"), in
the programmable random-oracle model: error `n·q/2^s + V·q/2^κ`, the hiding
error of `privacy_rom'` itself (in fact `n·q/2^s` suffices,
`Equiv.progEquivocation_tight`). Closed: no privacy hypothesis. -/
theorem equivocation_prom_tight {m s : Nat} (r : RomConfig κ) (n : Nat)
    (saltBytes : List.Vector Bool s → List UInt8)
    (hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) {H₀ : List UInt8 → Digest κ}
    (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
      BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (VectorCommitment.Probability.byteOracle κ))
    (_hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat) :
    ProgEquivocation pm q
      ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ) :=
  ProgEquivocation.mono le_self_add
    (Equiv.progEquivocation_tight pm hck hcoins hfit hsalt huniform q)

end ArkMc
