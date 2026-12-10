import VectorCommitment.Properties.Probability.LazyOracle.Basic

/-! # Identical until bad

The fundamental lemma for `PMF`s (`AgreeOff`) and for programs and logs that
agree until a query falls in a set `S` (`hit`, `track`, `untilBad_bind`); the
probability `bad X c L` that a lazy run queries `X`, with the same lemma for
two logs agreeing off `X` (`run_le_add_bad`) and the guessing bound for one
uniform point (`tsum_bad_guess`).
-/

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {σ : OracleSpec} {α β : Type}

/-! ## Identical until bad for distributions and programs -/

section UntilBad

open MeasureTheory

variable {γ δ : Type}

/-- `(μ.map f) y` as the outer measure of the fibre. -/
theorem map_apply_eq (μ : PMF γ) (f : γ → δ) (y : δ) :
    (μ.map f) y = μ.toOuterMeasure (f ⁻¹' {y}) := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]

/-- An event and its complement have total probability one. -/
theorem toOuterMeasure_add_compl (μ : PMF γ) (s : Set γ) :
    μ.toOuterMeasure s + μ.toOuterMeasure sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  simp_rw [Set.indicator_self_add_compl_apply, PMF.tsum_coe]

/-- **Two distributions agree off a bad event** `B`: they give the same mass to
every outcome that is not bad. This is the hypothesis of the fundamental lemma
("identical until bad"). -/
def AgreeOff (B : γ → Prop) (μ₁ μ₂ : PMF γ) : Prop := ∀ x, ¬ B x → μ₁ x = μ₂ x

namespace AgreeOff

variable {B B' : γ → Prop} {μ₁ μ₂ μ₃ : PMF γ}

/-- Agreement is reflexive. -/
theorem refl (B : γ → Prop) (μ : PMF γ) : AgreeOff B μ μ := fun _ _ => rfl

/-- Agreement is symmetric. -/
theorem symm (h : AgreeOff B μ₁ μ₂) : AgreeOff B μ₂ μ₁ := fun x hx => (h x hx).symm

/-- Hybrids compose: the bad events add up. -/
theorem trans (h₁ : AgreeOff B μ₁ μ₂) (h₂ : AgreeOff B' μ₂ μ₃) :
    AgreeOff (fun x => B x ∨ B' x) μ₁ μ₃ :=
  fun x hx => (h₁ x (fun h => hx (Or.inl h))).trans (h₂ x (fun h => hx (Or.inr h)))

/-- Mixing with the same distribution preserves agreement. -/
theorem bind {ω : Type} (ν : PMF ω) {f₁ f₂ : ω → PMF γ} (h : ∀ w, AgreeOff B (f₁ w) (f₂ w)) :
    AgreeOff B (ν.bind f₁) (ν.bind f₂) := by
  intro x hx
  simp only [PMF.bind_apply]
  exact tsum_congr fun w => by rw [h w x hx]

/-- Pushing forward along `f` preserves agreement off any `B'` with `B ⊆ f⁻¹ B'`. -/
theorem map (h : AgreeOff B μ₁ μ₂) (f : γ → δ) {B' : δ → Prop} (hB : ∀ x, B x → B' (f x)) :
    AgreeOff B' (μ₁.map f) (μ₂.map f) := by
  intro y hy
  simp only [PMF.map_apply]
  refine tsum_congr fun x => ?_
  split
  · rename_i hxy
    exact h x (fun hb => hy (hxy ▸ hB x hb))
  · rfl

/-- The good parts of any event have equal probability. -/
theorem good_eq (h : AgreeOff B μ₁ μ₂) (E : Set γ) :
    μ₁.toOuterMeasure (E ∩ {x | ¬ B x}) = μ₂.toOuterMeasure (E ∩ {x | ¬ B x}) := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ E ∩ {x | ¬ B x}
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact h x hx.2
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- The bad event has the same probability on both sides. -/
theorem bad_eq (h : AgreeOff B μ₁ μ₂) :
    μ₁.toOuterMeasure {x | B x} = μ₂.toOuterMeasure {x | B x} := by
  have h₁ := toOuterMeasure_add_compl μ₁ {x | B x}
  have h₂ := toOuterMeasure_add_compl μ₂ {x | B x}
  have hc : ({x | B x}ᶜ : Set γ) = Set.univ ∩ {x | ¬ B x} := by ext; simp
  rw [hc] at h₁ h₂
  rw [h.good_eq] at h₁
  have hne : μ₂.toOuterMeasure (Set.univ ∩ {x | ¬ B x}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (h₂ ▸ le_add_self)
  exact (ENNReal.add_left_inj hne).mp (h₁.trans h₂.symm)

/-- **Fundamental lemma** (one direction): `Pr₁[E] ≤ Pr₂[E] + Pr₂[bad]`. -/
theorem le_add (h : AgreeOff B μ₁ μ₂) (E : Set γ) :
    μ₁.toOuterMeasure E ≤ μ₂.toOuterMeasure E + μ₂.toOuterMeasure {x | B x} := by
  calc μ₁.toOuterMeasure E
      ≤ μ₁.toOuterMeasure (E ∩ {x | ¬ B x} ∪ {x | B x}) := by
        apply measure_mono
        intro x hx
        by_cases hb : B x
        · exact Or.inr hb
        · exact Or.inl ⟨hx, hb⟩
    _ ≤ μ₁.toOuterMeasure (E ∩ {x | ¬ B x}) + μ₁.toOuterMeasure {x | B x} := measure_union_le _ _
    _ = μ₂.toOuterMeasure (E ∩ {x | ¬ B x}) + μ₂.toOuterMeasure {x | B x} := by
        rw [h.good_eq, h.bad_eq]
    _ ≤ μ₂.toOuterMeasure E + μ₂.toOuterMeasure {x | B x} := by
        gcongr
        exact Set.inter_subset_left

/-- **Fundamental lemma**, in the two-sided form of `SelectiveOpeningPrivacy`:
for any observation `f` and outcome `y`, the two sides are `ε`-close when the
bad event has probability `≤ ε` (on either side, by `bad_eq`). -/
theorem close (h : AgreeOff B μ₁ μ₂) (f : γ → δ) (y : δ) {ε : ℝ≥0∞}
    (hε : μ₂.toOuterMeasure {x | B x} ≤ ε) :
    (μ₁.map f) y ≤ (μ₂.map f) y + ε ∧ (μ₂.map f) y ≤ (μ₁.map f) y + ε := by
  rw [map_apply_eq, map_apply_eq]
  refine ⟨(h.le_add _).trans (by gcongr), (h.symm.le_add _).trans ?_⟩
  rw [← h.bad_eq] at hε
  gcongr

end AgreeOff

/-- A mixture of distributions each giving `y` mass `≤ ε` gives `y` mass `≤ ε`. -/
theorem bind_apply_le {ω : Type} (ν : PMF ω) {f : ω → PMF γ} {y : γ} {ε : ℝ≥0∞}
    (h : ∀ w, f w y ≤ ε) : (ν.bind f) y ≤ ε := by
  rw [PMF.bind_apply]
  calc ∑' w, ν w * f w y ≤ ∑' w, ν w * ε := ENNReal.tsum_le_tsum fun w => by gcongr; exact h w
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

open Classical in
/-- Instrument a program with a flag recording whether it ever calls the oracle
on a point of `S` (cached or not). After the first such call the rest runs
uninstrumented with the flag set. -/
noncomputable def track (S : Set σ.Domain) : AdaptiveComp σ α → AdaptiveComp σ (α × Bool)
  | ret a => ret (a, false)
  | call d k => call d fun r =>
      if d ∈ S then (k r).bind (fun a => ret (a, true)) else track S (k r)

/-- **The bad event "the program queries `S`"**, as a distribution over `Bool`:
`hit S c L true` is the probability that the run of `c` from `L` calls the
oracle on some point of `S`. -/
noncomputable def hit (S : Set σ.Domain) (c : AdaptiveComp σ α) (L : QueryLog σ) : PMF Bool :=
  ((track S c).run L).map fun p => p.1.2

/-- Unfolding `track` at a call into `S`. -/
theorem track_call_mem {S : Set σ.Domain} {d : σ.Domain} (hd : d ∈ S)
    (k : σ.Range → AdaptiveComp σ α) :
    track S (call d k) = call d fun r => (k r).bind (fun a => ret (a, true)) := by
  simp [track, hd]

/-- Unfolding `track` at a call outside `S`. -/
theorem track_call_not_mem {S : Set σ.Domain} {d : σ.Domain} (hd : d ∉ S)
    (k : σ.Range → AdaptiveComp σ α) :
    track S (call d k) = call d fun r => track S (k r) := by
  simp [track, hd]

/-- Instrumenting does not change the run (result and final log). -/
theorem run_track (S : Set σ.Domain) (c : AdaptiveComp σ α) (L : QueryLog σ) :
    ((track S c).run L).map (fun p => (p.1.1, p.2)) = c.run L := by
  induction c generalizing L with
  | ret a => simp [track, PMF.pure_map]
  | call d k ih =>
      have key : ∀ r L', (((k r).bind fun a => ret (a, true)).run L').map
          (fun p => (p.1.1, p.2)) = (k r).run L' := by
        intro r L'
        rw [run_bind, PMF.map_bind]
        simp only [run_ret, PMF.pure_map]
        exact PMF.bind_pure _
      by_cases hd : d ∈ S
      · rw [track_call_mem hd]
        cases hlk : L.lookup d with
        | some r => rw [run_call_of_some hlk, run_call_of_some hlk, key]
        | none =>
            rw [run_call_of_none hlk, run_call_of_none hlk, PMF.map_bind]
            simp only [key]
      · rw [track_call_not_mem hd]
        cases hlk : L.lookup d with
        | some r => rw [run_call_of_some hlk, run_call_of_some hlk, ih]
        | none =>
            rw [run_call_of_none hlk, run_call_of_none hlk, PMF.map_bind]
            simp only [ih]

/-- The value distribution read off the instrumented run. -/
theorem simulateQFrom_eq_track (S : Set σ.Domain) (c : AdaptiveComp σ α) (L : QueryLog σ) :
    c.simulateQFrom L = (((track S c).run L).map Prod.fst).map Prod.fst := by
  rw [simulateQFrom, ← run_track S c L, PMF.map_comp, PMF.map_comp]
  rfl

/-- The bad-event distribution read off the instrumented run. -/
theorem hit_eq_track (S : Set σ.Domain) (c : AdaptiveComp σ α) (L : QueryLog σ) :
    hit S c L = (((track S c).run L).map Prod.fst).map Prod.snd := by
  rw [hit, PMF.map_comp]
  rfl

/-- A finished program never queried `S`. -/
@[simp] theorem hit_ret (S : Set σ.Domain) (a : α) (L : QueryLog σ) :
    hit S (ret a) L = PMF.pure false := by
  simp [hit, track, PMF.pure_map]

/-- Calling a point of `S` sets the flag. -/
theorem hit_call_mem {S : Set σ.Domain} {d : σ.Domain} (hd : d ∈ S)
    (k : σ.Range → AdaptiveComp σ α) (L : QueryLog σ) : hit S (call d k) L = PMF.pure true := by
  have key : ∀ r L', ((((k r).bind fun a => ret (a, true)).run L').map fun p => p.1.2)
      = PMF.pure true := by
    intro r L'
    rw [run_bind, PMF.map_bind]
    simp only [run_ret, PMF.pure_map]
    exact PMF.bind_const _ _
  rw [hit, track_call_mem hd]
  cases hlk : L.lookup d with
  | some r => rw [run_call_of_some hlk, key]
  | none =>
      rw [run_call_of_none hlk, PMF.map_bind]
      simp only [key]
      exact PMF.bind_const _ _

/-- A cached call outside `S` passes to the continuation. -/
theorem hit_call_some {S : Set σ.Domain} {d : σ.Domain} (hd : d ∉ S)
    (k : σ.Range → AdaptiveComp σ α) {L : QueryLog σ} {r : σ.Range} (hl : L.lookup d = some r) :
    hit S (call d k) L = hit S (k r) L := by
  rw [hit, track_call_not_mem hd, run_call_of_some hl, hit]

/-- A fresh call outside `S` averages over the uniform answer. -/
theorem hit_call_none {S : Set σ.Domain} {d : σ.Domain} (hd : d ∉ S)
    (k : σ.Range → AdaptiveComp σ α) {L : QueryLog σ} (hl : L.lookup d = none) :
    hit S (call d k) L = (uniformAnswer σ.Range).bind fun r => hit S (k r) (L.append d r) := by
  rw [hit, track_call_not_mem hd, run_call_of_none hl, PMF.map_bind]
  rfl

/-- **Two programs are the same until they query `S`**: they make the same calls,
with the same continuations, as long as the queried point is outside `S`; at
the first call inside `S` (made by both) they may diverge arbitrarily. -/
inductive SameUntil (S : Set σ.Domain) : AdaptiveComp σ α → AdaptiveComp σ α → Prop
  | ret (a : α) : SameUntil S (ret a) (ret a)
  | call_good (d : σ.Domain) (k₁ k₂ : σ.Range → AdaptiveComp σ α) :
      d ∉ S → (∀ r, SameUntil S (k₁ r) (k₂ r)) → SameUntil S (call d k₁) (call d k₂)
  | call_bad (d : σ.Domain) (k₁ k₂ : σ.Range → AdaptiveComp σ α) :
      d ∈ S → SameUntil S (call d k₁) (call d k₂)

/-- Every program is the same as itself until any set. -/
theorem SameUntil.refl (S : Set σ.Domain) (c : AdaptiveComp σ α) : SameUntil S c c := by
  induction c with
  | ret a => exact .ret a
  | call d k ih =>
      by_cases hd : d ∈ S
      · exact .call_bad d k k hd
      · exact .call_good d k k hd ih

/-- Mass of an unflagged outcome after a call into `S` is zero. -/
theorem track_call_mem_unflagged {S : Set σ.Domain} {d : σ.Domain} (hd : d ∈ S)
    (k : σ.Range → AdaptiveComp σ α) (L : QueryLog σ) (x : α × Bool) (hx : x.2 ≠ true) :
    (((track S (call d k)).run L).map Prod.fst) x = 0 := by
  apply le_antisymm _ zero_le
  calc (((track S (call d k)).run L).map Prod.fst) x
      = ((track S (call d k)).run L).toOuterMeasure (Prod.fst ⁻¹' {x}) := map_apply_eq _ _ _
    _ ≤ ((track S (call d k)).run L).toOuterMeasure ((fun p => p.1.2) ⁻¹' {false}) := by
        apply measure_mono
        intro p hp
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp ⊢
        rw [hp]; simpa using hx
    _ = hit S (call d k) L false := (map_apply_eq _ _ _).symm
    _ = 0 := by rw [hit_call_mem hd]; simp

/-- **Identical until bad, for programs and oracle states.** If `c₁` and `c₂` are
the same until they query `S`, and the logs `L₁`, `L₂` agree outside `S` (for
instance `L₁` caches the honest hidden digests at points of `S` and `L₂` does
not, or programs other answers there), then the instrumented runs agree off
the flag. -/
theorem agreeOff_track {S : Set σ.Domain} {c₁ c₂ : AdaptiveComp σ α} (hs : SameUntil S c₁ c₂)
    {L₁ L₂ : QueryLog σ} (hL : ∀ x ∉ S, L₁.lookup x = L₂.lookup x) :
    AgreeOff (fun p : α × Bool => p.2 = true)
      (((track S c₁).run L₁).map Prod.fst) (((track S c₂).run L₂).map Prod.fst) := by
  induction hs generalizing L₁ L₂ with
  | ret a => intro x _; simp [track, PMF.pure_map]
  | call_good d k₁ k₂ hd _ ih =>
      rw [track_call_not_mem hd, track_call_not_mem hd]
      cases hlk : L₁.lookup d with
      | some r =>
          rw [run_call_of_some hlk, run_call_of_some ((hL d hd).symm.trans hlk)]
          exact ih r hL
      | none =>
          rw [run_call_of_none hlk, run_call_of_none ((hL d hd).symm.trans hlk),
            PMF.map_bind, PMF.map_bind]
          refine AgreeOff.bind _ fun r => ih r ?_
          intro x hx
          rw [lookup_append, lookup_append, hL x hx]
  | call_bad d k₁ k₂ hd =>
      intro x hx
      rw [track_call_mem_unflagged hd, track_call_mem_unflagged hd] <;> exact hx

/-- **Identical until bad, mixed.** Over any outer
randomness `ν`, if for each sample `c₁ w` and `c₂ w` are the same until they
query `S w`, from logs agreeing outside `S w`, then the two result
distributions are `ε`-close for every `ε` bounding the probability that the
second experiment queries `S`. -/
theorem untilBad_bind {ω : Type} (ν : PMF ω) (S : ω → Set σ.Domain)
    (c₁ c₂ : ω → AdaptiveComp σ α) (L₁ L₂ : ω → QueryLog σ)
    (hs : ∀ w, SameUntil (S w) (c₁ w) (c₂ w))
    (hL : ∀ w, ∀ x ∉ S w, (L₁ w).lookup x = (L₂ w).lookup x) (y : α) {ε : ℝ≥0∞}
    (hε : (ν.bind fun w => hit (S w) (c₂ w) (L₂ w)) true ≤ ε) :
    (ν.bind fun w => (c₁ w).simulateQFrom (L₁ w)) y
        ≤ (ν.bind fun w => (c₂ w).simulateQFrom (L₂ w)) y + ε ∧
      (ν.bind fun w => (c₂ w).simulateQFrom (L₂ w)) y
        ≤ (ν.bind fun w => (c₁ w).simulateQFrom (L₁ w)) y + ε := by
  set μ₁ := ν.bind fun w => ((track (S w) (c₁ w)).run (L₁ w)).map Prod.fst
  set μ₂ := ν.bind fun w => ((track (S w) (c₂ w)).run (L₂ w)).map Prod.fst
  have hag : AgreeOff (fun p : α × Bool => p.2 = true) μ₁ μ₂ :=
    AgreeOff.bind ν fun w => agreeOff_track (hs w) (hL w)
  have e₁ : (ν.bind fun w => (c₁ w).simulateQFrom (L₁ w)) = μ₁.map Prod.fst := by
    simp only [μ₁, PMF.map_bind, ← simulateQFrom_eq_track]
  have e₂ : (ν.bind fun w => (c₂ w).simulateQFrom (L₂ w)) = μ₂.map Prod.fst := by
    simp only [μ₂, PMF.map_bind, ← simulateQFrom_eq_track]
  have eh : (ν.bind fun w => hit (S w) (c₂ w) (L₂ w)) true
      = μ₂.toOuterMeasure {p | p.2 = true} := by
    have : (ν.bind fun w => hit (S w) (c₂ w) (L₂ w)) = μ₂.map Prod.snd := by
      simp only [μ₂, PMF.map_bind, ← hit_eq_track]
    rw [this, map_apply_eq]
    congr 1
  rw [e₁, e₂]
  exact hag.close Prod.fst y (eh ▸ hε)

end UntilBad

/-! ## The probability of querying a set -/

section Bad

variable {σ : OracleSpec} {α : Type}

/-- The probability that a lazy run from `L` queries a point of `X`. -/
noncomputable def bad (X : Set σ.Domain) : AdaptiveComp σ α → QueryLog σ → ℝ≥0∞
  | .ret _, _ => 0
  | .call d k, L => by
    classical
    exact if d ∈ X then 1 else
      match L.lookup d with
      | some r => bad X (k r) L
      | none => ∑' r, uniformAnswer σ.Range r * bad X (k r) (L.append d r)

theorem bad_call_not_mem {X : Set σ.Domain} {d : σ.Domain} {k : σ.Range → AdaptiveComp σ α}
    {L : QueryLog σ} (hd : d ∉ X) :
    bad X (.call d k) L = match L.lookup d with
      | some r => bad X (k r) L
      | none => ∑' r, uniformAnswer σ.Range r * bad X (k r) (L.append d r) := by
  simp only [bad, hd, if_false]

/-- **Identical until bad.** Runs from two logs that agree off `X` give every
result probabilities within the probability of querying `X`. -/
theorem run_le_add_bad (X : Set σ.Domain) (c : AdaptiveComp σ α) (a : α) :
    ∀ L₁ L₂ : QueryLog σ, (∀ x ∉ X, L₁.lookup x = L₂.lookup x) →
      ((c.run L₁).map Prod.fst) a ≤ ((c.run L₂).map Prod.fst) a + bad X c L₂ := by
  induction c with
  | ret b => intro L₁ L₂ _; simp [run, bad, PMF.pure_map]
  | call d k ih =>
    intro L₁ L₂ hL
    by_cases hd : d ∈ X
    · simp only [bad, hd, if_true]
      exact (PMF.coe_le_one _ _).trans le_add_self
    rw [bad_call_not_mem hd]
    have hl := hL d hd
    rw [run, run, hl]
    cases hl2 : L₂.lookup d with
    | some r => exact ih r L₁ L₂ hL
    | none =>
      simp only [PMF.map_bind, PMF.bind_apply]
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [← mul_add]
      gcongr
      refine ih r _ _ fun x hx => ?_
      simp only [QueryLog.append, lookup_cons]
      split_ifs
      · rfl
      · exact hL x hx

theorem bad_le_one (X : Set σ.Domain) (c : AdaptiveComp σ α) : ∀ L : QueryLog σ, bad X c L ≤ 1 := by
  induction c with
  | ret b => intro L; simp [bad]
  | call d k ih =>
    intro L
    by_cases hd : d ∈ X
    · simp [bad, hd]
    · rw [bad_call_not_mem hd]
      split
      · exact ih _ _
      · calc ∑' r, uniformAnswer σ.Range r * bad X (k r) _ ≤ ∑' r, uniformAnswer σ.Range r * 1 :=
              ENNReal.tsum_le_tsum fun r => by gcongr; exact ih _ _
          _ = 1 := by simp only [mul_one]; exact (uniformAnswer σ.Range).tsum_coe

theorem bad_union (X Y : Set σ.Domain) (c : AdaptiveComp σ α) :
    ∀ L : QueryLog σ, bad (X ∪ Y) c L ≤ bad X c L + bad Y c L := by
  induction c with
  | ret b => intro L; simp [bad]
  | call d k ih =>
    intro L
    by_cases hx : d ∈ X
    · rw [show bad X (.call d k) L = 1 by simp [bad, hx]]
      exact (bad_le_one _ _ _).trans le_self_add
    by_cases hy : d ∈ Y
    · rw [show bad Y (.call d k) L = 1 by simp [bad, hy]]
      exact (bad_le_one _ _ _).trans le_add_self
    have hxy : d ∉ X ∪ Y := fun h => h.elim hx hy
    rw [bad_call_not_mem hx, bad_call_not_mem hy, bad_call_not_mem hxy]
    split
    · exact ih _ _
    · rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun r => by rw [← mul_add]; gcongr; exact ih _ _

theorem bad_empty (c : AdaptiveComp σ α) : ∀ L : QueryLog σ, bad ∅ c L = 0 := by
  induction c with
  | ret b => intro L; simp [bad]
  | call d k ih =>
    intro L
    rw [bad_call_not_mem (Set.notMem_empty d)]
    split
    · exact ih _ _
    · simp [ih]

/-- Union bound over a list of points. -/
theorem bad_list {β : Type} (f : β → σ.Domain) (c : AdaptiveComp σ α) (L : QueryLog σ) :
    ∀ ts : List β, bad {x | ∃ t ∈ ts, x = f t} c L ≤ (ts.map fun t => bad {f t} c L).sum
  | [] => by simp [bad_empty]
  | t :: ts => by
    have hs : {x | ∃ t' ∈ t :: ts, x = f t'} = {f t} ∪ {x | ∃ t' ∈ ts, x = f t'} := by
      ext x; simp
    rw [hs, List.map_cons, List.sum_cons]
    exact (bad_union _ _ c L).trans (add_le_add le_rfl (bad_list f c L ts))

/-- **Guessing.** A program of at most `q` calls queries `f y`, for `y` uniform
and `f` injective, with probability at most `q/|Y|`. -/
theorem tsum_bad_guess {Y : Type} [Fintype Y] [Nonempty Y] (f : Y → σ.Domain)
    (hf : Function.Injective f) :
    ∀ (c : AdaptiveComp σ α) (q : Nat), Within q c → ∀ L : QueryLog σ,
      ∑' y, uniformAnswer Y y * bad {f y} c L ≤ q * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  intro c
  induction c with
  | ret b => intro q _ L; simp [bad]
  | call d k ih =>
    intro q hq L
    cases q with
    | zero => exact absurd hq (by simp [Within])
    | succ q =>
    have hw : ∀ r, Within q (k r) := hq
    set B : Y → ℝ≥0∞ := fun y => match L.lookup d with
      | some r => bad {f y} (k r) L
      | none => ∑' r, uniformAnswer σ.Range r * bad {f y} (k r) (L.append d r) with hB
    have hpt : ∀ y, bad {f y} (.call d k) L ≤ (if d = f y then 1 else 0) + B y := by
      intro y
      by_cases h : d = f y
      · rw [if_pos h, show bad {f y} (.call d k) L = 1 by simp [bad, h]]
        exact le_self_add
      · rw [if_neg h, zero_add, bad_call_not_mem (by simpa using h)]
    have h1 : ∑' y, uniformAnswer Y y * (if d = f y then (1 : ℝ≥0∞) else 0) ≤
        (Fintype.card Y : ℝ≥0∞)⁻¹ := by
      by_cases hex : ∃ y₀, d = f y₀
      · obtain ⟨y₀, hy₀⟩ := hex
        rw [tsum_eq_single y₀]
        · simp [hy₀]
        · intro y hy
          rw [if_neg (fun e => hy (hf (e.symm.trans hy₀)))]
          simp
      · simp only [not_exists] at hex
        simp [hex]
    have h2 : ∑' y, uniformAnswer Y y * B y ≤ q * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
      rw [hB]
      split
      · exact ih _ q (hw _) L
      · simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        calc ∑' r, ∑' y, uniformAnswer Y y * (uniformAnswer σ.Range r * bad {f y} (k r) (L.append d r))
            = ∑' r, uniformAnswer σ.Range r * ∑' y, uniformAnswer Y y * bad {f y} (k r) (L.append d r) := by
              congr 1; funext r; rw [← ENNReal.tsum_mul_left]; congr 1; funext y; ring
          _ ≤ ∑' r, uniformAnswer σ.Range r * (q * (Fintype.card Y : ℝ≥0∞)⁻¹) :=
              ENNReal.tsum_le_tsum fun r => by gcongr; exact ih r q (hw r) _
          _ = q * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.tsum_mul_right, (uniformAnswer σ.Range).tsum_coe, one_mul]
    calc ∑' y, uniformAnswer Y y * bad {f y} (.call d k) L
        ≤ ∑' y, (uniformAnswer Y y * (if d = f y then 1 else 0) + uniformAnswer Y y * B y) :=
          ENNReal.tsum_le_tsum fun y => by rw [← mul_add]; gcongr; exact hpt y
      _ = ∑' y, uniformAnswer Y y * (if d = f y then 1 else 0) + ∑' y, uniformAnswer Y y * B y :=
          ENNReal.tsum_add
      _ ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ + q * (Fintype.card Y : ℝ≥0∞)⁻¹ := add_le_add h1 h2
      _ = ((q + 1 : Nat) : ℝ≥0∞) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by push_cast; ring

end Bad

end LazyOracle
