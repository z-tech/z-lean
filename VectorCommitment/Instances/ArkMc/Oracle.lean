import VectorCommitment.Properties.Probability.AdaptiveCollision
import VectorCommitment.Contract

/-! # Lemmas about the lazy random oracle

A shared library for the random-oracle proofs of ark-mc (hiding, equivocation,
extractability). Everything is about `AdaptiveComp.run`, the lazy random oracle
that answers a new query with `uniformAnswer σ.Range`, caches it at the head of
the log, and reuses cached answers.

1. Basic run facts: the final log extends the initial one by fresh entries;
   `run` depends on the starting log only through its lookups; a run's result
   is `evalAt H` for every `H` agreeing with the final log; `Within q` bounds
   the number of new entries.
2. Identical until bad: the fundamental lemma for `PMF`s (`AgreeOff`) and for
   programs/logs that agree until a query falls in a set `S` (`hit`, `track`).
3. Guessing: a program of `≤ q` calls independent of a secret set queries it
   with probability `≤ q·δ`, where `δ` bounds the chance that a fixed point is
   secret (`q·k/N` for `k` points spread over `N` equally likely values).
4. Fresh answers: querying distinct fresh points first is sampling their
   answers uniformly and pre-loading them; pre-loading uniform answers for
   unqueried points does not change any result distribution; the hiding hybrid.
5. Bad answers: a fresh query of a `≤ q`-call program is answered in a set of
   size `≤ m` with probability `≤ q·m/|Range|`.
-/

namespace ArkMc.Oracle

open AdaptiveComp VCContract
open scoped ENNReal

variable {σ : OracleSpec} {α β : Type}

/-! ## 1. Basic run facts -/

section Basic

/-- Lookup in a log extended by one entry at the head. -/
theorem lookup_append (L : QueryLog σ) (d x : σ.Domain) (r : σ.Range) :
    (L.append d r).lookup x = if x = d then some r else L.lookup x := by
  by_cases h : x = d
  · subst h; simp [QueryLog.lookup, QueryLog.append]
  · simp [QueryLog.lookup, QueryLog.append, Ne.symm h, h]

/-- A list of entries none of which has domain `x` does not change lookups of `x`. -/
theorem lookup_prepend {N L : QueryLog σ} {x : σ.Domain} (h : ∀ e ∈ N, e.1 ≠ x) :
    QueryLog.lookup (N ++ L) x = L.lookup x := by
  induction N with
  | nil => rfl
  | cons e N ih =>
      have he : e.1 ≠ x := h e (by simp)
      have := ih (fun e' he' => h e' (by simp [he']))
      simpa [QueryLog.lookup, List.find?_cons, he] using this

/-- `lookup x = none` iff no entry has domain `x`. -/
theorem lookup_eq_none_iff {L : QueryLog σ} {x : σ.Domain} :
    L.lookup x = none ↔ ∀ e ∈ L, e.1 ≠ x := by
  constructor
  · exact VectorCommitment.Probability.forall_ne_of_lookup_none
  · intro h
    have := lookup_prepend (N := L) (L := ([] : QueryLog σ)) h
    rw [List.append_nil] at this
    exact this

/-- Run unfolding at a cached query. -/
theorem run_call_of_some {d : σ.Domain} {k : σ.Range → AdaptiveComp σ α} {L : QueryLog σ}
    {r : σ.Range} (h : L.lookup d = some r) : (call d k).run L = (k r).run L := by
  rw [run, h]

/-- Run unfolding at a fresh query. -/
theorem run_call_of_none {d : σ.Domain} {k : σ.Range → AdaptiveComp σ α} {L : QueryLog σ}
    (h : L.lookup d = none) :
    (call d k).run L = (uniformAnswer σ.Range).bind fun r => (k r).run (L.append d r) := by
  rw [run, h]

/-- **The final log extends the initial log.** Every reachable final log is
`N ++ L` where `L` is the starting log and each new entry has a domain point
that was not cached in `L` (the lazy oracle only adds cache misses). -/
theorem run_extends (c : AdaptiveComp σ α) (L : QueryLog σ) (p : α × QueryLog σ)
    (hp : p ∈ (c.run L).support) : ∃ N, p.2 = N ++ L ∧ ∀ e ∈ N, L.lookup e.1 = none := by
  induction c generalizing L with
  | ret a =>
      simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact ⟨[], rfl, by simp⟩
  | call d k ih =>
      cases hlk : L.lookup d with
      | some r => rw [run_call_of_some hlk] at hp; exact ih r L hp
      | none =>
          rw [run_call_of_none hlk] at hp
          simp only [PMF.support_bind, Set.mem_iUnion] at hp
          obtain ⟨r, _, hpr⟩ := hp
          obtain ⟨N, hN, hfresh⟩ := ih r (L.append d r) hpr
          refine ⟨N ++ [(d, r)], by simp [hN, QueryLog.append], ?_⟩
          intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · have := hfresh e he
            rw [lookup_append] at this
            split at this
            · simp at this
            · exact this
          · exact hlk

/-- **Cached answers stay cached**: a lookup that succeeds in the starting log
gives the same answer in every reachable final log. -/
theorem run_lookup_of_some (c : AdaptiveComp σ α) {L : QueryLog σ} {p : α × QueryLog σ}
    (hp : p ∈ (c.run L).support) {x : σ.Domain} {r : σ.Range} (hx : L.lookup x = some r) :
    p.2.lookup x = some r := by
  obtain ⟨N, hN, hfresh⟩ := run_extends c L p hp
  rw [hN, lookup_prepend]
  · exact hx
  · intro e he hex
    have := hfresh e he
    rw [hex, hx] at this
    simp at this

/-- **`run` depends on the starting log only through its lookups**: two logs
with the same lookups give the same joint distribution of result and final
lookups. -/
theorem run_map_lookup_congr (c : AdaptiveComp σ α) {L₁ L₂ : QueryLog σ}
    (h : L₁.lookup = L₂.lookup) :
    (c.run L₁).map (fun p => (p.1, p.2.lookup)) = (c.run L₂).map (fun p => (p.1, p.2.lookup)) := by
  induction c generalizing L₁ L₂ with
  | ret a => rw [run_ret, run_ret, PMF.pure_map, PMF.pure_map]; simp [h]
  | call d k ih =>
      have hd : L₂.lookup d = L₁.lookup d := (congrFun h d).symm
      cases hlk : L₁.lookup d with
      | some r =>
          rw [run_call_of_some hlk, run_call_of_some (hd.trans hlk)]
          exact ih r h
      | none =>
          rw [run_call_of_none hlk, run_call_of_none (hd.trans hlk), PMF.map_bind, PMF.map_bind]
          congr 1
          funext r
          apply ih r
          funext x
          rw [lookup_append, lookup_append, h]

/-- Value form of `run_map_lookup_congr`. -/
theorem simulateQFrom_congr (c : AdaptiveComp σ α) {L₁ L₂ : QueryLog σ}
    (h : L₁.lookup = L₂.lookup) : c.simulateQFrom L₁ = c.simulateQFrom L₂ := by
  have := congrArg (PMF.map Prod.fst) (run_map_lookup_congr c h)
  simpa [simulateQFrom, PMF.map_comp, Function.comp_def] using this

/-- An oracle `H` is *consistent* with a log when it agrees with every lookup. -/
def Consistent (H : σ.Domain → σ.Range) (L : QueryLog σ) : Prop :=
  ∀ x r, L.lookup x = some r → H x = r

/-- **A run's result is the program evaluated at any oracle agreeing with the
final log.** -/
theorem evalAt_of_mem_support {c : AdaptiveComp σ α} {L₀ L : QueryLog σ} {a : α}
    (hp : (a, L) ∈ (c.run L₀).support) (H : σ.Domain → σ.Range) (hH : Consistent H L) :
    evalAt H c = a := by
  induction c generalizing L₀ with
  | ret b =>
      simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
      exact hp.1.symm
  | call d k ih =>
      change evalAt H (k (H d)) = a
      cases hlk : L₀.lookup d with
      | some r =>
          rw [run_call_of_some hlk] at hp
          rw [hH d r (run_lookup_of_some _ hp hlk)]
          exact ih r hp
      | none =>
          rw [run_call_of_none hlk] at hp
          simp only [PMF.support_bind, Set.mem_iUnion] at hp
          obtain ⟨r, _, hpr⟩ := hp
          have : (L₀.append d r).lookup d = some r := by simp [lookup_append]
          rw [hH d r (run_lookup_of_some _ hpr this)]
          exact ih r hpr

/-- `Within` is monotone in the budget. -/
theorem within_mono {c : AdaptiveComp σ α} {q q' : Nat} (h : Within q c) (hq : q ≤ q') :
    Within q' c := by
  induction c generalizing q q' with
  | ret a => cases q' <;> trivial
  | call d k ih =>
      cases q with
      | zero => exact h.elim
      | succ q =>
          obtain ⟨q', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
          exact fun r => ih r (h r) (by omega)

/-- `Within` adds up along `bind`. -/
theorem within_bind {c : AdaptiveComp σ α} {f : α → AdaptiveComp σ β} {q₁ q₂ : Nat}
    (hc : Within q₁ c) (hf : ∀ a, Within q₂ (f a)) : Within (q₁ + q₂) (c.bind f) := by
  induction c generalizing q₁ with
  | ret a => exact within_mono (hf a) (by omega)
  | call d k ih =>
      cases q₁ with
      | zero => exact hc.elim
      | succ q =>
          rw [Nat.add_right_comm]
          exact fun r => ih r (hc r)

/-- A query (one call). -/
theorem within_query (d : σ.Domain) : Within 1 (AdaptiveComp.query d : AdaptiveComp σ σ.Range) :=
  fun _ => trivial

/-- **New entries are at most the calls**: a `Within q` program adds at most `q`
entries to the log. -/
theorem run_length_le_of_within {c : AdaptiveComp σ α} {q : Nat} (hc : Within q c)
    (L : QueryLog σ) (p : α × QueryLog σ) (hp : p ∈ (c.run L).support) :
    p.2.length ≤ L.length + q := by
  induction c generalizing q L with
  | ret a =>
      simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp; simp
  | call d k ih =>
      cases q with
      | zero => exact hc.elim
      | succ q =>
          cases hlk : L.lookup d with
          | some r =>
              rw [run_call_of_some hlk] at hp
              have := ih r (hc r) L hp; omega
          | none =>
              rw [run_call_of_none hlk] at hp
              simp only [PMF.support_bind, Set.mem_iUnion] at hp
              obtain ⟨r, _, hpr⟩ := hp
              have := ih r (hc r) _ hpr
              simp only [QueryLog.append, QueryLog.length, List.length_cons] at this
              simp only [QueryLog.length] at this ⊢
              omega

/-- `Within q` (calls on every path, with repeats) implies the distinct-query
budget `QueryBudget q`. -/
theorem queryBudget_of_within {c : AdaptiveComp σ α} {q : Nat} (hc : Within q c) :
    VectorCommitment.Probability.AdaptiveComp.QueryBudget c q := by
  intro p hp
  have := run_length_le_of_within hc QueryLog.empty p hp
  simpa using this

/-- Associativity of `AdaptiveComp.bind`. -/
theorem bind_assoc (c : AdaptiveComp σ α) {γ : Type} (f : α → AdaptiveComp σ β)
    (g : β → AdaptiveComp σ γ) : (c.bind f).bind g = c.bind (fun x => (f x).bind g) := by
  induction c with
  | ret a => rfl
  | call d k ih => simp only [AdaptiveComp.bind, ih]

/-- Running a composed program from the empty log: the second stage runs from
the first stage's final log. -/
theorem simulateQ_bind (c : AdaptiveComp σ α) (f : α → AdaptiveComp σ β) :
    (c.bind f).simulateQ = (c.run QueryLog.empty).bind fun p => (f p.1).simulateQFrom p.2 := by
  simp [simulateQ, simulateQFrom, run_bind, PMF.map_bind]

/-- `simulateQFrom` of a composed program. -/
theorem simulateQFrom_bind (c : AdaptiveComp σ α) (f : α → AdaptiveComp σ β) (L : QueryLog σ) :
    (c.bind f).simulateQFrom L = (c.run L).bind fun p => (f p.1).simulateQFrom p.2 := by
  simp [simulateQFrom, run_bind, PMF.map_bind]

end Basic

/-! ## 2. Identical until bad -/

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

/-- A larger bad event still covers the disagreement. -/
theorem mono (h : AgreeOff B μ₁ μ₂) (hB : ∀ x, B x → B' x) : AgreeOff B' μ₁ μ₂ :=
  fun x hx => h x (fun hb => hx (hB x hb))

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

/-- Mixtures of `ε`-close pairs are `ε`-close (in the additive form used by
`SelectiveOpeningPrivacy`), with the per-sample errors averaged. -/
theorem bind_le_bind_add {ω : Type} (ν : PMF ω) {f g : ω → PMF γ} {e : ω → PMF δ} {y : γ} {z : δ}
    (h : ∀ w, f w y ≤ g w y + e w z) :
    (ν.bind f) y ≤ (ν.bind g) y + (ν.bind e) z := by
  simp only [PMF.bind_apply]
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun w => by rw [← mul_add]; gcongr; exact h w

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

/-- The probability of querying `S` is the same for two programs that are the
same until they query `S`, from logs agreeing outside `S`. -/
theorem hit_eq_of_sameUntil {S : Set σ.Domain} {c₁ c₂ : AdaptiveComp σ α}
    (hs : SameUntil S c₁ c₂) {L₁ L₂ : QueryLog σ} (hL : ∀ x ∉ S, L₁.lookup x = L₂.lookup x) :
    hit S c₁ L₁ = hit S c₂ L₂ := by
  have h := (agreeOff_track hs hL).bad_eq
  rw [hit_eq_track, hit_eq_track]
  ext b
  rw [map_apply_eq, map_apply_eq]
  cases b
  · have pre : (Prod.snd ⁻¹' {false} : Set (α × Bool)) = {x | x.2 = true}ᶜ := by ext; simp
    have h₁ := toOuterMeasure_add_compl (((track S c₁).run L₁).map Prod.fst) {x | x.2 = true}
    have h₂ := toOuterMeasure_add_compl (((track S c₂).run L₂).map Prod.fst) {x | x.2 = true}
    rw [pre]
    rw [h] at h₁
    have hne : (((track S c₂).run L₂).map Prod.fst).toOuterMeasure {x | x.2 = true} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (h₂ ▸ le_self_add)
    exact (ENNReal.add_right_inj hne).mp (h₁.trans h₂.symm)
  · have pre : (Prod.snd ⁻¹' {true} : Set (α × Bool)) = {x | x.2 = true} := by ext; simp
    rw [pre, h]

/-- **Identical until bad, mixed** (the form the hybrids use). Over any outer
randomness `ν`, if for each sample `c₁ w` and `c₂ w` are the same until they
query `S w`, from logs agreeing outside `S w`, then the two result
distributions are `ε`-close for every `ε` bounding the probability that the
second experiment queries `S` (equal to the first's, `hit_eq_of_sameUntil`). -/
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

/-- **Identical until bad**, single experiment. -/
theorem untilBad {S : Set σ.Domain} {c₁ c₂ : AdaptiveComp σ α} (hs : SameUntil S c₁ c₂)
    {L₁ L₂ : QueryLog σ} (hL : ∀ x ∉ S, L₁.lookup x = L₂.lookup x) (y : α) {ε : ℝ≥0∞}
    (hε : hit S c₂ L₂ true ≤ ε) :
    c₁.simulateQFrom L₁ y ≤ c₂.simulateQFrom L₂ y + ε ∧
      c₂.simulateQFrom L₂ y ≤ c₁.simulateQFrom L₁ y + ε := by
  have := untilBad_bind (PMF.pure ()) (fun _ => S) (fun _ => c₁) (fun _ => c₂) (fun _ => L₁)
    (fun _ => L₂) (fun _ => hs) (fun _ => hL) y (ε := ε) (by simpa using hε)
  simpa using this

end UntilBad

/-! ## 3. Guessing a hidden set -/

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

/-- **Guessing** (unconditional form). If the secret `t ~ ν` determines a set
`P t` of points and every fixed point is secret with probability `≤ δ`, then a
program of `≤ q` calls, run from a log, neither of which depends on `t`,
queries a secret point with probability `≤ q·δ`. -/
theorem hit_guess {T : Type} (ν : PMF T) (P : T → Set σ.Domain) {δ : ℝ≥0∞}
    (hδ : ∀ x, ν.toOuterMeasure {t | x ∈ P t} ≤ δ) {c : AdaptiveComp σ α} {q : Nat}
    (hc : Within q c) (L : QueryLog σ) :
    (ν.bind fun t => hit (P t) c L) true ≤ q * δ := by
  rw [PMF.bind_apply]
  exact hit_guess_weighted ν P (fun x => by rw [← PMF.toOuterMeasure_apply]; exact hδ x) hc L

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

/-! ## 4. Fresh answers are uniform and independent -/

section Fresh

/-- Query a list of points in order and return their answers. -/
def queryAll : List σ.Domain → AdaptiveComp σ (List σ.Range)
  | [] => ret []
  | x :: xs => call x fun r => (queryAll xs).bind fun rs => ret (r :: rs)

variable (σ) in
/-- `n` independent uniform oracle answers. -/
noncomputable def uniformList : Nat → PMF (List σ.Range)
  | 0 => PMF.pure []
  | n + 1 => (uniformAnswer σ.Range).bind fun r => (uniformList n).map (r :: ·)

/-- Pre-load answers `rs` for points `xs` into a log, in the order `queryAll`
would cache them. -/
def preload : List σ.Domain → List σ.Range → QueryLog σ → QueryLog σ
  | x :: xs, r :: rs, L => preload xs rs (L.append x r)
  | _, _, L => L

/-- Pre-loading nothing. -/
@[simp] theorem preload_nil (rs : List σ.Range) (L : QueryLog σ) : preload [] rs L = L := by
  cases rs <;> rfl

/-- Unfolding `preload`. -/
@[simp] theorem preload_cons_cons (x : σ.Domain) (xs : List σ.Domain) (r : σ.Range)
    (rs : List σ.Range) (L : QueryLog σ) :
    preload (x :: xs) (r :: rs) L = preload xs rs (L.append x r) := rfl

/-- Pre-loading does not change lookups of other points. -/
theorem lookup_preload_of_not_mem (xs : List σ.Domain) (rs : List σ.Range) (L : QueryLog σ)
    {y : σ.Domain} (hy : y ∉ xs) : (preload xs rs L).lookup y = L.lookup y := by
  induction xs generalizing rs L with
  | nil => simp
  | cons x xs ih =>
      cases rs with
      | nil => rfl
      | cons r rs =>
          simp only [List.mem_cons, not_or] at hy
          rw [preload_cons_cons, ih rs _ hy.2, lookup_append]; simp [hy.1]

/-- Every sample of `uniformList σ n` has length `n`. -/
theorem length_of_mem_support_uniformList {n : Nat} {rs : List σ.Range}
    (h : rs ∈ (uniformList σ n).support) : rs.length = n := by
  induction n generalizing rs with
  | zero => simp [uniformList] at h; simp [h]
  | succ n ih =>
      simp only [uniformList, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image] at h
      obtain ⟨r, _, rs', hrs', rfl⟩ := h
      simp [ih hrs']

/-- `uniformList` is the uniform distribution on lists of length `n`. -/
theorem uniformList_apply (n : Nat) (rs : List σ.Range) :
    uniformList σ n rs =
      if rs.length = n then ((Fintype.card σ.Range : ℝ≥0∞)⁻¹) ^ n else 0 := by
  induction n generalizing rs with
  | zero => cases rs <;> simp [uniformList]
  | succ n ih =>
      rw [uniformList, PMF.bind_apply]
      cases rs with
      | nil =>
          simp only [List.length_nil, (Nat.succ_ne_zero n).symm, ite_false]
          refine ENNReal.tsum_eq_zero.mpr fun r => ?_
          rw [PMF.map_apply]
          simp
      | cons r₀ rs =>
          rw [tsum_eq_single r₀]
          · rw [PMF.map_apply, tsum_eq_single rs]
            · simp only [ite_true, ih, uniformAnswer_apply, List.length_cons,
                Nat.add_right_cancel_iff]
              split <;> simp [pow_succ, mul_comm]
            · intro rs' h; simp [Ne.symm h]
          · intro r h
            rw [PMF.map_apply]
            simp [Ne.symm h]

/-- **Querying fresh points first is sampling their answers and pre-loading
them.** For distinct points not cached in `L`, running `queryAll xs` followed
by `f` is the same as drawing `|xs|` independent uniform answers and running
`f` on them from the log with those answers pre-loaded. -/
theorem run_queryAll_bind (xs : List σ.Domain) (hnd : xs.Nodup) (L : QueryLog σ)
    (hfresh : ∀ x ∈ xs, L.lookup x = none) (f : List σ.Range → AdaptiveComp σ β) :
    ((queryAll xs).bind f).run L
      = (uniformList σ xs.length).bind fun rs => (f rs).run (preload xs rs L) := by
  induction xs generalizing L f with
  | nil => simp [queryAll, uniformList, AdaptiveComp.bind]
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      change (call x fun r => ((queryAll xs).bind fun rs => ret (r :: rs)).bind f).run L = _
      rw [run_call_of_none (hfresh x (by simp)), List.length_cons, uniformList, PMF.bind_bind]
      congr 1
      funext r
      rw [bind_assoc]
      change ((queryAll xs).bind fun rs => f (r :: rs)).run (L.append x r) = _
      have hfresh' : ∀ y ∈ xs, (L.append x r).lookup y = none := by
        intro y hy
        have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
        rw [lookup_append]; simp only [hyx, ite_false]
        exact hfresh y (by simp [hy])
      rw [ih hnd.2 _ hfresh' (fun rs => f (r :: rs)), PMF.bind_map]
      rfl

/-- One fresh point: pre-loading a uniform answer for a point not cached does
not change the result distribution of any program. -/
theorem bind_simulateQFrom_append (c : AdaptiveComp σ α) (L : QueryLog σ) {x : σ.Domain}
    (hx : L.lookup x = none) :
    (uniformAnswer σ.Range).bind (fun r => c.simulateQFrom (L.append x r)) = c.simulateQFrom L := by
  induction c generalizing L with
  | ret a => simp [simulateQFrom, PMF.pure_map, PMF.bind_const]
  | call d k ih =>
      by_cases hdx : d = x
      · subst hdx
        have : ∀ r, (call d k).simulateQFrom (L.append d r) = (k r).simulateQFrom (L.append d r) := by
          intro r
          rw [simulateQFrom, run_call_of_some (r := r) (by simp [lookup_append])]
          rfl
        simp only [this]
        rw [simulateQFrom, run_call_of_none hx, PMF.map_bind]
        rfl
      · have hl : ∀ r, (L.append x r).lookup d = L.lookup d := fun r => by
          rw [lookup_append]; simp [hdx]
        cases hlk : L.lookup d with
        | some r' =>
            have : ∀ r, (call d k).simulateQFrom (L.append x r) = (k r').simulateQFrom (L.append x r) := by
              intro r
              rw [simulateQFrom, run_call_of_some ((hl r).trans hlk)]
              rfl
            simp only [this]
            rw [ih r' L hx]
            unfold simulateQFrom
            rw [run_call_of_some hlk]
        | none =>
            have : ∀ r, (call d k).simulateQFrom (L.append x r) = (uniformAnswer σ.Range).bind
                (fun r'' => (k r'').simulateQFrom ((L.append d r'').append x r)) := by
              intro r
              rw [simulateQFrom, run_call_of_none ((hl r).trans hlk), PMF.map_bind]
              refine congrArg _ (funext fun r'' => simulateQFrom_congr _ ?_)
              funext y
              simp only [lookup_append]
              by_cases h1 : y = d <;> by_cases h2 : y = x <;> simp_all
            simp only [this]
            rw [PMF.bind_comm]
            have hx' : ∀ r'', (L.append d r'').lookup x = none := fun r'' => by
              rw [lookup_append]; simp [Ne.symm hdx, hx]
            simp only [fun r'' => ih r'' (L.append d r'') (hx' r'')]
            rw [simulateQFrom, run_call_of_none hlk, PMF.map_bind]
            rfl

/-- **Pre-loading uniform answers is invisible.** For distinct points not cached
in `L`, pre-loading independent uniform answers for them does not change the
result distribution of any program (whether or not it queries them). -/
theorem bind_simulateQFrom_preload (c : AdaptiveComp σ α) (xs : List σ.Domain) (hnd : xs.Nodup)
    (L : QueryLog σ) (hfresh : ∀ x ∈ xs, L.lookup x = none) :
    (uniformList σ xs.length).bind (fun rs => c.simulateQFrom (preload xs rs L))
      = c.simulateQFrom L := by
  induction xs generalizing L with
  | nil => simp [uniformList]
  | cons x xs ih =>
      simp only [List.nodup_cons] at hnd
      rw [List.length_cons, uniformList, PMF.bind_bind]
      simp only [PMF.bind_map]
      have hfresh' : ∀ r, ∀ y ∈ xs, (L.append x r).lookup y = none := by
        intro r y hy
        have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
        rw [lookup_append]; simp only [hyx, ite_false]
        exact hfresh y (by simp [hy])
      have : ∀ r, ((uniformList σ xs.length).bind
          ((fun rs => c.simulateQFrom (preload (x :: xs) rs L)) ∘ (r :: ·)))
          = c.simulateQFrom (L.append x r) := fun r => ih hnd.2 _ (hfresh' r)
      simp only [this]
      exact bind_simulateQFrom_append c L (hfresh x (by simp))

/-- `simulateQFrom` after querying fresh points first. -/
theorem simulateQFrom_queryAll_bind (xs : List σ.Domain) (hnd : xs.Nodup) (L : QueryLog σ)
    (hfresh : ∀ x ∈ xs, L.lookup x = none) (rest : List σ.Range → AdaptiveComp σ α) :
    ((queryAll xs).bind rest).simulateQFrom L
      = (uniformList σ xs.length).bind fun rs => (rest rs).simulateQFrom (preload xs rs L) := by
  rw [simulateQFrom, run_queryAll_bind xs hnd L hfresh, PMF.map_bind]
  rfl

/-- **The hiding hybrid.** A program that first queries distinct fresh points
`xs` (the honest hidden digests) and continues with `rest` on their answers is
`ε`-close to running `rest` on independent uniform answers *without* putting
them in the oracle, where `ε` bounds the probability that `rest`, run from `L`
on uniform answers, queries a point of `xs`. -/
theorem fresh_hybrid (xs : List σ.Domain) (hnd : xs.Nodup) (L : QueryLog σ)
    (hfresh : ∀ x ∈ xs, L.lookup x = none) (rest : List σ.Range → AdaptiveComp σ α) (y : α)
    {ε : ℝ≥0∞}
    (hε : ((uniformList σ xs.length).bind fun rs => hit {x | x ∈ xs} (rest rs) L) true ≤ ε) :
    ((queryAll xs).bind rest).simulateQFrom L y
        ≤ ((uniformList σ xs.length).bind fun rs => (rest rs).simulateQFrom L) y + ε ∧
      ((uniformList σ xs.length).bind fun rs => (rest rs).simulateQFrom L) y
        ≤ ((queryAll xs).bind rest).simulateQFrom L y + ε := by
  rw [simulateQFrom_queryAll_bind xs hnd L hfresh]
  exact untilBad_bind _ (fun _ => {x | x ∈ xs}) rest rest (fun rs => preload xs rs L) (fun _ => L)
    (fun _ => SameUntil.refl _ _) (fun rs y hy => lookup_preload_of_not_mem xs rs L hy) y hε

end Fresh

/-! ## 5. A fresh answer hitting a fixed set -/

section BadAnswer

/-- **Some query first made after `L₀` was answered in `A`.** The final log `L`
has an entry `e`, added after `L₀` (so its query was a cache miss), whose answer
lies in `A M e.1`, where `M` is the log at the time the entry was added. The
set may depend on the current log and the query (e.g. a fixed set of digests
mentioned by a commitment; all earlier answers, for collisions). -/
def NewAnswerIn (A : QueryLog σ → σ.Domain → Finset σ.Range) (L₀ L : QueryLog σ) : Prop :=
  ∃ pre e suf, L = pre ++ e :: (suf ++ L₀) ∧ e.2 ∈ A (suf ++ L₀) e.1

/-- Nothing is new in the starting log. -/
theorem not_newAnswerIn_self (A : QueryLog σ → σ.Domain → Finset σ.Range) (L₀ : QueryLog σ) :
    ¬ NewAnswerIn A L₀ L₀ := by
  rintro ⟨pre, e, suf, h, -⟩
  have := congrArg List.length h
  simp at this
  omega

/-- Peeling off the first fresh entry `(d, r)`. -/
theorem newAnswerIn_cons {A : QueryLog σ → σ.Domain → Finset σ.Range} {L₀ L N : QueryLog σ}
    {d : σ.Domain} {r : σ.Range} (hN : L = N ++ (d, r) :: L₀) (h : NewAnswerIn A L₀ L) :
    r ∈ A L₀ d ∨ NewAnswerIn A ((d, r) :: L₀) L := by
  obtain ⟨pre, e, suf, hL, he⟩ := h
  rcases List.eq_nil_or_concat suf with rfl | ⟨s', x, rfl⟩
  · left
    have h1 : pre ++ e :: L₀ = N ++ (d, r) :: L₀ := by
      have h := hN; rw [hL] at h; simpa using h
    have h2 := List.append_inj_right' h1 (by simp)
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    simpa using he
  · right
    have h1 : (pre ++ e :: s') ++ (x :: L₀) = N ++ (d, r) :: L₀ := by
      have h := hN; rw [hL] at h; simpa using h
    have h2 := List.append_inj_right' h1 (by simp)
    simp only [List.cons.injEq, and_true] at h2
    subst h2
    exact ⟨pre, e, s', by rw [hL]; simp, by simpa using he⟩

/-- **Bad answer.** A program of `≤ q` calls, run from any log `L₀`, gets an
answer in a set of size `≤ m` (chosen as a function of the current log and the
query) to some query first made during the run with probability
`≤ q·m/|Range|`. Repeated queries of cached points are not counted (their
answers are not fresh). -/
theorem newAnswerIn_le (A : QueryLog σ → σ.Domain → Finset σ.Range) {m : Nat}
    (hA : ∀ L d, (A L d).card ≤ m) {c : AdaptiveComp σ α} {q : Nat} (hc : Within q c)
    (L₀ : QueryLog σ) :
    (c.run L₀).toOuterMeasure {p | NewAnswerIn A L₀ p.2}
      ≤ (q * m : ℝ≥0∞) / Fintype.card σ.Range := by
  classical
  induction c generalizing q L₀ with
  | ret a =>
      simp only [run_ret, PMF.toOuterMeasure_pure_apply]
      split_ifs with h
      · exact absurd h (not_newAnswerIn_self A L₀)
      · exact zero_le
  | call d k ih =>
      cases q with
      | zero => exact hc.elim
      | succ n =>
          set N : ℝ≥0∞ := (Fintype.card σ.Range : ℝ≥0∞) with hN
          cases hlk : L₀.lookup d with
          | some r =>
              rw [run_call_of_some hlk]
              refine (ih r (hc r) L₀).trans ?_
              gcongr
              simp
          | none =>
              rw [run_call_of_none hlk, PMF.toOuterMeasure_bind_apply]
              have hterm : ∀ r, ((k r).run (L₀.append d r)).toOuterMeasure
                  {p | NewAnswerIn A L₀ p.2}
                  ≤ (if r ∈ A L₀ d then (1 : ℝ≥0∞) else 0) + (n * m : ℝ≥0∞) / N := by
                intro r
                by_cases hr : r ∈ A L₀ d
                · simp only [hr, ite_true]
                  refine le_trans ?_ le_self_add
                  exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans
                    (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))
                · simp only [hr, ite_false, zero_add]
                  refine le_trans ?_ (ih r (hc r) (L₀.append d r))
                  rw [← PMF.toOuterMeasure_apply_inter_support]
                  apply MeasureTheory.measure_mono
                  rintro p ⟨hp, hsupp⟩
                  obtain ⟨Nl, hNl, -⟩ := run_extends _ _ p hsupp
                  rcases newAnswerIn_cons hNl hp with h | h
                  · exact absurd h hr
                  · exact h
              calc ∑' r, uniformAnswer σ.Range r *
                    ((k r).run (L₀.append d r)).toOuterMeasure {p | NewAnswerIn A L₀ p.2}
                  ≤ ∑' r, uniformAnswer σ.Range r *
                    ((if r ∈ A L₀ d then (1 : ℝ≥0∞) else 0) + (n * m : ℝ≥0∞) / N) :=
                    ENNReal.tsum_le_tsum fun r => by gcongr; exact hterm r
                _ = ∑' r, uniformAnswer σ.Range r * (if r ∈ A L₀ d then (1 : ℝ≥0∞) else 0)
                    + ∑' r, uniformAnswer σ.Range r * ((n * m : ℝ≥0∞) / N) := by
                    simp_rw [mul_add]; exact ENNReal.tsum_add
                _ ≤ (m : ℝ≥0∞) / N + (n * m : ℝ≥0∞) / N := by
                    refine add_le_add ?_ (le_of_eq ?_)
                    · rw [tsum_fintype]
                      simp_rw [uniformAnswer_apply, ← hN]
                      rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
                      gcongr
                      calc ∑ r : σ.Range, (if r ∈ A L₀ d then (1 : ℝ≥0∞) else 0)
                          = ((A L₀ d).card : ℝ≥0∞) := by simp
                        _ ≤ m := by exact_mod_cast hA L₀ d
                    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                _ = ((n + 1 : Nat) * m : ℝ≥0∞) / N := by
                    rw [ENNReal.div_add_div_same]
                    congr 1
                    push_cast; ring

/-- **Bad answer**, fixed set: the probability that some query first made during
the run of a `≤ q`-call program is answered in a fixed set `B` is
`≤ q·|B|/|Range|`. -/
theorem newAnswerIn_const_le (B : Finset σ.Range) {c : AdaptiveComp σ α} {q : Nat}
    (hc : Within q c) (L₀ : QueryLog σ) :
    (c.run L₀).toOuterMeasure {p | NewAnswerIn (fun _ _ => B) L₀ p.2}
      ≤ (q * B.card : ℝ≥0∞) / Fintype.card σ.Range :=
  newAnswerIn_le (fun _ _ => B) (fun _ _ => le_rfl) hc L₀

end BadAnswer

end ArkMc.Oracle
