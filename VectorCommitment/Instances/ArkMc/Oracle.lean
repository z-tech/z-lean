import VectorCommitment.Properties.Probability.AdaptiveCollision
import VectorCommitment.Contract

/-! # Lemmas about the lazy random oracle

A shared library for the random-oracle proofs of ark-mc (hiding, equivocation,
extractability). Everything is about `AdaptiveComp.run`, the lazy random oracle
that answers a new query with `uniformAnswer σ.Range`, caches it at the head of
the log, and reuses cached answers.

1. Basic run facts: lookup in an extended log; unfolding `run` at a cached
   and at a fresh query.
2. Identical until bad: the fundamental lemma for `PMF`s (`AgreeOff`) and for
   programs/logs that agree until a query falls in a set `S` (`hit`, `track`).
3. Guessing: a program of `≤ q` calls independent of a secret set queries it
   with probability `≤ q·δ`, where `δ` bounds the chance that a fixed point is
   secret (`q·k/N` for `k` points spread over `N` equally likely values).
-/

namespace ArkMc.Oracle

open AdaptiveComp VCContract
open scoped ENNReal

variable {σ : OracleSpec} {α β : Type}

/-! ## 1. Basic run facts -/

section Basic

/-- Lookup in a log extended by one entry at the head. -/
theorem lookup_append (L : QueryLog σ) (d : σ.Domain) (r : σ.Range) (x : σ.Domain) :
    (L.append d r).lookup x = if d = x then some r else L.lookup x := by
  by_cases h : d = x
  · subst h; simp [QueryLog.lookup, QueryLog.append]
  · simp [QueryLog.lookup, QueryLog.append, h]

/-- Run unfolding at a cached query. -/
theorem run_call_of_some {d : σ.Domain} {k : σ.Range → AdaptiveComp σ α} {L : QueryLog σ}
    {r : σ.Range} (h : L.lookup d = some r) : (call d k).run L = (k r).run L := by
  rw [run, h]

/-- Run unfolding at a fresh query. -/
theorem run_call_of_none {d : σ.Domain} {k : σ.Range → AdaptiveComp σ α} {L : QueryLog σ}
    (h : L.lookup d = none) :
    (call d k).run L = (uniformAnswer σ.Range).bind fun r => (k r).run (L.append d r) := by
  rw [run, h]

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

end ArkMc.Oracle
