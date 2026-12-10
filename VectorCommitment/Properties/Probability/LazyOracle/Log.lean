import VectorCommitment.Properties.Probability.LazyOracle.Basic

/-! # Answering from a log

`evalLog L` runs a program answering from the log `L` only; a finished lazy
run's final log answers every query of the run (`evalLog_of_run`). Fresh hits
of a fixed set (`run_freshHit_le`) and the log marginal of a run.
-/

open VCContract
open scoped ENNReal

/-! ## Answering from a log -/

namespace AdaptiveComp

variable {σ : OracleSpec} {γ δ : Type}

/-- Run a query program answering from the log `L` only; `none` if a query is
not in `L`. -/
def evalLog (L : QueryLog σ) : AdaptiveComp σ γ → Option γ
  | .ret a => some a
  | .call x k => (L.lookup x).bind fun y => evalLog L (k y)

theorem evalLog_pure (L : QueryLog σ) (a : γ) : evalLog L (pure a : AdaptiveComp σ γ) = pure a := rfl

theorem evalLog_bind (L : QueryLog σ) (c : AdaptiveComp σ γ) (f : γ → AdaptiveComp σ δ) :
    evalLog L (c >>= f) = evalLog L c >>= fun a => evalLog L (f a) := by
  induction c with
  | ret a => rfl
  | call x k ih =>
    change ((L.lookup x).bind fun y => evalLog L ((k y).bind f)) = _
    simp only [evalLog]
    cases L.lookup x with
    | none => rfl
    | some y => exact ih y

theorem evalAt_pure (H : σ.Domain → σ.Range) (a : γ) :
    evalAt H (pure a : AdaptiveComp σ γ) = (pure a : _root_.Id γ) := rfl

theorem evalAt_bind' (H : σ.Domain → σ.Range) (c : AdaptiveComp σ γ) (f : γ → AdaptiveComp σ δ) :
    evalAt H (c >>= f) = ((evalAt H c : _root_.Id γ) >>= fun a => evalAt H (f a)) :=
  VCContract.evalAt_bind H c f

theorem lookup_append_of_lookup {L : QueryLog σ} {d : σ.Domain} {r : σ.Range} {x : σ.Domain}
    {y : σ.Range} (hd : L.lookup d = none) (h : L.lookup x = some y) :
    (L.append d r).lookup x = some y := by
  have hne : d ≠ x := by
    rintro rfl; rw [hd] at h; cases h
  simp only [QueryLog.lookup, QueryLog.append, List.find?_cons] at h ⊢
  simp [hne, h]

theorem lookup_append_self (L : QueryLog σ) (d : σ.Domain) (r : σ.Range) :
    (L.append d r).lookup d = some r := by
  simp [QueryLog.lookup, QueryLog.append]

/-- A finished lazy run: the final log extends the starting one, and answers
every query of the run with the run's answers. -/
theorem evalLog_of_run (c : AdaptiveComp σ γ) :
    ∀ (L₀ : QueryLog σ) (p : γ × QueryLog σ), p ∈ (c.run L₀).support →
      evalLog p.2 c = some p.1 ∧ ∀ x y, L₀.lookup x = some y → p.2.lookup x = some y := by
  induction c with
  | ret a =>
    intro L₀ p hp
    simp only [_root_.AdaptiveComp.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, fun _ _ h => h⟩
  | call d k ih =>
    intro L₀ p hp
    rw [_root_.AdaptiveComp.run] at hp
    cases hlk : L₀.lookup d with
    | some r =>
      rw [hlk] at hp
      obtain ⟨h1, h2⟩ := ih r L₀ p hp
      refine ⟨?_, h2⟩
      simp only [evalLog, h2 d r hlk, Option.bind_some, h1]
    | none =>
      rw [hlk] at hp
      simp only [PMF.support_bind, Set.mem_iUnion] at hp
      obtain ⟨r, _, hpr⟩ := hp
      obtain ⟨h1, h2⟩ := ih r (L₀.append d r) p hpr
      refine ⟨?_, fun x y hxy => h2 x y (lookup_append_of_lookup hlk hxy)⟩
      simp only [evalLog, h2 d r (lookup_append_self L₀ d r), Option.bind_some, h1]

/-- An oracle that agrees with the log. -/
def Agrees (H : σ.Domain → σ.Range) (L : QueryLog σ) : Prop := ∀ x y, L.lookup x = some y → H x = y

/-- The log, extended by the default answer. -/
def logOracle (L : QueryLog σ) : σ.Domain → σ.Range := fun x => (L.lookup x).getD default

theorem logOracle_agrees (L : QueryLog σ) : Agrees (logOracle L) L := by
  intro x y h; simp [logOracle, h]

theorem evalAt_of_evalLog {L : QueryLog σ} {H : σ.Domain → σ.Range} (hH : Agrees H L) :
    ∀ (c : AdaptiveComp σ γ) {a : γ}, evalLog L c = some a → evalAt H c = a
  | .ret a, a', h => by cases h; rfl
  | .call x k, a, h => by
    simp only [evalLog, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, h⟩ := h
    change evalAt H (k (H x)) = a
    rw [hH x y hy]
    exact evalAt_of_evalLog hH (k y) h

end AdaptiveComp

namespace AdaptiveComp

variable {σ : OracleSpec} {γ : Type}

theorem evalLog_mono {L L' : QueryLog σ} (hL : ∀ x y, L.lookup x = some y → L'.lookup x = some y) :
    ∀ (c : AdaptiveComp σ γ) {a : γ}, evalLog L c = some a → evalLog L' c = some a
  | .ret a, a', h => h
  | .call x k, a, h => by
    simp only [evalLog, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨y, hy, h⟩ := h
    exact ⟨y, hL x y hy, evalLog_mono hL (k y) h⟩

end AdaptiveComp

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {σ : OracleSpec} {α : Type}

theorem QueryLog.mem_of_lookup {σ : OracleSpec} {L : QueryLog σ} {x : σ.Domain} {y : σ.Range}
    (h : L.lookup x = some y) : (x, y) ∈ L := by
  simp only [QueryLog.lookup, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some he
  have hx := List.find?_some he
  simp only [decide_eq_true_eq] at hx
  rw [← hx]
  exact hm

/-! ## Lazy-oracle facts -/

section Lazy

variable {σ : OracleSpec} {α : Type}

theorem lookup_mem {L : QueryLog σ} {x : σ.Domain} {y : σ.Range} (h : L.lookup x = some y) : (x, y) ∈ L := by
  simp only [QueryLog.lookup, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hx := List.find?_some he
  simp only [decide_eq_true_eq] at hx
  rw [← hx]
  exact List.mem_of_find?_eq_some he

theorem lookup_append' (L : QueryLog σ) (d x : σ.Domain) (r : σ.Range) :
    (L.append d r).lookup x = if d = x then some r else L.lookup x := by
  by_cases h : d = x
  · subst h; simp [QueryLog.lookup, QueryLog.append]
  · simp [QueryLog.lookup, QueryLog.append, h]

/-- The final log of a lazy run extends the starting one. -/
theorem run_suffix (c : AdaptiveComp σ α) :
    ∀ (L : QueryLog σ) (p : α × QueryLog σ), p ∈ (c.run L).support → L <:+ p.2 := by
  induction c with
  | ret a =>
    intro L p hp
    simp only [AdaptiveComp.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact List.suffix_refl _
  | call d k ih =>
    intro L p hp
    rw [AdaptiveComp.run] at hp
    cases hlk : L.lookup d with
    | some r => rw [hlk] at hp; exact ih r L p hp
    | none =>
      rw [hlk] at hp
      simp only [PMF.support_bind, Set.mem_iUnion] at hp
      obtain ⟨r, _, hpr⟩ := hp
      exact (List.suffix_cons _ _).trans (ih r (L.append d r) p hpr)

/-- A query first answered after the log `L₀` whose answer lies in `D`. -/
def FreshHit (L₀ L : QueryLog σ) (D : Finset σ.Range) : Prop :=
  ∃ x d, L₀.lookup x = none ∧ L.lookup x = some d ∧ d ∈ D

/-- **A fresh answer hitting a fixed set.** Run from a log `L` that extends
`L₀` (on lookups) and has no fresh hit yet, with every final log of length at
most `q`, a program gives a fresh hit of `D` with probability at most
`(q - |L|)·|D|/|R|`. -/
theorem run_freshHit_le (L₀ : QueryLog σ) (D : Finset σ.Range) (q : Nat) (c : AdaptiveComp σ α) :
    ∀ (L : QueryLog σ), (∀ x y, L₀.lookup x = some y → L.lookup x = some y) → ¬ FreshHit L₀ L D →
      (∀ p ∈ (c.run L).support, p.2.length ≤ q) →
      (c.run L).toOuterMeasure {p | FreshHit L₀ p.2 D}
        ≤ ((q - L.length : ℕ) : ℝ≥0∞) * D.card / Fintype.card σ.Range := by
  induction c with
  | ret a =>
    intro L _ hL _
    simp only [AdaptiveComp.run_ret, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split
    · rename_i h; exact False.elim (hL h)
    · exact zero_le
  | call d k ih =>
    intro L hpre hL hbud
    cases hlk : L.lookup d with
    | some r =>
      have hrun : (AdaptiveComp.call d k).run L = (k r).run L := by rw [AdaptiveComp.run, hlk]
      rw [hrun] at hbud ⊢
      exact ih r L hpre hL hbud
    | none =>
      have hrun : (AdaptiveComp.call d k).run L
          = (uniformAnswer σ.Range).bind (fun r => (k r).run (L.append d r)) := by
        rw [AdaptiveComp.run, hlk]
      rw [hrun] at hbud ⊢
      classical
      set N : ℝ≥0∞ := (Fintype.card σ.Range : ℝ≥0∞) with hN
      have hcard : N ≠ 0 := by rw [hN]; simp [Fintype.card_ne_zero]
      have hcardtop : N ≠ ⊤ := by rw [hN]; exact ENNReal.natCast_ne_top _
      have hmlt : L.length < q := by
        obtain ⟨r₀⟩ := (inferInstance : Nonempty σ.Range)
        obtain ⟨p₀, hp₀⟩ := ((k r₀).run (L.append d r₀)).support_nonempty
        have hmem : p₀ ∈ ((uniformAnswer σ.Range).bind (fun r => (k r).run (L.append d r))).support := by
          rw [PMF.support_bind]
          exact Set.mem_iUnion₂.mpr ⟨r₀, by simp [support_uniformAnswer], hp₀⟩
        have h1 := hbud p₀ hmem
        have h2 := run_length_le (k r₀) (L.append d r₀) p₀ hp₀
        simp only [QueryLog.length_append] at h2
        omega
      set C : ℝ≥0∞ := ((q - (L.length + 1) : ℕ) : ℝ≥0∞) * D.card / N with hC
      have hterm : ∀ r, ((k r).run (L.append d r)).toOuterMeasure {p | FreshHit L₀ p.2 D}
          ≤ (if r ∈ D then (1 : ℝ≥0∞) else 0) + C := by
        intro r
        by_cases hr : r ∈ D
        · simp only [hr, ↓reduceIte]
          calc ((k r).run (L.append d r)).toOuterMeasure {p | FreshHit L₀ p.2 D}
              ≤ ((k r).run (L.append d r)).toOuterMeasure Set.univ :=
                ((k r).run (L.append d r)).toOuterMeasure_mono (Set.subset_univ _)
            _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
            _ ≤ 1 + C := le_add_right le_rfl
        · simp only [hr, ↓reduceIte, zero_add]
          have hpre' : ∀ x y, L₀.lookup x = some y → (L.append d r).lookup x = some y :=
            fun x y h => AdaptiveComp.lookup_append_of_lookup hlk (hpre x y h)
          have hL' : ¬ FreshHit L₀ (L.append d r) D := by
            rintro ⟨x, e, h0, h1, he⟩
            rw [lookup_append'] at h1
            split_ifs at h1 with hdx
            · cases h1; exact hr he
            · exact hL ⟨x, e, h0, h1, he⟩
          have hbud' : ∀ p ∈ ((k r).run (L.append d r)).support, p.2.length ≤ q := by
            intro p hp
            refine hbud p ?_
            rw [PMF.support_bind]
            exact Set.mem_iUnion₂.mpr ⟨r, by simp [support_uniformAnswer], hp⟩
          have := ih r (L.append d r) hpre' hL' hbud'
          simpa only [QueryLog.length_append, hC] using this
      rw [PMF.toOuterMeasure_bind_apply]
      calc ∑' r, (uniformAnswer σ.Range) r
              * ((k r).run (L.append d r)).toOuterMeasure {p | FreshHit L₀ p.2 D}
          ≤ ∑' r, (uniformAnswer σ.Range) r * ((if r ∈ D then (1 : ℝ≥0∞) else 0) + C) :=
            ENNReal.tsum_le_tsum (fun r => by gcongr; exact hterm r)
        _ = ∑' r, ((uniformAnswer σ.Range) r * (if r ∈ D then (1 : ℝ≥0∞) else 0)
              + (uniformAnswer σ.Range) r * C) := by simp_rw [mul_add]
        _ = (∑' r, (uniformAnswer σ.Range) r * (if r ∈ D then (1 : ℝ≥0∞) else 0))
              + (∑' r, (uniformAnswer σ.Range) r * C) := ENNReal.tsum_add
        _ = (D.card : ℝ≥0∞) / N + C := by
            congr 1
            · rw [tsum_fintype]
              simp_rw [uniformAnswer_apply, ← hN]
              rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
              congr 1
              simp
            · rw [tsum_fintype]
              simp_rw [uniformAnswer_apply, ← hN]
              rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN,
                ENNReal.mul_inv_cancel hcard hcardtop, one_mul]
        _ = ((q - L.length : ℕ) : ℝ≥0∞) * D.card / N := by
            rw [hC, ENNReal.div_add_div_same]
            congr 1
            rw [show q - L.length = (q - (L.length + 1)) + 1 by omega]
            push_cast
            ring

end Lazy

/-! ## The extraction game -/

section Game

variable {σ : OracleSpec} {α β γ : Type}

theorem run_map_snd_bind_ret (c : AdaptiveComp σ α) (g : α → β) (L : QueryLog σ) :
    ((c >>= fun a => pure (g a)).run L).map Prod.snd = (c.run L).map Prod.snd := by
  change ((c.bind fun a => AdaptiveComp.ret (g a)).run L).map Prod.snd = _
  rw [AdaptiveComp.run_bind, PMF.map_bind]
  simp only [AdaptiveComp.run_ret, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

theorem run_map_snd_bind_congr (X : AdaptiveComp σ α) (f₁ : α → AdaptiveComp σ β)
    (f₂ : α → AdaptiveComp σ γ) (h : ∀ a L, ((f₁ a).run L).map Prod.snd = ((f₂ a).run L).map Prod.snd)
    (L : QueryLog σ) : ((X >>= f₁).run L).map Prod.snd = ((X >>= f₂).run L).map Prod.snd := by
  change ((X.bind f₁).run L).map Prod.snd = ((X.bind f₂).run L).map Prod.snd
  rw [AdaptiveComp.run_bind, AdaptiveComp.run_bind, PMF.map_bind, PMF.map_bind]
  simp only [h]

theorem toOuterMeasure_eq_map (μ : PMF (α × QueryLog σ)) (P : QueryLog σ → Prop) :
    μ.toOuterMeasure {x | P x.2} = (μ.map Prod.snd).toOuterMeasure {l | P l} := by
  rw [PMF.toOuterMeasure_map_apply]; rfl

theorem toOuterMeasure_logs_eq {μ : PMF (α × QueryLog σ)} {ν : PMF (β × QueryLog σ)}
    (h : μ.map Prod.snd = ν.map Prod.snd) (P : QueryLog σ → Prop) :
    μ.toOuterMeasure {x | P x.2} = ν.toOuterMeasure {x | P x.2} := by
  have e1 : μ.toOuterMeasure {x | P x.2} = (μ.map Prod.snd).toOuterMeasure {l | P l} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  have e2 : ν.toOuterMeasure {x | P x.2} = (ν.map Prod.snd).toOuterMeasure {l | P l} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [e1, e2, h]

theorem og_logs (X : AdaptiveComp σ α) (f : α → AdaptiveComp σ Bool) (g : α → Bool → Bool)
    (L : QueryLog σ) (P : QueryLog σ → Prop) :
    ((X >>= fun a => f a >>= fun ok => pure (g a ok)).run L).toOuterMeasure {x | P x.2} =
      ((X >>= f).run L).toOuterMeasure {x | P x.2} :=
  toOuterMeasure_logs_eq (run_map_snd_bind_congr _ _ _ (fun _ L => run_map_snd_bind_ret _ _ L) _) P

end Game

theorem toOuterMeasure_true_le {σ : OracleSpec} (c : AdaptiveComp σ Bool) (S : Set (Bool × QueryLog σ))
    (hS : ∀ p ∈ (c.run QueryLog.empty).support, p.1 = true → p ∈ S) :
    AdaptiveComp.simulateQ c true ≤ (c.run QueryLog.empty).toOuterMeasure S := by
  rw [AdaptiveComp.simulateQ, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_mono
  rintro p ⟨hp1, hp2⟩
  exact hS p hp2 hp1

/-- Two experiments with a common prefix `P`: if after every reachable prefix
outcome the first continuation outputs `true` with at most the probability of
the second, so do the experiments. -/
theorem simulateQ_bind_le {σ : OracleSpec} {X : Type} (P : AdaptiveComp σ X)
    (f g : X → AdaptiveComp σ Bool)
    (h : ∀ p ∈ (P.run QueryLog.empty).support,
      ((f p.1).run p.2).map Prod.fst true ≤ ((g p.1).run p.2).map Prod.fst true) :
    AdaptiveComp.simulateQ (P >>= f) true ≤ AdaptiveComp.simulateQ (P >>= g) true := by
  simp only [AdaptiveComp.simulateQ]
  change ((P.bind f).run _).map _ true ≤ ((P.bind g).run _).map _ true
  rw [AdaptiveComp.run_bind, AdaptiveComp.run_bind, PMF.map_bind, PMF.map_bind, PMF.bind_apply,
    PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p ∈ (P.run QueryLog.empty).support
  · gcongr
    exact h p hp
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hp]
    simp

end LazyOracle
