import VectorCommitment.Properties.Probability.LazyOracle.Eager

/-! # Chains of fresh queries

A chain of queries whose inputs are distinct and absent from the log samples
its answers uniformly and logs them (`run_chain_bind`); the same chain under a
fixed oracle (`pchain`); expectations (`ex`) and resampling one answer.
-/

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

/-! ## Chains of fresh queries -/

section Chain

variable {σ : OracleSpec} {V : Type} [DecidableEq V]

/-- Query the vertices `ts` in order; vertex `t`'s input is computed from the
answers so far, and its answer is recorded at `t`. -/
def chain (inp : (V → σ.Range) → V → σ.Domain) : List V → (V → σ.Range) → AdaptiveComp σ (V → σ.Range)
  | [], a => .ret a
  | t :: ts, a => .call (inp a t) fun r => chain inp ts (Function.update a t r)

/-- The same answers, sampled without an oracle. -/
noncomputable def sdist : List V → (V → σ.Range) → PMF (V → σ.Range)
  | [], a => PMF.pure a
  | t :: ts, a => (uniformAnswer σ.Range).bind fun r => sdist ts (Function.update a t r)

/-- The log entries of a chain with final answers `a`. -/
def entries (inp : (V → σ.Range) → V → σ.Domain) (ts : List V) (a : V → σ.Range) : QueryLog σ :=
  (ts.map fun t => (inp a t, a t)).reverse

/-- The chain under a fixed oracle. -/
def pchain (H : σ.Domain → σ.Range) (inp : (V → σ.Range) → V → σ.Domain) :
    List V → (V → σ.Range) → (V → σ.Range)
  | [], a => a
  | t :: ts, a => pchain H inp ts (Function.update a t (H (inp a t)))

theorem evalAt_chain_bind {β : Type} (H : σ.Domain → σ.Range) (inp : (V → σ.Range) → V → σ.Domain)
    (ts : List V) (a : V → σ.Range) (k : (V → σ.Range) → AdaptiveComp σ β) :
    evalAt H ((chain inp ts a).bind k) = evalAt H (k (pchain H inp ts a)) := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => exact ih _

theorem sdist_support {ts : List V} {a a' : V → σ.Range} (h : a' ∈ (sdist ts a).support) :
    ∀ x ∉ ts, a' x = a x := by
  induction ts generalizing a with
  | nil =>
    intro x _
    simp only [sdist, PMF.support_pure, Set.mem_singleton_iff] at h
    rw [h]
  | cons t ts ih =>
    intro x hx
    simp only [sdist, PMF.support_bind, Set.mem_iUnion] at h
    obtain ⟨r, _, hr⟩ := h
    rw [ih hr x (fun h => hx (List.mem_cons_of_mem _ h)),
      Function.update_of_ne (fun e => hx (by subst e; exact List.mem_cons_self))]

theorem sdist_append (ts us : List V) (a : V → σ.Range) :
    sdist (ts ++ us) a = (sdist ts a).bind (sdist us) := by
  induction ts generalizing a with
  | nil => simp [sdist]
  | cons t ts ih => simp [sdist, ih, PMF.bind_bind]

/-- **Fresh queries are uniform answers.** Running a chain of vertices whose
inputs are distinct and absent from the log samples their answers uniformly and
logs them. -/
theorem run_chain_bind {β : Type} (inp : (V → σ.Range) → V → σ.Domain) (Dep : V → V → Prop)
    (k : (V → σ.Range) → AdaptiveComp σ β) :
    ∀ (ts : List V) (a : V → σ.Range) (L : QueryLog σ), ts.Nodup →
      (∀ t ∈ ts, ∀ a b, (∀ w, Dep t w → a w = b w) → inp a t = inp b t) →
      (∀ t ∈ ts, ¬ Dep t t) →
      ts.Pairwise (fun x y => ¬ Dep x y) →
      (∀ t ∈ ts, ∀ t' ∈ ts, t ≠ t' → ∀ a b, inp a t ≠ inp b t') →
      (∀ t ∈ ts, ∀ a, L.lookup (inp a t) = none) →
      ((chain inp ts a).bind k).run L = (sdist ts a).bind fun a' => (k a').run (entries inp ts a' ++ L)
  | [], a, L, _, _, _, _, _, _ => by simp [chain, sdist, entries, AdaptiveComp.bind]
  | t :: ts, a, L, hnd, hloc, hirr, htopo, hdist, hfresh => by
    have hnd' := List.nodup_cons.mp hnd
    have htopo' := List.pairwise_cons.mp htopo
    change (AdaptiveComp.call (inp a t) fun r => (chain inp ts (Function.update a t r)).bind k).run L = _
    rw [run, hfresh t List.mem_cons_self a]
    simp only [sdist, PMF.bind_bind]
    congr 1; funext r
    rw [run_chain_bind inp Dep k ts _ _ hnd'.2
      (fun t' h => hloc t' (List.mem_cons_of_mem _ h))
      (fun t' h => hirr t' (List.mem_cons_of_mem _ h)) htopo'.2
      (fun t₁ h₁ t₂ h₂ => hdist t₁ (List.mem_cons_of_mem _ h₁) t₂ (List.mem_cons_of_mem _ h₂))]
    · apply bind_congr_support
      intro a' ha'
      have hs := sdist_support ha'
      have hat : a' t = r := by rw [hs t hnd'.1]; simp
      have hinp : inp a' t = inp a t := by
        apply hloc t List.mem_cons_self
        intro w hw
        have hwts : w ∉ ts := fun h => htopo'.1 w h hw
        rw [hs w hwts, Function.update_of_ne]
        intro e
        rw [e] at hw
        exact hirr t List.mem_cons_self hw
      simp [entries, hat, hinp, QueryLog.append]
    · intro t' ht' a'
      simp only [QueryLog.append, lookup_cons]
      rw [if_neg (hdist t' (List.mem_cons_of_mem _ ht') t List.mem_cons_self
        (fun e => hnd'.1 (e ▸ ht')) a' a)]
      exact hfresh t' (List.mem_cons_of_mem _ ht') a'

end Chain

section Generic

variable {σ : OracleSpec} {V : Type} [DecidableEq V]

theorem pchain_append (H : σ.Domain → σ.Range) (inp : (V → σ.Range) → V → σ.Domain) (ts us : List V)
    (a : V → σ.Range) : pchain H inp (ts ++ us) a = pchain H inp us (pchain H inp ts a) := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => exact ih _

theorem pchain_not_mem (H : σ.Domain → σ.Range) (inp : (V → σ.Range) → V → σ.Domain) :
    ∀ (ts : List V) (a : V → σ.Range) (x : V), x ∉ ts → pchain H inp ts a x = a x
  | [], _, _, _ => rfl
  | t :: ts, a, x, hx => by
    rw [pchain, pchain_not_mem H inp ts _ x (fun h => hx (List.mem_cons_of_mem _ h)),
      Function.update_of_ne (fun e => hx (by rw [e]; exact List.mem_cons_self))]

/-- A chain under a fixed oracle computes the true digests, when it lists
children before parents. -/
theorem pchain_correct (H : σ.Domain → σ.Range) (inp : (V → σ.Range) → V → σ.Domain)
    (Dep : V → V → Prop) (I : V → σ.Range)
    (hI : ∀ t a, (∀ w, Dep t w → a w = I w) → H (inp a t) = I t) :
    ∀ (ts : List V) (a : V → σ.Range), ts.Nodup → (∀ t ∈ ts, ¬ Dep t t) →
      ts.Pairwise (fun x y => ¬ Dep x y) → (∀ t ∈ ts, ∀ w, Dep t w → w ∈ ts ∨ a w = I w) →
      ∀ t ∈ ts, pchain H inp ts a t = I t
  | [], _, _, _, _, _ => by simp
  | t :: ts, a, hnd, hirr, htopo, hcl => by
    have hnd' := List.nodup_cons.mp hnd
    have htopo' := List.pairwise_cons.mp htopo
    have ht : H (inp a t) = I t := by
      apply hI
      intro w hw
      rcases hcl t List.mem_cons_self w hw with h | h
      · rcases List.mem_cons.mp h with h | h
        · subst h; exact absurd hw (hirr w List.mem_cons_self)
        · exact absurd hw (htopo'.1 w h)
      · exact h
    intro x hx
    rw [pchain]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [pchain_not_mem H inp ts _ x hnd'.1]; simp [ht]
    · apply pchain_correct H inp Dep I hI ts _ hnd'.2 (fun t' h => hirr t' (List.mem_cons_of_mem _ h))
        htopo'.2 _ x hx
      intro t' ht' w hw
      rcases hcl t' (List.mem_cons_of_mem _ ht') w hw with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · right; simp [ht]
        · left; exact h
      · by_cases e : w = t
        · subst e; right; simp [ht]
        · right; rw [Function.update_of_ne e]; exact h

theorem sdist_update_comm {t : V} {r : σ.Range} :
    ∀ (ts : List V) (a : V → σ.Range), t ∉ ts →
      sdist ts (Function.update a t r) = (sdist ts a).map (Function.update · t r)
  | [], a, _ => by simp [sdist, PMF.pure_map]
  | t' :: ts, a, ht => by
    have hne : t ≠ t' := fun e => ht (e ▸ List.mem_cons_self)
    simp only [sdist, PMF.map_bind]
    congr 1; funext r'
    rw [Function.update_comm hne, sdist_update_comm ts _ (fun h => ht (List.mem_cons_of_mem _ h))]

/-- Expectation of a nonnegative function. -/
noncomputable def ex {α : Type} (p : PMF α) (F : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * F x

theorem ex_bind {α β : Type} (p : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) :
    ex (p.bind f) F = ex p (fun x => ex (f x) F) := by
  simp only [ex, PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem ex_pure {α : Type} (a : α) (F : α → ℝ≥0∞) : ex (PMF.pure a) F = F a := by
  simp only [ex, PMF.pure_apply]
  rw [tsum_eq_single a (fun b hb => by simp [hb])]
  simp

theorem ex_map {α β : Type} (p : PMF α) (g : α → β) (F : β → ℝ≥0∞) :
    ex (p.map g) F = ex p (F ∘ g) := by
  rw [PMF.map, ex_bind]; simp [Function.comp_def, ex_pure]

theorem ex_comm {α β : Type} (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) :
    ex p (fun x => ex q (F x)) = ex q (fun y => ex p (fun x => F x y)) := by
  simp only [ex]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; funext y; congr 1; funext x; ring

theorem ex_const {α : Type} (p : PMF α) (c : ℝ≥0∞) : ex p (fun _ => c) = c := by
  simp [ex, ENNReal.tsum_mul_right]

theorem ex_mono {α : Type} (p : PMF α) {F G : α → ℝ≥0∞} (h : ∀ x, F x ≤ G x) : ex p F ≤ ex p G :=
  ENNReal.tsum_le_tsum fun x => by gcongr; exact h x

theorem ex_add {α : Type} (p : PMF α) (F G : α → ℝ≥0∞) : ex p (fun x => F x + G x) = ex p F + ex p G := by
  simp only [ex, mul_add]; exact ENNReal.tsum_add

theorem ex_list_sum {α β : Type} (p : PMF α) (l : List β) (F : β → α → ℝ≥0∞) :
    ex p (fun x => (l.map fun t => F t x).sum) = (l.map fun t => ex p (F t)).sum := by
  induction l with
  | nil => simp [ex]
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ex_add, ih]

/-- Resampling one sampled answer leaves the sample distribution unchanged. -/
theorem ex_sdist_update (F : (V → σ.Range) → ℝ≥0∞) :
    ∀ (ts : List V) (a : V → σ.Range) (w : V), ts.Nodup → w ∈ ts →
      ex (sdist ts a) F = ex (sdist ts a) fun x => ex (uniformAnswer σ.Range) fun y => F (Function.update x w y)
  | [], _, _, _, hw => by simp at hw
  | t :: ts, a, w, hnd, hw => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [sdist, ex_bind]
    rcases List.mem_cons.mp hw with rfl | hw
    · simp_rw [sdist_update_comm ts a hnd'.1, ex_map, Function.comp_def, Function.update_idem]
      rw [ex_const, ex_comm]
    · congr 1; funext r
      exact ex_sdist_update F ts _ w hnd'.2 hw

/-- `bad` only looks at the log off the bad set. -/
theorem bad_congr {α : Type} (X : Set σ.Domain) (c : AdaptiveComp σ α) :
    ∀ L₁ L₂ : QueryLog σ, (∀ x ∉ X, L₁.lookup x = L₂.lookup x) → bad X c L₁ = bad X c L₂ := by
  induction c with
  | ret b => intro _ _ _; simp
  | call d k ih =>
    intro L₁ L₂ hL
    by_cases hd : d ∈ X
    · rw [bad_call_mem hd, bad_call_mem hd]
    rw [bad_call_not_mem hd, bad_call_not_mem hd, hL d hd]
    split
    · exact ih _ _ _ hL
    · congr 1; funext r; congr 1
      refine ih _ _ _ fun x hx => ?_
      simp only [QueryLog.append, lookup_cons]
      split_ifs
      · rfl
      · exact hL x hx

theorem lookup_eq_none_of {L : QueryLog σ} {x : σ.Domain} (h : ∀ e ∈ L, e.1 ≠ x) : L.lookup x = none := by
  simp only [QueryLog.lookup, Option.map_eq_none_iff, List.find?_eq_none]
  intro e he; simpa using h e he

theorem lookup_append_none {A B : QueryLog σ} {x : σ.Domain} (h : B.lookup x = none) :
    QueryLog.lookup (A ++ B) x = A.lookup x := by
  simp only [QueryLog.lookup, List.find?_append] at h ⊢
  cases hA : List.find? (fun p => decide (p.1 = x)) A with
  | some e => simp
  | none => simpa using h

theorem entries_congr (inp₁ inp₂ : (V → σ.Range) → V → σ.Domain) (ts : List V) (a b : V → σ.Range)
    (h : ∀ t ∈ ts, inp₁ a t = inp₂ b t ∧ a t = b t) : entries inp₁ ts a = entries inp₂ ts b := by
  simp only [entries]
  congr 1
  exact List.map_congr_left fun t ht => by rw [(h t ht).1, (h t ht).2]

theorem lookup_entries_none (inp : (V → σ.Range) → V → σ.Domain) (ts : List V) (a : V → σ.Range)
    {x : σ.Domain} (h : ∀ t ∈ ts, inp a t ≠ x) : (entries inp ts a).lookup x = none := by
  apply lookup_eq_none_of
  intro e he
  simp only [entries, List.mem_reverse, List.mem_map] at he
  obtain ⟨t, ht, rfl⟩ := he
  exact h t ht

end Generic

end LazyOracle
