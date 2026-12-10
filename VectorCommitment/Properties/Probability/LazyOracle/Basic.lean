import VectorCommitment.Contract

/-! # The lazy random oracle: basic facts

Facts about `AdaptiveComp.run`, the lazy random oracle that answers a new
query with `uniformAnswer σ.Range`, caches it at the head of the log, and
reuses cached answers: lookups in an extended log, unfolding `run` at a cached
and at a fresh query, programs under a fixed oracle (`evalAt`), and finiteness
of vectors and batches.
-/

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {σ : OracleSpec} {α β : Type}

/-! ## Run facts -/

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

theorem lookup_cons (L : QueryLog σ) (d x : σ.Domain) (r : σ.Range) :
    QueryLog.lookup ((d, r) :: L) x = if x = d then some r else L.lookup x := by
  by_cases h : x = d
  · subst h; simp [QueryLog.lookup]
  · simp [QueryLog.lookup, Ne.symm h, h]

theorem bind_assoc' {σ : OracleSpec} {α β γ : Type} (c : AdaptiveComp σ α)
    (f : α → AdaptiveComp σ β) (g : β → AdaptiveComp σ γ) :
    (c.bind f).bind g = c.bind (fun x => (f x).bind g) := by
  induction c with
  | ret a => rfl
  | call d k ih => simp only [AdaptiveComp.bind, ih]

theorem opt_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ a, x = some a ∧ f a = some y := by
  cases x <;> simp

theorem opt_pure_eq {α : Type} {a b : α} : (pure a : Option α) = some b ↔ a = b := by
  simp [pure]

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

end LazyOracle
