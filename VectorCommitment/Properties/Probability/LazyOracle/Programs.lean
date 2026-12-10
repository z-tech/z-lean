import VectorCommitment.Properties.Probability.LazyOracle.Eager

/-! # Small programs

The distributions of a few small query programs: two queries of one point, two
or three fresh queries compared, and a program that is `true` under every
fixed oracle.
-/

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {σ : OracleSpec}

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

/-- Two queries `P`, `Q` fresh in `L`; accept iff the answers agree (`f` decides equality). -/
theorem two_step (f : σ.Range → σ.Range → Bool) (hf : ∀ a b, f a b = true ↔ a = b)
    (L : QueryLog σ) (P Q : σ.Domain) (hP : L.lookup P = none) (hQ : L.lookup Q = none) :
    ((AdaptiveComp.call P fun (d : σ.Range) =>
      AdaptiveComp.call Q fun (h' : σ.Range) => AdaptiveComp.ret (f d h')).run L).map
        Prod.fst true = if P = Q then 1 else (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
  rw [run_call_of_none hP, PMF.map_bind, PMF.bind_apply]
  by_cases hPQ : P = Q
  · subst hPQ
    rw [if_pos rfl]
    have : ∀ d : σ.Range, ((AdaptiveComp.run (AdaptiveComp.call P
        fun (h' : σ.Range) => AdaptiveComp.ret (f d h')) (L.append P d)).map
          Prod.fst) true = 1 := by
      intro d
      rw [run_call_of_some (show (L.append P d).lookup P = some d by
        rw [lookup_append, if_pos rfl])]
      simp [PMF.pure_map, (hf d d).mpr rfl]
    simp_rw [this, mul_one]
    exact (uniformAnswer _).tsum_coe
  · rw [if_neg hPQ]
    have : ∀ d : σ.Range, ((AdaptiveComp.run (AdaptiveComp.call Q
        fun (h' : σ.Range) => AdaptiveComp.ret (f d h')) (L.append P d)).map
          Prod.fst) true = (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
      intro d
      rw [run_call_of_none (show (L.append P d).lookup Q = none by
        rw [lookup_append, if_neg hPQ, hQ]), PMF.map_bind, PMF.bind_apply]
      simp only [AdaptiveComp.run_ret, PMF.pure_map, PMF.pure_apply]
      rw [tsum_eq_single d]
      · simp [(hf d d).mpr rfl, uniformAnswer_apply]
      · intro b hb
        have : f d b = false := by
          cases h : f d b
          · rfl
          · exact absurd ((hf d b).mp h).symm hb
        simp [this]
    simp_rw [this, ENNReal.tsum_mul_right, (uniformAnswer _).tsum_coe, one_mul]

/-- A first fresh query `z`, then the two-query test, with `P` depending on
the first answer and neither `P` nor `Q` equal to `z`. -/
theorem three_step (f : σ.Range → σ.Range → Bool) (hf : ∀ a b, f a b = true ↔ a = b)
    (z Q : σ.Domain) (P : σ.Range → σ.Domain) (hP : ∀ h, P h ≠ z) (hQ : Q ≠ z) :
    AdaptiveComp.simulateQ (AdaptiveComp.call z fun h => AdaptiveComp.call (P h)
        fun (d : σ.Range) => AdaptiveComp.call Q fun (h' : σ.Range) => AdaptiveComp.ret (f d h')) true =
      ∑' h, uniformAnswer σ.Range h *
        (if P h = Q then 1 else (Fintype.card σ.Range : ℝ≥0∞)⁻¹) := by
  unfold AdaptiveComp.simulateQ
  rw [run_call_of_none (QueryLog.lookup_empty _), PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun h => ?_
  congr 1
  refine two_step f hf _ _ _ ?_ ?_
  · rw [lookup_append, if_neg (Ne.symm (hP h))]; rfl
  · rw [lookup_append, if_neg (Ne.symm hQ)]; rfl

/-- A program that is `true` under every fixed oracle is `true` with probability one. -/
theorem simulateQ_of_forall {c : AdaptiveComp σ Bool} (h : ∀ H, evalAt H c = true) :
    AdaptiveComp.simulateQ c = PMF.pure true := by
  rw [simulateQ_congr (c' := AdaptiveComp.ret true) (fun H => h H)]
  simp [AdaptiveComp.simulateQ, PMF.pure_map]

/-- Two queries at distinct points, compared: `false` has positive probability. -/
theorem false_mem_support_call_call [DecidableEq σ.Range] {x y : σ.Domain} (hxy : x ≠ y)
    {u v : σ.Range} (huv : u ≠ v) :
    false ∈ (AdaptiveComp.simulateQ (AdaptiveComp.call x fun a =>
      AdaptiveComp.call y fun b => AdaptiveComp.ret (decide (a = b)))).support := by
  unfold AdaptiveComp.simulateQ
  rw [AdaptiveComp.run, QueryLog.lookup_empty]
  have hl : QueryLog.lookup (QueryLog.append QueryLog.empty x u) y = none := by
    simp [QueryLog.lookup, QueryLog.append, QueryLog.empty, hxy]
  rw [PMF.mem_support_map_iff]
  refine ⟨(false, QueryLog.append (QueryLog.append QueryLog.empty x u) y v), ?_, rfl⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨u, by simp, ?_⟩
  rw [AdaptiveComp.run, hl, PMF.mem_support_bind_iff]
  refine ⟨v, by simp, ?_⟩
  simp [AdaptiveComp.run, huv]

end LazyOracle
