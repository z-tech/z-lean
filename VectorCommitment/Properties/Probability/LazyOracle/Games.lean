import VectorCommitment.Properties.Probability.LazyOracle.Log

/-! # The binding and extraction games from log events

Bounds for the contract's binding and extraction games over the byte oracle:
if every accepted break gives a collision of the log, or every accepted
contradicting opening gives a collision or a fresh hit of a small set, the
game's error is the birthday bound (plus the fresh-hit bound).
-/

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {κ : Nat}

/-- **The binding game from collisions.** If every finished run of the binding
game that outputs `true` ends with a log that has a collision, the verifier is
position binding with error `q(q-1)/2^(κ+1)`. -/
theorem positionBinding_of_run_collision {V : Type} [VectorCommitment V] {I : Instance V}
    (vm : VerifierModel I (byteOracle κ)) (q : Nat)
    (h : ∀ attack, ∀ p ∈ ((bindingGame vm attack).run QueryLog.empty).support, p.1 = true →
      QueryLog.hasCollision p.2) :
    PositionBinding vm q ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1)) :=
  fun attack hbud => le_trans (toOuterMeasure_true_le _ {p | QueryLog.hasCollision p.2} (h attack))
    (coupling_trace_le_collisionBound _ q hbud)

/-- The same, for a verifier whose accepted breaks, answered from a log, give a
collision of that log: an instance proves only "a conflict gives a
collision". -/
theorem positionBinding_of_log_collision {V : Type} [VectorCommitment V] {I : Instance V}
    (vm : VerifierModel I (byteOracle κ)) (q : Nat)
    (h : ∀ (L : QueryLog (byteOracle κ)) (b : Break I),
      AdaptiveComp.evalLog L (vm.verify b.cm b.first) = some true →
      AdaptiveComp.evalLog L (vm.verify b.cm b.second) = some true →
      b.first.disagrees b.second → QueryLog.hasCollision L) :
    PositionBinding vm q ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1)) := by
  classical
  refine positionBinding_of_run_collision vm q fun attack ⟨v, L⟩ hp hv => ?_
  simp only at hv
  subst hv
  have hg := (AdaptiveComp.evalLog_of_run _ _ _ hp).1
  simp only [bindingGame, AdaptiveComp.evalLog_bind] at hg
  change (AdaptiveComp.evalLog L attack).bind (fun b =>
    (AdaptiveComp.evalLog L (vm.verify b.cm b.first)).bind fun f =>
    (AdaptiveComp.evalLog L (vm.verify b.cm b.second)).bind fun s =>
    some (f && s && decide (b.first.disagrees b.second))) = some true at hg
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨b, _, f, hf, s, hs, ⟨rfl, rfl⟩, hd⟩ := hg
  exact h L b hf hs hd

/-- **The extraction game from collisions and fresh hits.** Let `E` be a
candidate extractor and `D L cm` a set of at most `c + |L|·M` digests. If every
accepted opening that contradicts `E` (commitment-time log `Lc`, final log
`Lf`) gives a collision of `Lf` or a query first answered after `Lc` with an
answer in `D Lc cm`, then `E` extracts with error
`q(q-1)/2^(κ+1) + q·(c + q·M)/2^κ`. -/
theorem extractable_of_collision_or_freshHit {V : Type} [VectorCommitment V] {I : Instance V}
    (vm : VerifierModel I (byteOracle κ)) (q c M : Nat)
    (E : QueryLog (byteOracle κ) → Commitment V → Message I)
    (D : QueryLog (byteOracle κ) → Commitment V → Finset (byteOracle κ).Range)
    (hD : ∀ L cm, (D L cm).card ≤ c + L.length * M)
    (h : ∀ (Lc Lf : QueryLog (byteOracle κ)) (cm : Commitment V) (claim : Claim I),
      Lc <:+ Lf → (∀ x y, Lc.lookup x = some y → Lf.lookup x = some y) →
      AdaptiveComp.evalLog Lf (vm.verify cm claim) = some true →
      ∀ ix ∈ claim.qs.val.zip claim.answers.toList, ix.2 ≠ (E Lc cm).get ix.1 →
      QueryLog.hasCollision Lf ∨ FreshHit Lc Lf (D Lc cm)) :
    Extractable vm q ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) + ((q * (c + q * M) : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  classical
  refine ⟨E, fun S cp op hbud => ?_⟩
  unfold extractionGame
  -- the open phase with the verification, as budgeted
  let G2 : (Commitment V × S) → AdaptiveComp (byteOracle κ) Bool :=
    fun v => op v.2 >>= fun claim => vm.verify v.1 claim
  let A : (Commitment V × S) × QueryLog (byteOracle κ) → ℝ≥0∞ :=
    fun p => ((G2 p.1).run p.2).toOuterMeasure {x | QueryLog.hasCollision x.2}
  let B : (Commitment V × S) × QueryLog (byteOracle κ) → ℝ≥0∞ :=
    fun p => ((G2 p.1).run p.2).toOuterMeasure {x | FreshHit p.2 x.2 (D p.2 p.1.1)}
  rw [PMF.bind_apply]
  calc ∑' p, (cp.run QueryLog.empty) p * _
      ≤ ∑' p, (cp.run QueryLog.empty) p * (A p + B p) := by
        refine ENNReal.tsum_le_tsum fun p => mul_le_mul_right ?_ _
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        calc _ ≤ _ := PMF.toOuterMeasure_mono _ (t := {x | QueryLog.hasCollision x.2} ∪
                {x | FreshHit p.2 x.2 (D p.2 p.1.1)}) ?_
          _ ≤ _ := MeasureTheory.measure_union_le _ _
          _ = A p + B p := by
            congr 1
            · convert og_logs (op p.1.2) (fun claim => vm.verify p.1.1 claim) _ p.2
                (fun l => QueryLog.hasCollision l) using 2
            · convert og_logs (op p.1.2) (fun claim => vm.verify p.1.1 claim) _ p.2
                (fun l => FreshHit p.2 l (D p.2 p.1.1)) using 2
        rintro x ⟨hx, hsupp⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
        obtain ⟨hev, hpre⟩ := AdaptiveComp.evalLog_of_run _ p.2 x hsupp
        have hsuf := run_suffix _ p.2 x hsupp
        rw [hx, AdaptiveComp.evalLog_bind, opt_bind_eq_some] at hev
        obtain ⟨cl, _, hev⟩ := hev
        rw [AdaptiveComp.evalLog_bind, opt_bind_eq_some] at hev
        obtain ⟨ok, hok, hev⟩ := hev
        rw [AdaptiveComp.evalLog_pure, opt_pure_eq, Bool.and_eq_true, decide_eq_true_eq] at hev
        obtain ⟨rfl, ix, hix, hne⟩ := hev
        exact h _ _ _ _ hsuf hpre hok ix hix hne
    _ = ∑' p, (cp.run QueryLog.empty) p * A p + ∑' p, (cp.run QueryLog.empty) p * B p := by
        simp_rw [mul_add]; exact ENNReal.tsum_add
    _ ≤ (q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) + ((q * (c + q * M) : ℕ) : ℝ≥0∞) / 2 ^ κ := by
        gcongr
        · have hG := coupling_trace_le_collisionBound _ q hbud
          refine le_of_eq_of_le ?_ hG
          change _ = ((cp.bind fun p => op p.2 >>= fun claim => vm.verify p.1 claim).run _).toOuterMeasure _
          rw [AdaptiveComp.run_bind, PMF.toOuterMeasure_bind_apply]
        · have hcard : Fintype.card (byteOracle κ).Range = 2 ^ κ := by
            show Fintype.card (List.Vector Bool κ) = 2 ^ κ
            rw [Fintype.card_congr (Equiv.vectorEquivFin Bool κ), Fintype.card_fun,
              Fintype.card_fin, Fintype.card_bool]
          calc ∑' p, (cp.run QueryLog.empty) p * B p
              ≤ ∑' p, (cp.run QueryLog.empty) p * (((q * (c + q * M) : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
                refine ENNReal.tsum_le_tsum fun p => ?_
                by_cases hp : p ∈ (cp.run QueryLog.empty).support
                · refine mul_le_mul_right ?_ _
                  have hb := run_freshHit_le p.2 (D p.2 p.1.1) q (G2 p.1) p.2 (fun _ _ h => h)
                    (fun ⟨x, d, h0, h1, _⟩ => by rw [h0] at h1; cases h1) ?_
                  · refine hb.trans ?_
                    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_mul]
                    have H : (q - p.2.length) * (D p.2 p.1.1).card ≤ q * (c + q * M) := by
                      rcases le_or_gt p.2.length q with hl | hl
                      · exact Nat.mul_le_mul (Nat.sub_le _ _) ((hD _ _).trans (Nat.add_le_add_left
                          (Nat.mul_le_mul_right _ hl) _))
                      · rw [Nat.sub_eq_zero_of_le hl.le, zero_mul]; exact Nat.zero_le _
                    exact ENNReal.div_le_div_right (by exact_mod_cast H) _
                  · intro y hy
                    apply hbud
                    change y ∈ ((cp.bind fun p => op p.2 >>= fun claim => vm.verify p.1 claim).run _).support
                    rw [AdaptiveComp.run_bind, PMF.mem_support_bind_iff]
                    exact ⟨p, hp, hy⟩
                · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, zero_mul, zero_mul]
            _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end LazyOracle
