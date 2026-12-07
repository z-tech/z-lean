import IOPKnowledge.RoundDegree
import IOPKnowledge.RoundReduction

/-! A degree-bounded sum claim folded through a code with a unique nearby message. -/
namespace IOPKnowledge.EncodedFold
open IOPContract Finset
variable {F W V U : Type} [Field F] [Fintype F]

/-- One code-folding step. `NearAfter` refers to the oracle obtained from the original word
and the actual challenge, so the verifier and the decoded witness use the same fold. -/
structure Code (F W V U : Type) [Fintype F] (e : ℕ) where
  nearBefore : W → V → Prop
  nearAfter : W → F → U → Prop
  fold : F → V → U
  preserves : ∀ w v, nearBefore w v → ∀ t, nearAfter w t (fold t v)
  unique : ∀ w t u u', nearAfter w t u → nearAfter w t u' → u = u'
  far : ∀ w, (¬ ∃ v, nearBefore w v) →
    (letI := Classical.decPred (fun t => ∃ u, nearAfter w t u); (univ.filter fun t => ∃ u, nearAfter w t u).card ≤ e)

open Classical in
/-- A fixed parent word is either far from the code, or its folded witness is uniquely determined.
In the latter case a false sum claim needs agreement between two distinct low-degree polynomials. -/
theorem count {e d : ℕ} (code : Code F W V U e) (word : W)
    (value : V → F) (next : F → U → F) (run : F) (sent : F → F)
    (degree : ∀ v, RoundDegree.Deg d (fun t => next t (code.fold t v)))
    (endpoints : ∀ v, next 0 (code.fold 0 v) + next 1 (code.fold 1 v) = value v)
    (sentDegree : RoundDegree.Deg d sent) (sentEndpoints : sent 0 + sent 1 = run)
    (invalid : ¬ ∃ v, code.nearBefore word v ∧ value v = run) :
    (univ.filter fun t => ∃ u, code.nearAfter word t u ∧ next t u = sent t).card ≤ max e d := by
  by_cases near : ∃ v, code.nearBefore word v
  · obtain ⟨v, hv⟩ := near
    apply le_trans _ (le_max_right e d)
    apply RoundReduction.card_agree_le_of_endpoints _ sent d (degree v) sentDegree
    · rw [endpoints v, sentEndpoints]; exact fun h => invalid ⟨v, hv, h⟩
    · rintro t ⟨u, hu, he⟩
      rwa [← code.unique word t u _ hu (code.preserves word v hv t)]
  · apply le_trans _ ((code.far word near).trans (le_max_left e d))
    apply card_le_card
    intro t ht
    obtain ⟨u, hu, _⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, u, hu⟩

end IOPKnowledge.EncodedFold
