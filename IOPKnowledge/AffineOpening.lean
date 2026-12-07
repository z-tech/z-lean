import IOPKnowledge.RoundReduction
import Mathlib.Tactic.LinearCombination

/-! A common random scalar blinds any number of linear measurements.
Each oracle projects its nearby words to the scalar used by the verifier. -/
namespace IOPKnowledge.AffineOpening
open Finset
variable {F : Type} [Field F] [Fintype F]

structure Observation (F : Type) where
  base : F → Prop
  read : F → F → Prop

open Classical in
/-- A good pair fixes one affine function before the challenge. For a bad pair
at most `error` challenges have any opening at all. -/
structure Certificate (o : Observation F) (error : ℕ) : Prop where
  goodOrFew :
    (∃ a b, o.base b ∧ ∀ t v, o.read t v → v = a + t*b) ∨
    (univ.filter fun t => ∃ v, o.read t v).card ≤ error

def Observation.add (left right : Observation F) : Observation F where
  base v := ∃ a b, left.base a ∧ right.base b ∧ a + b = v
  read t v := ∃ a b, left.read t a ∧ right.read t b ∧ a + b = v

open Classical in
theorem Certificate.add {left right : Observation F} {e f : ℕ}
    (hl : Certificate left e) (hr : Certificate right f) :
    Certificate (left.add right) (max e f) := by
  constructor
  rcases hl.goodOrFew with ⟨a,b,hb,leq⟩ | few
  · rcases hr.goodOrFew with ⟨c,d,hd,req⟩ | few
    · exact Or.inl ⟨a+c, b+d, ⟨b,d,hb,hd,rfl⟩, fun t _ ⟨u,v,hu,hv,he⟩ => by
        rw [← he, leq t u hu, req t v hv]; ring⟩
    · right
      apply le_trans (card_le_card _) (few.trans (le_max_right _ _))
      exact fun t ht => mem_filter.mpr ⟨mem_univ _, by
        obtain ⟨_,u,v,_,hv,_⟩ := (mem_filter.mp ht).2
        exact ⟨v,hv⟩⟩
  · right
    apply le_trans (card_le_card _) (few.trans (le_max_left _ _))
    exact fun t ht => mem_filter.mpr ⟨mem_univ _, by
      obtain ⟨_,u,v,hu,_,_⟩ := (mem_filter.mp ht).2
      exact ⟨u,hu⟩⟩

open Classical in
theorem Certificate.count {o : Observation F} {error : ℕ} (h : Certificate o error)
    (mask value : F) (bad : ¬ o.base value) :
    (univ.filter fun t => o.read t (mask+t*value)).card ≤ max error 1 := by
  rcases h.goodOrFew with ⟨a,b,hb,unique⟩ | few
  · apply le_trans _ (le_max_right _ _)
    apply card_le_one.mpr
    intro s hs t ht
    have hs' := unique _ _ (mem_filter.mp hs).2
    have ht' := unique _ _ (mem_filter.mp ht).2
    have prod : (s-t)*(value-b) = 0 := by linear_combination hs' - ht'
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr fun e => bad (e ▸ hb)))
  · apply le_trans (card_le_card _) (few.trans (le_max_left _ _))
    exact fun t ht => mem_filter.mpr ⟨mem_univ _, _, (mem_filter.mp ht).2⟩

end IOPKnowledge.AffineOpening
