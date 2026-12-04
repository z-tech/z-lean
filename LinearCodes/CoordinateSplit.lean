import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators

namespace LinearCodes.CoordinateSplit
variable {S P X : Type*} (layout : S ⊕ P ≃ X)
variable (F : Type*) [Field F]

/-- View an indexed vector as its source and padding coordinates. -/
def split : (X → F) ≃ₗ[F] (S → F) × (P → F) :=
  (LinearEquiv.funCongrLeft F F layout).trans (LinearEquiv.sumArrowLequivProdArrow _ _ F F)

variable {F}
theorem atSource (s : S → F) (p : P → F) (i : S) :
    (split layout F).symm (s,p) (layout (.inl i)) = s i := by
  change Sum.elim s p (layout.symm (layout _)) = _
  simp

theorem atPad (s : S → F) (p : P → F) (i : P) :
    (split layout F).symm (s,p) (layout (.inr i)) = p i := by
  change Sum.elim s p (layout.symm (layout _)) = _
  simp

theorem sum_coords {M : Type*} [AddCommMonoid M] [Fintype S] [Fintype P] [Fintype X] (f : X → M) :
    ∑ i, f i = (∑ s, f (layout (.inl s))) + ∑ p, f (layout (.inr p)) := by
  rw [← layout.sum_comp, Fintype.sum_sum_type]

end LinearCodes.CoordinateSplit
