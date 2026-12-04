import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Basic

namespace IOPKnowledge.MaskCoordinates

/-- Split a flat coin vector into fixed-width rows. The wire width is the left factor. -/
def blocks (width rows : ℕ) (F : Type*) : (Fin (width*rows) → F) ≃ (Fin rows → Fin width → F) :=
  (((finCongr (Nat.mul_comm width rows)).trans finProdFinEquiv.symm).arrowCongr (Equiv.refl F)).trans
    (Equiv.curry (Fin rows) (Fin width) F)

theorem blocks_apply {width rows : ℕ} {F : Type*} (v : Fin (width*rows) → F)
    (r : Fin rows) (c : Fin width) :
    blocks width rows F v r c = v ⟨width*r.val+c.val, by
      have h := (finProdFinEquiv (r,c)).isLt
      change c.val + width*r.val < rows*width at h
      simpa only [Nat.add_comm, Nat.mul_comm] using h⟩ := by
  apply congrArg v
  apply Fin.ext
  exact Nat.add_comm _ _

/-- When the side coordinates are disclosed unchanged, adding any function of them to the
other coordinates is an invertible change of mask variables, including over infinite groups. -/
def shear {A B : Type*} [AddGroup A] (shift : B → A) : (A × B) ≃ (A × B) where
  toFun p := (p.1 + shift p.2, p.2)
  invFun p := (p.1 - shift p.2, p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl

end IOPKnowledge.MaskCoordinates
