import Mathlib.LinearAlgebra.Pi
import LinearCodes.SuffixMask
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

/-- An embedded set of coordinates supports the whole sum if its complement
vanishes. This works for arbitrary noncontiguous layouts. -/
theorem sum_supported {I X M : Type*} [Fintype I] [Fintype X] [AddCommMonoid M]
    (e : I ↪ X) (v : X → M) (outside : ∀ x, (∀ i, e i ≠ x) → v x = 0) :
    ∑ x, v x = ∑ i, v (e i) := by
  classical
  rw [← Finset.sum_map]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  exact outside x (fun i hi => hx (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩))

/-- Subtracting the encoded padding leaves only the coordinates outside the pad image. -/
theorem cancel_image {I X : Type*} [Fintype I] [Fintype X] (e : I ↪ X)
    (v v' g : X → F) (p p' : I → F) (inside : ∀ i, v (e i) = p i ∧ v' (e i) = p' i)
    (outside : ∀ x, (∀ i, e i ≠ x) → v x = v' x) :
    (∑ x, v x * g x) - ∑ i, p i * g (e i) = (∑ x, v' x * g x) - ∑ i, p' i * g (e i) := by
  have h := sum_supported e (fun x => (v x - v' x) * g x)
    (fun x hx => by rw [outside x hx, sub_self, zero_mul])
  simp only [fun i => (inside i).1, fun i => (inside i).2, sub_mul, Finset.sum_sub_distrib] at h
  linear_combination h

/-- Sum on the same finite window in either coordinate system. Both ends are
allowed to overhang, including a window lying entirely outside the vector. -/
theorem sum_window {M : Type*} [AddCommMonoid M] (n w off : ℕ) (f : Fin n → Fin w → M) :
    (∑ i : Fin n, if h : off ≤ i.val ∧ i.val < off+w then f i ⟨i.val-off, by omega⟩ else 0) =
    ∑ j : Fin w, if h : off+j.val < n then f ⟨off+j.val,h⟩ j else 0 := by
  let entries (i : Fin n) (j : Fin w) := if i.val = off+j.val then f i j else 0
  have left (i : Fin n) : (∑ j, entries i j) =
      (if h : off ≤ i.val ∧ i.val < off+w then f i ⟨i.val-off, by omega⟩ else 0) := by
    by_cases h : off ≤ i.val
    · have eq (j : Fin w) : i.val = off+j.val ↔ j.val = i.val-off := by omega
      simp only [entries, eq, SuffixMask.sum_ite_val_eq]
      split_ifs <;> first | rfl | omega
    · simp [entries, h, show ∀ j : Fin w, i.val ≠ off+j.val by intro j; omega]
  simp_rw [← left]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => SuffixMask.sum_ite_val_eq _ _

end LinearCodes.CoordinateSplit
