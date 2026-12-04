import IOPKnowledge.RoundDegree
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-! Coefficients of one R1CS sumcheck round. Each table is affine in the
current challenge. The linear functional can sum any selected rows, assign
weights, or evaluate a single row. An independent cubic mask adds its own
coefficients to the transmitted ones. -/
namespace IOPKnowledge.CubicConstraint

variable {F I : Type*} [Field F]

abbrev Table (I F : Type*) := F → I → F

def Affine (f : Table I F) : Prop := ∀ y i, f y i = f 0 i + y * (f 1 i - f 0 i)

def sumOn [Fintype I] (p : I → Prop) [DecidablePred p] : (I → F) →ₗ[F] F where
  toFun f := ∑ i, if p i then f i else 0
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]

def delta (f : Table I F) := f 1 - f 0

def coefficients (sum : (I → F) →ₗ[F] F) (E A B C : Table I F) : F × F × F :=
  (sum (E 0 * (A 0 * B 0 + C 0)),
   sum (delta E * delta A * B 0 + delta E * A 0 * delta B +
     E 0 * delta A * delta B + delta E * delta C),
   sum (delta E * delta A * delta B))

theorem representation (sum : (I → F) →ₗ[F] F) {E A B C : Table I F}
    (he : Affine E) (ha : Affine A) (hb : Affine B) (hc : Affine C) :
    ∃ linear : F, ∀ y, sum (E y * (A y * B y + C y)) =
      (coefficients sum E A B C).1 + linear*y +
      (coefficients sum E A B C).2.1*y^2 + (coefficients sum E A B C).2.2*y^3 := by
  let l := delta E * (A 0 * B 0 + C 0) + E 0 * (delta A * B 0 + A 0 * delta B + delta C)
  refine ⟨sum l, fun y => ?_⟩
  have expand : E y * (A y * B y + C y) =
      E 0 * (A 0 * B 0 + C 0) + y • l +
      y^2 • (delta E * delta A * B 0 + delta E * A 0 * delta B +
        E 0 * delta A * delta B + delta E * delta C) +
      y^3 • (delta E * delta A * delta B) := by
    funext i
    simp only [l, delta, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [he y i, ha y i, hb y i, hc y i]
    ring
  rw [expand]
  simp only [coefficients, map_add, map_smul, smul_eq_mul]
  ring

end IOPKnowledge.CubicConstraint
