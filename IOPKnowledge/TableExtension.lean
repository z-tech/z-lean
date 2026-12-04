import IOPKnowledge.RoundDegree
import Mathlib.Tactic

/-! A Boolean table and its multilinear extension. The same affine-coordinate
law supplies both coefficients for the honest prover and the verifier's
degree bound, without choosing an interpolation set in the scalar field. -/
namespace IOPKnowledge.TableExtension
open RoundDegree

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

def bitsF (b : I → Fin 2) : I → F := fun i => ((b i : ℕ) : F)
def eqPoly (τ x : I → F) : F := ∏ i, (τ i * x i + (1 - τ i) * (1 - x i))
def mleEval (T : (I → Fin 2) → F) (x : I → F) : F := ∑ b, T b * eqPoly (bitsF b) x

theorem bit_eq_bit (x y : Fin 2) :
    ((x : ℕ) : F) * ((y : ℕ) : F) + (1 - ((x : ℕ) : F)) * (1 - ((y : ℕ) : F)) =
      if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> simp

/-- `eq` on two cube points is the indicator of equality -/
theorem eqPoly_bits (b b' : I → Fin 2) :
    eqPoly (bitsF (F := F) b) (bitsF b') = if b = b' then 1 else 0 := by
  unfold eqPoly bitsF
  simp_rw [bit_eq_bit]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- `mleEval T` interpolates `T` on the cube -/
theorem mleEval_bits (T : (I → Fin 2) → F) (b : I → Fin 2) :
    mleEval T (bitsF b) = T b := by
  unfold mleEval
  simp_rw [eqPoly_bits, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem eqPoly_comm (τ X : I → F) : eqPoly τ X = eqPoly X τ := by
  unfold eqPoly
  exact Finset.prod_congr rfl fun i _ => by ring

/-- `Σ_b eq(τ, b)·T(b) = T̃(τ)` -/
theorem sum_eq_mleEval_comm (T : (I → Fin 2) → F) (τ : I → F) :
    ∑ b : I → Fin 2, eqPoly τ (bitsF b) * T b = mleEval T τ := by
  unfold mleEval
  exact Finset.sum_congr rfl fun b _ => by rw [eqPoly_comm, mul_comm]

/-- `f` is affine in coordinate `j` -/
def Aff (f : (I → F) → F) (j : I) : Prop :=
  ∀ (X : I → F) (y : F), f (Function.update X j y) =
    f (Function.update X j 0) + y * (f (Function.update X j 1) - f (Function.update X j 0))

theorem eqPoly_update (τ X : I → F) (j : I) (y : F) :
    eqPoly τ (Function.update X j y) = (τ j * y + (1 - τ j) * (1 - y)) *
      ∏ i ∈ Finset.univ.erase j, (τ i * X i + (1 - τ i) * (1 - X i)) := by
  unfold eqPoly
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem aff_eqPoly (τ : I → F) (j : I) : Aff (eqPoly τ) j := by
  intro X y
  rw [eqPoly_update, eqPoly_update, eqPoly_update]
  ring

theorem aff_mleEval (T : (I → Fin 2) → F) (j : I) : Aff (mleEval T) j := by
  intro X y
  unfold mleEval
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [aff_eqPoly (bitsF b) j X y]
  ring

theorem Aff.degree {f : (I → F) → F} {j : I} (hf : Aff f j) (x : I → F) :
    Deg 1 (fun y => f (Function.update x j y)) := by
  let a := f (Function.update x j 0)
  let slope := f (Function.update x j 1) - a
  have eq : (fun y => f (Function.update x j y)) = (fun y => a + slope*y) :=
    funext fun y => (hf x y).trans (by simp [a, slope, mul_comm])
  rw [eq]
  exact Deg.add ((Deg.const a).mono (by omega)) (Deg.const_mul slope Deg.id)

theorem Aff.round {n : ℕ} {f : (Fin n → F) → F} {j : Fin n} (hf : Aff f j)
    (r : Fin n → F) (y : F) (b : Fin n → Fin 2) :
    f (roundPt j.val r y b) = f (roundPt j.val r 0 b) +
      y * (f (roundPt j.val r 1 b) - f (roundPt j.val r 0 b)) := by
  have line (t : F) : Function.update (roundPt j.val r 0 b) j t = roundPt j.val r t b := by
    funext i
    by_cases eq : i = j
    · subst i; simp [roundPt]
    · have ne : i.val ≠ j.val := fun h => eq (Fin.ext h)
      simp [roundPt, Function.update_of_ne eq, ne]
  simpa only [line] using hf (roundPt j.val r 0 b) y

end IOPKnowledge.TableExtension
