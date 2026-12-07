import IOPKnowledge.Stage.Examples.SumcheckMv
import CompPoly.Multivariate.MvPolyEquiv.Eval

/-! # Example: sumcheck for `CMvPolynomial`

The sumcheck IOP for CompPoly's computable `CMvPolynomial` (z-lean SumcheckProtocol's
representation), through CompPoly's `fromCMvPolynomial` with `eval_equiv` and `degreeOf_equiv`. -/
open CPoly

namespace StageExamples.SumcheckCMv
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
  (P : CMvPolynomial (m+1) F) (hd : ∀ i, P.degreeOf i ≤ d)

def oracle : Sumcheck.Oracle F m d :=
  SumcheckMv.oracle (fromCMvPolynomial P) (fun i => by
    rw [← congrFun (degreeOf_equiv (S := F) (p := P)) i]; exact hd i)
omit [Fintype F] in
/-- the claimed sum is the hypercube sum of the computable polynomial's evaluation -/
theorem total_eq : (oracle P hd).total = ∑ b : Fin (m+1) → Bool, P.eval (fun i => SumcheckMv.bit (b i)) := by
  rw [oracle, SumcheckMv.total_eq]; simp only [eval_equiv]

def knowledge := Sumcheck.knowledge (oracle P hd)

theorem complete_hypercube : (Sumcheck.author (oracle P hd)).toIOP.Complete
    (fun v _ => v = ∑ b : Fin (m+1) → Bool, P.eval (fun i => SumcheckMv.bit (b i))) := by
  rw [← total_eq P hd]; exact Sumcheck.complete _

end
end StageExamples.SumcheckCMv
