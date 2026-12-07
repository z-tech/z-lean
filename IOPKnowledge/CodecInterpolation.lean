import IOPKnowledge.RoundCodec
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Lagrange

/-! Recover a compressed message from evaluations at a sufficiently large
set of distinct challenges. This holds for every degree and characteristic. -/
namespace IOPKnowledge.RoundCodec
open Polynomial
variable {F : Type*} [Field F] {d : ℕ}

def coefficients (run : F) (m : Msg F d) : Fin (d+2) → F :=
  Fin.cons m.c0 (Fin.cons (run - 2*m.c0 - ∑ i, m.hi i) m.hi)

theorem eval_coefficients [DecidableEq F] (run : F) (m : Msg F d) (x : F) :
    (ofFn (d+2) (coefficients run m)).eval x = decode run m x := by
  rw [ofFn_eq_sum_monomial]
  simp [eval_finsetSum, eval_monomial, coefficients, Fin.sum_univ_succ, decode, add_assoc, sub_mul, Finset.sum_mul]

theorem eq_of_samples (run : F) (samples : Finset F) (enough : d+2 ≤ samples.card)
    {m n : Msg F d} (same : ∀ x ∈ samples, decode run m x = decode run n x) : m = n := by
  classical
  have bound (x : Msg F d) : (ofFn (d+2) (coefficients run x)).degree < samples.card :=
    (ofFn_degree_lt _).trans_le (by exact_mod_cast enough)
  have eq := injective_ofFn _ (eq_of_degrees_lt_of_eval_finset_eq samples (bound m) (bound n)
    (fun x hx => by simpa only [eval_coefficients] using same x hx))
  obtain ⟨c,h⟩ := m
  obtain ⟨c',h'⟩ := n
  have constant : c = c' := congrFun eq 0
  have high : h = h' := funext fun i => congrFun eq i.succ.succ
  cases constant
  cases high
  rfl

end IOPKnowledge.RoundCodec
