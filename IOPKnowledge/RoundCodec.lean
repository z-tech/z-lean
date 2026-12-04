import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Compressed round-message codec (characteristic-independent)

A degree-`(d+1)` round polynomial `h` with `h 0 + h 1 = run` is sent without its linear
coefficient: the message `Msg F d` carries `c0` and the coefficients of `Y^2, …, Y^(d+1)`, and
`decode run m` recovers `c1 = run - 2 c0 - Σ hi`. Over any field: `decode_endpoints` (the decoded
function has endpoint sum `run` for every message), `decode_poly` (it is a polynomial of
`natDegree ≤ d + 1`), `decode_honest` / `decode_of_rep` (honest messages decode to the true round
function).
-/

namespace IOPKnowledge.RoundCodec
open Polynomial

variable {F : Type*} [Field F]

/-- A compressed degree-`(d+1)` round message: the constant coefficient and the coefficients of
degrees `2, …, d+1`. The linear coefficient is not sent; it is recovered from the running claim. -/
structure Msg (F : Type*) (d : ℕ) where
  c0 : F
  hi : Fin d → F

/-- The round function the verifier reconstructs from the running claim `run`. -/
def decode {d : ℕ} (run : F) (m : Msg F d) (Y : F) : F :=
  m.c0 + (run - 2 * m.c0 - ∑ i, m.hi i) * Y + ∑ i, m.hi i * Y ^ (i.val + 2)

theorem decode_endpoints {d : ℕ} (run : F) (m : Msg F d) :
    decode run m 0 + decode run m 1 = run := by
  simp only [decode]
  have h0 : ∀ i : Fin d, m.hi i * (0 : F) ^ (i.val + 2) = 0 := fun i => by simp
  simp only [h0, Finset.sum_const_zero, one_pow, mul_one, mul_zero, add_zero]
  ring

theorem decode_poly {d : ℕ} (run : F) (m : Msg F d) :
    ∃ p : F[X], p.natDegree ≤ d + 1 ∧ ∀ Y, decode run m Y = p.eval Y := by
  refine ⟨C m.c0 + C (run - 2 * m.c0 - ∑ i, m.hi i) * X + ∑ i, C (m.hi i) * X ^ (i.val + 2),
    ?_, fun Y => by simp [decode, eval_finsetSum]⟩
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · rw [natDegree_C]; omega
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
  · refine (natDegree_sum_le_of_forall_le _ _ fun i _ => ?_)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Honest reconstruction: for the true round function `h Y = Σ_e c_e Y^e` of degree `≤ d+1`,
decoding the compressed honest message against the true running claim `h 0 + h 1` gives `h`. -/
theorem decode_honest {d : ℕ} (c : Fin (d + 2) → F) (Y : F) :
    decode ((∑ e, c e * (0 : F) ^ (e : ℕ)) + ∑ e, c e * (1 : F) ^ (e : ℕ))
      (⟨c 0, fun i => c i.succ.succ⟩ : Msg F d) Y = ∑ e, c e * Y ^ (e : ℕ) := by
  simp only [decode, Fin.sum_univ_succ, one_pow, mul_one, pow_zero, Fin.val_zero, Fin.val_succ,
    zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero]
  ring

/-- Representation form of `decode_honest`: if `h` has the transmitted coefficients `c0` and
`hi` and some linear coefficient `c1`, and `run = h 0 + h 1`, then decoding against `run` gives
`h` itself. -/
theorem decode_of_rep {d : ℕ} (run : F) (m : Msg F d) (h : F → F) (c1 : F)
    (hh : ∀ Y, h Y = m.c0 + c1 * Y + ∑ i, m.hi i * Y ^ (i.val + 2))
    (hrun : run = h 0 + h 1) (Y : F) : decode run m Y = h Y := by
  have h0 : ∀ i : Fin d, m.hi i * (0 : F) ^ (i.val + 2) = 0 := fun i => by simp
  rw [hrun, hh 0, hh 1, hh Y]
  simp only [decode, h0, Finset.sum_const_zero, one_pow, mul_one, mul_zero, add_zero]
  ring

end IOPKnowledge.RoundCodec
