import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-!
# Round agreement core (Mathlib only)

The light, protocol-neutral counting core behind one-round sumcheck-style claim reductions:

> two distinct univariate polynomials whose difference has degree `≤ d` agree on at most `d`
> points of a finite field (`card_agree_le_poly`),

together with the packaging used by round certificates: round functions presented as evaluations of
degree-bounded polynomials, different endpoint sums, and a nonzero-slope affine line.

This module imports **only Mathlib**: no CompPoly, no `SumcheckProtocol`, no `IOPContract`. The
representation adapter from z-lean's `CMvPolynomial` sumcheck messages lives separately in
`SumcheckProtocol.Properties.Lemmas.AgreementBridge`. The namespace
`IOPKnowledge.RoundReduction` is kept so existing names stay stable.
-/

namespace IOPKnowledge.RoundReduction

open Polynomial Finset

variable {F : Type*} [Field F]

/-- **Agreement count (root counting).** If `p ≠ q` and `p - q` has `natDegree ≤ d`, then any set of
challenges on which `p` and `q` agree has at most `d` elements. -/
theorem card_agree_le_poly [Fintype F] (p q : F[X]) (d : ℕ) (hne : p ≠ q)
    (hd : (p - q).natDegree ≤ d) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ a, event a → p.eval a = q.eval a) :
    (univ.filter event).card ≤ d := by
  classical
  have hne' : p - q ≠ 0 := sub_ne_zero.mpr hne
  calc (univ.filter event).card
      ≤ (p - q).roots.toFinset.card := by
        refine Finset.card_le_card fun a ha => ?_
        rw [Multiset.mem_toFinset, mem_roots hne', IsRoot.def, eval_sub,
          hagree a (mem_filter.mp ha).2, sub_self]
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := card_roots' _
    _ ≤ d := hd

/-- **Difference polynomial of two round functions.** If `h`, `g : F → F` are evaluations of
polynomials of `natDegree ≤ d`, there is one polynomial `D` of `natDegree ≤ d` with
`D(Y) = h(Y) − g(Y)`, nonzero as soon as the endpoint sums differ. -/
theorem diff_poly (h g : F → F) (d : ℕ)
    (hh : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, h Y = p.eval Y)
    (hg : ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g Y = q.eval Y) :
    ∃ D : F[X], D.natDegree ≤ d ∧ (∀ Y, D.eval Y = h Y - g Y) ∧
      (h 0 + h 1 ≠ g 0 + g 1 → D ≠ 0) := by
  obtain ⟨p, hp, hpe⟩ := hh
  obtain ⟨q, hq, hqe⟩ := hg
  refine ⟨p - q, (natDegree_sub_le p q).trans (max_le hp hq), fun Y => by
    rw [eval_sub, hpe, hqe], fun hsum hD => hsum ?_⟩
  have hpq : p = q := sub_eq_zero.mp hD
  rw [hpe 0, hpe 1, hqe 0, hqe 1, hpq]

/-- **Round agreement (sumcheck form).** Two round functions of degree `≤ d` with different endpoint
sums `h 0 + h 1 ≠ g 0 + g 1` agree on at most `d` challenges of `F`. -/
theorem card_agree_le_of_endpoints [Fintype F] (h g : F → F) (d : ℕ)
    (hh : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, h Y = p.eval Y)
    (hg : ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g Y = q.eval Y)
    (hsum : h 0 + h 1 ≠ g 0 + g 1) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ Y, event Y → h Y = g Y) :
    (univ.filter event).card ≤ d := by
  obtain ⟨p, hp, hpe⟩ := hh
  obtain ⟨q, hq, hqe⟩ := hg
  refine card_agree_le_poly p q d
    (fun hpq => hsum (by rw [hpe 0, hpe 1, hqe 0, hqe 1, hpq]))
    ((natDegree_sub_le p q).trans (max_le hp hq)) event ?_
  intro Y hY
  rw [← hpe, ← hqe]
  exact hagree Y hY

/-- **Line with nonzero slope.** `ε ↦ ε·a + b` with `a ≠ 0` takes any value at most once. -/
theorem card_affine_eq_le_one [Fintype F] (a b c : F) (ha : a ≠ 0) (event : F → Prop)
    [DecidablePred event] (hroot : ∀ ε, event ε → ε * a + b = c) :
    (univ.filter event).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  have hx' := hroot x (mem_filter.mp hx).2
  have hy' := hroot y (mem_filter.mp hy).2
  exact mul_right_cancel₀ ha (add_right_cancel (hx'.trans hy'.symm))

end IOPKnowledge.RoundReduction
