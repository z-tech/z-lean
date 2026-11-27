import SumcheckProtocol.Properties.Lemmas.SoundnessLemmas
import IOPKnowledge.Conditioning

/-!
# Reusable one-round sumcheck claim reduction

A protocol-neutral, characteristic-independent component for the per-round security certificate a
sumcheck-style protocol needs:

> **If the incoming claim is false, the probability that the outgoing claim becomes true is at most
> `d / |F|`** (`round_reduction_prob`),

for a fresh uniform challenge over the **entire** field (zero included). The inputs are exactly the
ingredients a round certificate exposes:

* `h : F → F` — the prefix-fixed *true* round function;
* `g : F → F` — the *decoded* prover message;
* degree bounds `h, g ≤ d` (as Mathlib polynomials);
* the endpoint-sum identities `h 0 + h 1` vs `g 0 + g 1` — the incoming claim is false exactly when
  they differ;
* the outgoing claim `event : F → Bool`, which can only hold where `h` and `g` agree.

It does **not** require acceptance of the remaining transcript — which is why the top-level
`SumcheckProtocol` transcript-soundness theorem is not the right interface for a *local* round
certificate. The narrow import boundary is `SoundnessLemmas` (for the shared agreement core
`agreement_set_card_le`, the same lemma z-lean's own per-round soundness consumes) and
`IOPKnowledge.Conditioning` (for `prob`). No prover, transcript or mask development is imported.
-/

namespace IOPKnowledge.RoundReduction

open Polynomial Finset IOPContract

/-! ## 1. Agreement adapter: Mathlib `F[X]` → z-lean sumcheck message -/

variable {F : Type} [Field F]

section Adapter
variable [Fintype F] [DecidableEq F]

/-- A Mathlib univariate polynomial as a z-lean sumcheck message. -/
noncomputable def message (p : F[X]) : CPoly.CMvPolynomial 1 F :=
  CPoly.toCMvPolynomial ((MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm p)

omit [Fintype F] in
@[simp] theorem nextClaim_message (p : F[X]) (a : F) :
    nextClaim a (message p) = p.eval a := by
  simp only [nextClaim, message, CPoly.eval_equiv,
    CPoly.fromCMvPolynomial_toCMvPolynomial]
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv_symm

/-- **Agreement count through z-lean's `agreement_set_card_le`.** Two distinct polynomials of
difference-degree `≤ d` agree on at most `d` challenges — using the shared sumcheck agreement core
without constructing a prover or requiring transcript acceptance. -/
theorem card_agree_le (p q : F[X]) (d : ℕ) (hne : p ≠ q)
    (hd : (p - q).natDegree ≤ d) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ a, event a → p.eval a = q.eval a) :
    (univ.filter event).card ≤ d := by
  have hmsg : message p ≠ message q := by
    intro h
    have he := congrArg CPoly.fromCMvPolynomial h
    simp only [message, CPoly.fromCMvPolynomial_toCMvPolynomial] at he
    exact hne (AlgEquiv.injective _ he)
  have hdeg : MvPolynomial.degreeOf (0 : Fin 1)
      (differencePoly (message p) (message q)) ≤ d := by
    simp only [differencePoly, message, CPoly.fromCMvPolynomial_toCMvPolynomial, ← map_sub]
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    have hc := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_uniqueAlgEquiv_symm] at hc
    exact (Polynomial.le_natDegree_of_ne_zero hc).trans hd
  refine le_trans (Finset.card_le_card ?_) (agreement_set_card_le _ _ d hmsg hdeg)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, by
    simpa only [nextClaim_message] using hagree a (mem_filter.mp ha).2⟩

end Adapter

/-! ## 2. Round agreement from round functions and endpoint sums -/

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
theorem card_agree_le_of_endpoints [Fintype F] [DecidableEq F] (h g : F → F) (d : ℕ)
    (hh : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, h Y = p.eval Y)
    (hg : ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g Y = q.eval Y)
    (hsum : h 0 + h 1 ≠ g 0 + g 1) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ Y, event Y → h Y = g Y) :
    (univ.filter event).card ≤ d := by
  classical
  obtain ⟨p, hp, hpe⟩ := hh
  obtain ⟨q, hq, hqe⟩ := hg
  apply card_agree_le p q d
    (fun hpq => hsum (by rw [hpe 0, hpe 1, hqe 0, hqe 1, hpq]))
    ((natDegree_sub_le p q).trans (max_le hp hq)) event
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

/-! ## 3. Probability adapter and the round-reduction bound -/

open IOPKnowledge.Conditioning in
/-- **Probability from a fiber count** (the proved prob adapter): a fresh full-field challenge takes
an event with at most `d` solutions with probability at most `d / |F|`. -/
theorem prob_le_of_card [Fintype F] (event : F → Bool) (d : ℕ)
    (h : (univ.filter fun Y => event Y = true).card ≤ d) :
    prob event ≤ (d : ℚ) / Fintype.card F := by
  rw [prob_fiber_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- **Round reduction (probability form).** If the incoming claim is false — the endpoint sums of
the true round function `h` and the decoded message `g` differ — then over a fresh uniform challenge
`Y ∈ F` (zero included) the outgoing claim `event` (which forces `h Y = g Y`) holds with probability
at most `d / |F|`, where `d` bounds the degree of both round functions. Protocol-neutral and
characteristic-independent. -/
theorem round_reduction_prob [Fintype F] [DecidableEq F] (h g : F → F) (d : ℕ)
    (hh : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, h Y = p.eval Y)
    (hg : ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g Y = q.eval Y)
    (hsum : h 0 + h 1 ≠ g 0 + g 1) (event : F → Bool)
    (hagree : ∀ Y, event Y = true → h Y = g Y) :
    prob event ≤ (d : ℚ) / Fintype.card F :=
  prob_le_of_card event d
    (card_agree_le_of_endpoints h g d hh hg hsum (fun Y => event Y = true) hagree)

end IOPKnowledge.RoundReduction
