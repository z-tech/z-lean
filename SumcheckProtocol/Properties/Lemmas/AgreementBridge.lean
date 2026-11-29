import IOPKnowledge.RoundAgreement
import SumcheckProtocol.Src.Transcript
import SumcheckProtocol.Properties.Lemmas.Agreement
import CompPoly.Multivariate.Basic
import CompPoly.Multivariate.MvPolyEquiv.Core
import CompPoly.Multivariate.Eval
import Mathlib.Algebra.MvPolynomial.Polynomial

/-!
# Representation adapter: Mathlib `F[X]` ↔ z-lean sumcheck messages

The single, proved representation adapter between the Mathlib-only agreement core
`IOPKnowledge.RoundReduction.card_agree_le_poly` and z-lean's `CMvPolynomial 1 F` round messages:

* `toPoly` — a `CMvPolynomial 1 F` message as a Mathlib `F[X]` (via `uniqueAlgEquiv`);
* `message` — the inverse direction, a Mathlib `F[X]` as a message;
* `nextClaim_eq_eval_toPoly` / `nextClaim_message` — `nextClaim` is polynomial evaluation;
* `card_nextClaim_eq_le` — the agreement bound for messages; it is the body of
  `agreement_set_card_le` in `SoundnessLemmas`.

This module imports neither `SoundnessLemmas` nor any transcript-soundness development.
The namespace `IOPKnowledge.RoundReduction` is kept so existing names stay stable.
-/

namespace IOPKnowledge.RoundReduction

open Polynomial Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- A Mathlib univariate polynomial as a z-lean sumcheck message. -/
noncomputable def message (p : F[X]) : CPoly.CMvPolynomial 1 F :=
  CPoly.toCMvPolynomial ((MvPolynomial.uniqueAlgEquiv F (Fin 1)).symm p)

/-- A z-lean sumcheck message as a Mathlib univariate polynomial. -/
noncomputable def toPoly (g : CPoly.CMvPolynomial 1 F) : F[X] :=
  MvPolynomial.uniqueAlgEquiv F (Fin 1) (CPoly.fromCMvPolynomial g)

@[simp] theorem nextClaim_message (p : F[X]) (a : F) :
    nextClaim a (message p) = p.eval a := by
  simp only [nextClaim, message, CPoly.eval_equiv,
    CPoly.fromCMvPolynomial_toCMvPolynomial]
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv_symm

theorem nextClaim_eq_eval_toPoly (g : CPoly.CMvPolynomial 1 F) (a : F) :
    nextClaim a g = (toPoly g).eval a := by
  have h := nextClaim_message (toPoly g) a
  rw [← h]
  congr 1
  apply CPoly.fromCMvPolynomial_injective
  simp only [message, toPoly, CPoly.fromCMvPolynomial_toCMvPolynomial, AlgEquiv.symm_apply_apply]

theorem toPoly_injective {g h : CPoly.CMvPolynomial 1 F} (hgh : toPoly g = toPoly h) : g = h :=
  CPoly.fromCMvPolynomial_injective (AlgEquiv.injective _ hgh)

theorem natDegree_toPoly_sub_le (g h : CPoly.CMvPolynomial 1 F) (d : ℕ)
    (hdiff : MvPolynomial.degreeOf (⟨0, by decide⟩ : Fin 1) (differencePoly g h) ≤ d) :
    (toPoly g - toPoly h).natDegree ≤ d := by
  rw [toPoly, toPoly, ← map_sub]
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra hne
  have hmem := MvPolynomial.mem_support_iff.mpr hne
  have := MvPolynomial.monomial_le_degreeOf (⟨0, by decide⟩ : Fin 1) hmem
  have h0 : (Finsupp.single (default : Fin 1) k) ⟨0, by decide⟩ = k :=
    Finsupp.single_eq_same
  simp only [differencePoly] at this hdiff
  omega

/-- **Agreement count for sumcheck messages.** Two distinct `CMvPolynomial` messages whose
difference has `degreeOf 0 ≤ d` have equal `nextClaim` at most `d` challenges — via the Mathlib
core `card_agree_le_poly` through `toPoly`. -/
theorem card_nextClaim_eq_le [Fintype F] (g h : CPoly.CMvPolynomial 1 F) (d : ℕ)
    (hgh_ne : g ≠ h)
    (hdiffdeg : MvPolynomial.degreeOf (⟨0, by decide⟩ : Fin 1) (differencePoly g h) ≤ d) :
    ({a ∈ (Finset.univ : Finset F) | nextClaim (𝔽 := F) (roundChallenge := a) g =
        nextClaim (𝔽 := F) (roundChallenge := a) h}).card ≤ d :=
  card_agree_le_poly (toPoly g) (toPoly h) d (fun he => hgh_ne (toPoly_injective he))
    (natDegree_toPoly_sub_le g h d hdiffdeg)
    (fun a => nextClaim (𝔽 := F) (roundChallenge := a) g =
        nextClaim (𝔽 := F) (roundChallenge := a) h)
    (fun a ha => by rwa [nextClaim_eq_eval_toPoly, nextClaim_eq_eval_toPoly] at ha)

omit [DecidableEq F] in
/-- **Agreement count through the adapter** (Mathlib polynomials): two distinct polynomials of
difference-degree `≤ d` agree on at most `d` challenges. -/
theorem card_agree_le [Fintype F] (p q : F[X]) (d : ℕ) (hne : p ≠ q)
    (hd : (p - q).natDegree ≤ d) (event : F → Prop) [DecidablePred event]
    (hagree : ∀ a, event a → p.eval a = q.eval a) :
    (univ.filter event).card ≤ d :=
  card_agree_le_poly p q d hne hd event hagree

end IOPKnowledge.RoundReduction
