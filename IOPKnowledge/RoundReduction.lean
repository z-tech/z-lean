import IOPKnowledge.RoundAgreement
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
certificate. The narrow import boundary is `IOPKnowledge.RoundAgreement` (the Mathlib-only
agreement core `card_agree_le_poly`, which z-lean's own per-round soundness also consumes through
`SumcheckProtocol.Properties.Lemmas.AgreementBridge`) and `IOPKnowledge.Conditioning` (for `prob`).
No prover, transcript, CompPoly or mask development is imported.
-/

namespace IOPKnowledge.RoundReduction

open Polynomial Finset IOPContract

variable {F : Type} [Field F]

/-! ## 1. Probability adapter and the round-reduction bound -/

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
