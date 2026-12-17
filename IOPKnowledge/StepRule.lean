import IOPKnowledge.RoundReduction
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# The step rule: one certificate for every kind of sumcheck round

A sumcheck-style protocol is a chain of steps. In each step the prover sends an object, the
verifier checks one quantity of it against the claim entering the step, draws a challenge, and
computes the claim leaving the step from the object and the challenge.

`IOPKnowledge.RoundReduction.round_reduction_prob` certifies one such step: the object is a
univariate polynomial of degree `≤ d`, the checked quantity is `g 0 + g 1`, the challenge is a
field element. This module states the certificate once, for any step, and derives that round and
several others from it.

## The rule

A step is given by

* `valid : Obj → Prop`: which objects the verifier accepts (a degree bound, membership in a code);
* `next : Obj → Chal → Val`: the claim leaving the step.

`Separates next valid e` says that two distinct valid objects give the same outgoing claim on at
most `e` challenges. `step_prob` is the certificate: if the true object `h` and the prover's object
`g` are valid and distinct, then an event that forces `next h c = next g c` has probability at most
`e / |Chal|` over a uniform challenge `c`. `step_prob_of_sum` is the form a round uses: the incoming
claim is false, so the checked quantity `sum h` differs from `sum g`, so `h ≠ g`.

## Changing the encoding of the message

* `Separates.mono`: a larger `e`.
* `Separates.comap`: the message is sent in another encoding that decodes injectively.
* `Separates.add_challenge_term`: the outgoing claim has an extra term that depends only on the
  challenge.
* `Separates.sub_mask`: the message is sent as the true message plus a mask fixed before the
  challenge.

None of these changes `e`.

## Instances

* `poly_separates`: polynomials of degree `≤ d` evaluated at a field element, `e = d`.
* `domain_sum_step_prob`: a round whose check is a sum over any finite domain `D` (a univariate
  skip), error `d / |F|`.
* `round_reduction_prob_of_step`: the Boolean round `D = {0, 1}`. Same statement as
  `round_reduction_prob`, proved from the step rule. Any characteristic.
* `code_separates`: codewords of a linear code of length `n` and minimum distance `≥ δ`, the
  challenge is a coordinate, `e = n - δ`.
* `encoder_separates`, `code_step_prob`: the prover sends the message symbols, the challenge is a
  coordinate, the outgoing claim is that coordinate of the encoding. Error `(n - δ) / n`.

A chain of steps with different rules is in `IOPKnowledge.StepSequence`.
-/

namespace IOPKnowledge.StepRule

open Finset IOPContract

/-! ## 1. The rule -/

section Core

variable {Obj Val : Type*} {Chal : Type} [Fintype Chal] [DecidableEq Val]

/-- Distinct valid objects give the same outgoing value on at most `e` challenges. -/
def Separates (next : Obj → Chal → Val) (valid : Obj → Prop) (e : ℕ) : Prop :=
  ∀ h g, valid h → valid g → h ≠ g → (univ.filter fun c => next h c = next g c).card ≤ e

omit [DecidableEq Val] in
/-- An event with at most `e` outcomes has probability at most `e / |Chal|` over a uniform
challenge. (The same as `RoundReduction.prob_le_of_card`, for a challenge type that need not be a
field.) -/
theorem prob_le_of_card_le (event : Chal → Bool) (e : ℕ)
    (h : (univ.filter fun c => event c = true).card ≤ e) :
    prob event ≤ (e : ℚ) / Fintype.card Chal := by
  rw [IOPKnowledge.Conditioning.prob_fiber_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- **The step rule.** If the rule separates valid objects with error count `e`, and `h` and `g`
are distinct valid objects, then an event that forces `next h c = next g c` has probability at most
`e / |Chal|` over a uniform challenge `c`. -/
theorem step_prob {next : Obj → Chal → Val} {valid : Obj → Prop} {e : ℕ} {h g : Obj}
    (hsep : Separates next valid e) (hh : valid h) (hg : valid g) (hne : h ≠ g)
    (event : Chal → Bool) (hagree : ∀ c, event c = true → next h c = next g c) :
    prob event ≤ (e : ℚ) / Fintype.card Chal := by
  refine prob_le_of_card_le event e (le_trans (card_le_card fun c hc => ?_) (hsep h g hh hg hne))
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact hagree c hc

/-- **The step rule, as a round uses it.** The incoming claim is false: the checked quantity `sum`
of the true object `h` differs from that of the prover's object `g`. Then the outgoing claim
(an event that forces `next h c = next g c`) holds with probability at most `e / |Chal|`. -/
theorem step_prob_of_sum {S : Type*} {next : Obj → Chal → Val} {valid : Obj → Prop} {e : ℕ}
    {h g : Obj} (sum : Obj → S) (hsep : Separates next valid e) (hh : valid h) (hg : valid g)
    (hsum : sum h ≠ sum g) (event : Chal → Bool)
    (hagree : ∀ c, event c = true → next h c = next g c) :
    prob event ≤ (e : ℚ) / Fintype.card Chal :=
  step_prob hsep hh hg (fun heq => hsum (congrArg sum heq)) event hagree

/-- A rule separated by `e` is separated by any larger `e'`. -/
theorem Separates.mono {next : Obj → Chal → Val} {valid : Obj → Prop} {e e' : ℕ}
    (hsep : Separates next valid e) (hle : e ≤ e') : Separates next valid e' :=
  fun h g hh hg hne => (hsep h g hh hg hne).trans hle

/-! ## 2. Encodings and masks -/

/-- **Another encoding of the message.** If `φ` decodes valid messages to valid objects and is
injective on valid messages, then the rule read through `φ` is separated by the same `e`. -/
theorem Separates.comap {Msg : Type*} {next : Obj → Chal → Val} {valid : Obj → Prop} {e : ℕ}
    (hsep : Separates next valid e) (φ : Msg → Obj) (valid' : Msg → Prop)
    (hvalid : ∀ m, valid' m → valid (φ m))
    (hinj : ∀ m m', valid' m → valid' m' → φ m = φ m' → m = m') :
    Separates (fun m c => next (φ m) c) valid' e :=
  fun m m' hm hm' hne =>
    hsep (φ m) (φ m') (hvalid m hm) (hvalid m' hm') fun heq => hne (hinj m m' hm hm' heq)

/-- **A term that depends only on the challenge.** Adding `t c` to the outgoing claim does not
change the separation. This covers a mask contribution that the object does not influence. -/
theorem Separates.add_challenge_term [Add Val] [IsRightCancelAdd Val] {next : Obj → Chal → Val}
    {valid : Obj → Prop} {e : ℕ} (hsep : Separates next valid e) (t : Chal → Val) :
    Separates (fun h c => next h c + t c) valid e := by
  intro h g hh hg hne
  refine le_trans (card_le_card fun c hc => ?_) (hsep h g hh hg hne)
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact add_right_cancel hc

/-- **A masked message.** The prover sends `s = message + mask`, with `mask` fixed before the
challenge. The rule applied to `s - mask` is separated by the same `e`. -/
theorem Separates.sub_mask [AddGroup Obj] {next : Obj → Chal → Val} {valid : Obj → Prop} {e : ℕ}
    (hsep : Separates next valid e) (mask : Obj) :
    Separates (fun s c => next (s - mask) c) (fun s => valid (s - mask)) e :=
  hsep.comap (fun s => s - mask) _ (fun _ hs => hs) fun _ _ _ _ heq => sub_left_injective heq

end Core

/-! ## 3. Instances -/

section Poly

open Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **Polynomial step.** Two distinct polynomials of degree `≤ d` agree on at most `d` points of a
finite field. -/
theorem poly_separates (d : ℕ) :
    Separates (fun (p : F[X]) (Y : F) => p.eval Y) (fun p => p.natDegree ≤ d) d :=
  fun p q hp hq hne =>
    IOPKnowledge.RoundReduction.card_agree_le_poly p q d hne
      ((natDegree_sub_le p q).trans (max_le hp hq)) (fun a => p.eval a = q.eval a) fun _ ha => ha

/-- **A round that sums over any finite domain.** `p` and `q` have degree `≤ d` and their sums
over `D` differ. Then an event that forces `p.eval Y = q.eval Y` has probability at most `d / |F|`
over a uniform `Y ∈ F`. The size of `D` does not enter the bound. -/
theorem domain_sum_step_prob (D : Finset F) (p q : F[X]) (d : ℕ) (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hsum : ∑ a ∈ D, p.eval a ≠ ∑ a ∈ D, q.eval a) (event : F → Bool)
    (hagree : ∀ Y, event Y = true → p.eval Y = q.eval Y) :
    prob event ≤ (d : ℚ) / Fintype.card F :=
  step_prob_of_sum (fun r : F[X] => ∑ a ∈ D, r.eval a) (poly_separates d) hp hq hsum event hagree

/-- **The Boolean round is the case `D = {0, 1}`.** Same hypotheses and conclusion as
`IOPKnowledge.RoundReduction.round_reduction_prob`, proved from the step rule. Any characteristic:
only `0 ≠ 1` is used. -/
theorem round_reduction_prob_of_step (h g : F → F) (d : ℕ)
    (hh : ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, h Y = p.eval Y)
    (hg : ∃ q : F[X], q.natDegree ≤ d ∧ ∀ Y, g Y = q.eval Y)
    (hsum : h 0 + h 1 ≠ g 0 + g 1) (event : F → Bool)
    (hagree : ∀ Y, event Y = true → h Y = g Y) :
    prob event ≤ (d : ℚ) / Fintype.card F := by
  obtain ⟨p, hp, hpe⟩ := hh
  obtain ⟨q, hq, hqe⟩ := hg
  refine domain_sum_step_prob {0, 1} p q d hp hq ?_ event fun Y hY => ?_
  · rw [sum_pair zero_ne_one, sum_pair zero_ne_one, ← hpe 0, ← hpe 1, ← hqe 0, ← hqe 1]
    exact hsum
  · rw [← hpe, ← hqe]
    exact hagree Y hY

end Poly

section Code

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}

/-- The coordinates where two words agree, plus the Hamming weight of their difference, make up
all `n` coordinates. -/
theorem card_agree_add_hammingNorm (w v : Fin n → F) :
    (univ.filter fun i => w i = v i).card + hammingNorm (w - v) = n := by
  have hnorm : hammingNorm (w - v) = (univ.filter fun i => ¬ w i = v i).card := by
    unfold hammingNorm
    refine congrArg Finset.card (filter_congr fun i _ => ?_)
    simp only [Pi.sub_apply, ne_eq, sub_eq_zero]
  rw [hnorm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- **Code step.** In a linear code of length `n` whose nonzero codewords have weight `≥ δ`, two
distinct codewords agree in at most `n - δ` coordinates. The challenge is a coordinate. -/
theorem code_separates (C : Submodule F (Fin n → F)) (δ : ℕ)
    (hdist : ∀ w ∈ C, w ≠ 0 → δ ≤ hammingNorm w) :
    Separates (fun (w : Fin n → F) (i : Fin n) => w i) (fun w => w ∈ C) (n - δ) := by
  intro w v hw hv hne
  change (univ.filter fun i => w i = v i).card ≤ n - δ
  have h1 := card_agree_add_hammingNorm w v
  have h2 := hdist (w - v) (C.sub_mem hw hv) (sub_ne_zero.mpr hne)
  omega

/-- **Encoder step.** The prover sends message symbols `m`; the outgoing claim is one coordinate
of the encoding `enc m`. If every nonzero message encodes to a word of weight `≥ δ`, two distinct
messages give the same outgoing claim on at most `n - δ` coordinates. Every message is valid. -/
theorem encoder_separates {k : ℕ} (enc : (Fin k → F) →ₗ[F] (Fin n → F)) (δ : ℕ)
    (hdist : ∀ m, m ≠ 0 → δ ≤ hammingNorm (enc m)) :
    Separates (fun (m : Fin k → F) (i : Fin n) => enc m i) (fun _ => True) (n - δ) := by
  intro m m' _ _ hne
  change (univ.filter fun i => enc m i = enc m' i).card ≤ n - δ
  have h1 := card_agree_add_hammingNorm (enc m) (enc m')
  have h2 := hdist (m - m') (sub_ne_zero.mpr hne)
  rw [map_sub] at h2
  omega

/-- **Encoder step (probability form).** Two distinct messages `m ≠ m'`, an encoder whose nonzero
outputs have weight `≥ δ`, and an event that forces `enc m i = enc m' i`: the event has probability
at most `(n - δ) / n` over a uniform coordinate `i`. Here `n - δ` is subtraction of natural
numbers, so it is `0` when `δ ≥ n`. -/
theorem code_step_prob {k : ℕ} (enc : (Fin k → F) →ₗ[F] (Fin n → F)) (δ : ℕ)
    (hdist : ∀ m, m ≠ 0 → δ ≤ hammingNorm (enc m)) {m m' : Fin k → F} (hne : m ≠ m')
    (event : Fin n → Bool) (hagree : ∀ i, event i = true → enc m i = enc m' i) :
    prob event ≤ ((n - δ : ℕ) : ℚ) / n := by
  have h := step_prob (encoder_separates enc δ hdist) trivial trivial hne event hagree
  rwa [Fintype.card_fin] at h

end Code

end IOPKnowledge.StepRule
