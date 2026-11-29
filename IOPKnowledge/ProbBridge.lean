import IOPKnowledge.Conditioning
import LinearCodes.MCA.Definitions
import LinearCodes.Uniform

/-!
# Bridge between the contract `prob` (Bool events) and `LinearCodes.seedProb` (Prop events)

Generic exact-count facts about `IOPContract.prob` / `condProb`, the single bridge
`prob_eq_seedProb`, and the Bool corollaries of the uniform-mask laws of `LinearCodes.Uniform`.
Every statement holds for any `Fintype` instance; statements needing a nonempty coin space say so.
The count form `prob e = card / card Ω` is `IOPKnowledge.Conditioning.prob_fiber_eq`, and the
bijective relabelling for `Equiv` is `IOPKnowledge.Conditioning.prob_comp_equiv`.
-/

namespace IOPKnowledge.ProbBridge

open IOPContract

section Contract

variable {Ω : Type} [Fintype Ω]

/-- `prob` of a decided proposition is its count, for ANY decidability instance. -/
theorem prob_decide (p : Ω → Prop) [DecidablePred p] :
    prob (fun ω => decide (p ω)) = ((Finset.univ.filter p).card : ℚ) / Fintype.card Ω := by
  unfold prob
  congr 3

/-- Denominator positivity on a nonempty coin space. -/
theorem card_pos_rat [Nonempty Ω] : (0 : ℚ) < Fintype.card Ω := by
  exact_mod_cast Fintype.card_pos

/-- Zero probability iff no coin satisfies the event (no nonemptiness needed). -/
theorem prob_eq_zero_iff (e : Ω → Bool) : prob e = 0 ↔ ∀ ω, e ω = false := by
  unfold prob
  rw [div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Fintype.card_eq_zero_iff]
  constructor
  · rintro (h | h) ω
    · simpa using h (Finset.mem_univ ω)
    · exact isEmptyElim ω
  · intro h
    left
    intro ω _
    simp [h ω]

/-- Probability one iff every coin satisfies the event; needs a nonempty coin space. -/
theorem prob_eq_one_iff [Nonempty Ω] (e : Ω → Bool) : prob e = 1 ↔ ∀ ω, e ω = true := by
  unfold prob
  rw [div_eq_one_iff_eq (ne_of_gt card_pos_rat), Nat.cast_inj, ← Finset.card_univ,
    Finset.card_filter_eq_iff]
  simp

/-- `condProb` is the ratio of contract probabilities. This holds without any nonemptiness
hypothesis; with a zero-mass condition both sides are `0` (Lean's `x / 0 = 0`). -/
theorem condProb_eq_prob_div (e c : Ω → Bool) :
    condProb e c = prob (fun ω => e ω && c ω) / prob c := by
  unfold condProb prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · have hE : IsEmpty Ω := Fintype.card_eq_zero_iff.mp h
    simp [Finset.univ_eq_empty]
  · have hN : (Fintype.card Ω : ℚ) ≠ 0 := by exact_mod_cast h.ne'
    rw [div_div_div_cancel_right₀ hN]

/-- Zero-mass conditioning event: the contract's conditional probability is `0`. -/
theorem condProb_eq_zero_of_prob_eq_zero (e c : Ω → Bool) (h : prob c = 0) :
    condProb e c = 0 := by
  rw [condProb_eq_prob_div, h, div_zero]

end Contract

section SeedProb

variable {Ω : Type} [Fintype Ω]

/-- z-lean `seedProb` is the contract `prob` of the decided event, for any decidability
instance (z-lean uses `Classical.decPred` internally). -/
theorem seedProb_eq_prob (p : Ω → Prop) [DecidablePred p] :
    LinearCodes.seedProb p = prob (fun ω => decide (p ω)) := by
  rw [prob_decide]
  unfold LinearCodes.seedProb
  congr 3
  ext ω
  simp only [Finset.mem_filter]

/-- The contract `prob` of a `Bool` event is z-lean `seedProb` of `e ω = true`. -/
theorem prob_eq_seedProb (e : Ω → Bool) :
    prob e = LinearCodes.seedProb (fun ω => e ω = true) := by
  rw [seedProb_eq_prob]
  simp

end SeedProb

/-! ## Bool corollaries of the uniform-mask laws -/

theorem prob_bijective {A B : Type} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Bijective f) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a)) = IOPContract.prob event := by
  rw [prob_eq_seedProb, prob_eq_seedProb]
  exact LinearCodes.Uniform.seedProb_comp_bijective f hf (fun b => event b = true)

theorem prob_masked_surjective {A B : Type} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (source : B) (event : B → Bool) :
    IOPContract.prob (fun a => event (f a + source)) = IOPContract.prob event := by
  rw [prob_eq_seedProb, prob_eq_seedProb]
  exact LinearCodes.Uniform.seedProb_comp_masked_surjective f hf source (fun b => event b = true)

end IOPKnowledge.ProbBridge
