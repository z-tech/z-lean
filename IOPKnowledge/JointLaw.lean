import IOPKnowledge.ProbBridge

/-!
# Finite-law lemmas: fibrewise law to joint law, and equal-law postprocessing

Generic exact-count facts about uniform finite coin spaces, used by privacy (perfect HVZK)
arguments.

* `seedProb_joint_of_fiber` / `prob_joint_of_fiber`: if for every value `ρ` of a conditioning
  coordinate the law of `real ρ c` (uniform `c`) equals the law of `simu ρ y` (uniform `y`), then the
  joint laws of `(ρ, real ρ c)` and `(ρ, simu ρ y)` over uniform `(ρ, c)` / `(ρ, y)` are equal. The
  `Prop`/`seedProb` form is proved once (swap, then product averaging); the `Bool`/`prob` form is its
  corollary through `IOPKnowledge.ProbBridge.prob_eq_seedProb`.
* `prob_map_eq`: equal laws (for every `Bool` test) are preserved by any deterministic map.
-/

namespace IOPKnowledge.JointLaw

open IOPContract

/-- **Fibrewise law implies joint law, `seedProb` form.** Suppose for every `ρ` the law of
`real ρ c` under uniform `c : C` equals the law of `simu ρ y` under uniform `y : Y` (all events).
Then for every test of `(ρ, value)`, the law under uniform `(c, ρ) : C × R` equals the law under
uniform `(ρ, y) : R × Y`. Finite types only; empty factors are allowed (both sides are `0`). -/
theorem seedProb_joint_of_fiber {R C Y Z : Type*} [Fintype R] [Fintype C] [Fintype Y]
    (real : R → C → Z) (simu : R → Y → Z)
    (hfib : ∀ (ρ : R) (ev : Z → Prop),
      LinearCodes.seedProb (fun c => ev (real ρ c)) = LinearCodes.seedProb (fun y => ev (simu ρ y)))
    (test : R → Z → Prop) :
    LinearCodes.seedProb (fun cρ : C × R => test cρ.2 (real cρ.2 cρ.1)) =
      LinearCodes.seedProb (fun ρy : R × Y => test ρy.1 (simu ρy.1 ρy.2)) :=
  calc LinearCodes.seedProb (fun cρ : C × R => test cρ.2 (real cρ.2 cρ.1))
      = LinearCodes.seedProb (fun ρc : R × C => test ρc.1 (real ρc.1 ρc.2)) :=
        LinearCodes.Uniform.seedProb_comp_bijective Prod.swap Prod.swap_bijective
          (fun ρc : R × C => test ρc.1 (real ρc.1 ρc.2))
    _ = (∑ ρ, LinearCodes.seedProb (fun c => test ρ (real ρ c))) / Fintype.card R :=
        LinearCodes.Uniform.seedProb_product (fun ρ c => test ρ (real ρ c))
    _ = (∑ ρ, LinearCodes.seedProb (fun y => test ρ (simu ρ y))) / Fintype.card R := by
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => hfib ρ (test ρ)
    _ = LinearCodes.seedProb (fun ρy : R × Y => test ρy.1 (simu ρy.1 ρy.2)) :=
        (LinearCodes.Uniform.seedProb_product (fun ρ y => test ρ (simu ρ y))).symm

/-- **Fibrewise law implies joint law, contract `prob` form** (corollary of
`seedProb_joint_of_fiber`). -/
theorem prob_joint_of_fiber {R C Y Z : Type} [Fintype R] [Fintype C] [Fintype Y]
    (real : R → C → Z) (simu : R → Y → Z)
    (hfib : ∀ (ρ : R) (ev : Z → Bool), prob (fun c => ev (real ρ c)) = prob (fun y => ev (simu ρ y)))
    (test : R → Z → Bool) :
    prob (fun cρ : C × R => test cρ.2 (real cρ.2 cρ.1)) =
      prob (fun ρy : R × Y => test ρy.1 (simu ρy.1 ρy.2)) := by
  simp only [ProbBridge.prob_eq_seedProb]
  exact seedProb_joint_of_fiber real simu
    (fun ρ ev => by
      classical
      have := hfib ρ (fun z => decide (ev z))
      simpa only [ProbBridge.prob_eq_seedProb, decide_eq_true_eq] using this)
    (fun ρ z => test ρ z = true)

/-- **Equal-law postprocessing.** If `X` on `A` and `Y` on `B` have equal laws for every `Bool`
test (uniform coins on each side), then so do `g ∘ X` and `g ∘ Y` for any deterministic map `g`. -/
theorem prob_map_eq {A B Z W : Type} [Fintype A] [Fintype B] (X : A → Z) (Y : B → Z)
    (h : ∀ ev : Z → Bool, prob (fun a => ev (X a)) = prob (fun b => ev (Y b))) (g : Z → W) :
    ∀ ev : W → Bool, prob (fun a => ev (g (X a))) = prob (fun b => ev (g (Y b))) :=
  fun ev => h (fun z => ev (g z))

end IOPKnowledge.JointLaw
