/-
Copyright (c) 2026 LeanStuff contributors. All rights reserved.
-/
import VectorCommitment.Src.Security.PositionBinding

/-!
# `HasPositionBinding` cannot be met with a useful bound

The field `HasPositionBinding.bindingError_lifts` bounds, for every
distribution `μ` and every choice of `mkValWit`, the probability that an
opening checks and its value differs from `mkValWit`. Nothing ties
`mkValWit` to a second accepted opening. So as soon as one accepting
opening exists, taking `μ` to be a point mass and `mkValWit` any other
value makes the event certain, and `bindingError κ q ≥ 1`.
-/

open VectorCommitment

/-- Any accepting opening, together with a value that differs from the
    opened one, forces `bindingError κ q ≥ 1`: the class
    `HasPositionBinding` admits only the trivial bound. -/
theorem HasPositionBinding.one_le_bindingError
    {V : Type} [VectorCommitment V] [HasPositionBinding V]
    [Inhabited (VectorCommitment.Alphabet V)]
    (vk : VectorCommitment.VerifierKey V) (cm : VectorCommitment.Commitment V)
    (idxs : List (VectorCommitment.Index V)) (vals : List (VectorCommitment.Alphabet V))
    (prf : VectorCommitment.Proof V)
    (hcheck : VectorCommitment.check vk cm idxs vals prf = true)
    (i : ℕ) (w : VectorCommitment.Alphabet V) (hw : (vals[i]?).getD default ≠ w)
    (κ q : ℕ) :
    1 ≤ HasPositionBinding.bindingError (V := V) κ q := by
  refine le_trans (le_of_eq ?_) (HasPositionBinding.bindingError_lifts (V := V)
    (κ := κ) (q := q) (PMF.pure ()) (fun _ => vk) (fun _ => cm) (fun _ => idxs)
    (fun _ => vals) (fun _ => prf) (fun _ => i) (fun _ => w))
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_left ⟨hcheck, hw⟩]
