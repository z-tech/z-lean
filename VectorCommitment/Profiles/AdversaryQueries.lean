import VectorCommitment.Contract

/-! # Position binding with an adversary-only query budget

This profile uses the contract's byte-string random oracle and charges every
adversarial oracle call, including cache hits. It adopts the budget event used by
CommitGolf's binding statement. Verification shares the oracle cache with the
adversary and does not increment this counter.
-/

namespace VCContract.AdversaryQueries

open VectorCommitment.Probability

/-- Instrument a query program without changing any of its oracle requests. -/
def meter {σ : OracleSpec} {α : Type} (calls : Nat) :
    AdaptiveComp σ α → AdaptiveComp σ (α × Nat)
  | .ret x => .ret (x, calls)
  | .call x k => .call x (fun r => meter (calls+1) (k r))

@[simp] theorem meter_ret {σ : OracleSpec} {α : Type} (calls : Nat) (x : α) :
    meter calls (.ret x : AdaptiveComp σ α) = .ret (x, calls) := rfl

theorem evalAt_meter_fst {σ : OracleSpec} {α : Type} (H : σ.Domain → σ.Range)
    (a : AdaptiveComp σ α) (calls : Nat) : (evalAt H (meter calls a)).1 = evalAt H a := by
  induction a generalizing calls with
  | ret x => rfl
  | call x k ih => exact ih (H x) (calls+1)

/-- After the adversary returns, run the original contract's two checks against
the same oracle. Their calls have no effect on the adversary's recorded count. -/
noncomputable def game {V : Type} [VectorCommitment V] {I : Instance V} {κ : Nat}
    (vm : VerifierModel I (byteOracle κ)) (attack : AdaptiveComp (byteOracle κ) (Break I)) :
    AdaptiveComp (byteOracle κ) (Bool × Nat) := do
  let (b, calls) ← meter 0 attack
  let accepted ← bindingGame vm (.ret b)
  return (accepted, calls)

theorem evalAt_game {V : Type} [VectorCommitment V] {I : Instance V} {κ : Nat}
    (vm : VerifierModel I (byteOracle κ)) (attack : AdaptiveComp (byteOracle κ) (Break I))
    (H : (byteOracle κ).Domain → (byteOracle κ).Range) :
    evalAt H (game vm attack) =
      (evalAt H (bindingGame vm attack), (evalAt H (meter 0 attack)).2) := by
  simp only [game, bindingGame, evalAt_bind, evalAt_meter_fst]
  rfl

/-- A private random choice of an adaptive adversarial query program. The bound
applies to the joint event of winning and spending at most `q` calls, including
when other runs of the same program exceed the budget. -/
def PositionBinding {V : Type} [VectorCommitment V] {I : Instance V} {κ : Nat}
    (vm : VerifierModel I (byteOracle κ)) (error : Nat → ENNReal) : Prop :=
  ∀ (adversary : PMF (AdaptiveComp (byteOracle κ) (Break I))) (q : Nat), 1 ≤ q →
    (adversary.bind (fun a => AdaptiveComp.simulateQ (game vm a))).toOuterMeasure
      {out | out.1 = true ∧ out.2 ≤ q} ≤ error q

end VCContract.AdversaryQueries
