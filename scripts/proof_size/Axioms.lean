import SumcheckProtocol
import ProofComparison
open SumcheckProtocol.EvalRef SumcheckProtocol.MultilinearProver

/-! ### Checks that fail the file (and hence CI-style runs) on violation

1. Each alternative proof has *exactly* the statement of
   `MultilinearProver.multi_round_correctness` (structural `Expr` equality, up to
   binder names); a missing declaration is an error, not a vacuous match.
2. The main theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ty (n : Name) : CommandElabM Expr := do
    let some ci := env.find? n | throwError "missing declaration {n}"
    return ci.type
  let orig ← ty `SumcheckProtocol.MultilinearProver.multi_round_correctness
  for n in [`SumcheckProtocol.EvalRef.multi_round_correctness_viaRef,
      `ProofComparison.multi_round_correctness_msb,
      `ProofComparison.Interp.multi_round_correctness_interp] do
    unless (← ty n) == orig do throwError "statement of {n} differs from multi_round_correctness"
  logInfo "statement check passed (viaRef, msb, interp)"

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [
      ``refTranscript_toEvalTable,
      ``eval_eq_sum_chi,
      ``multilinearProverEvalForm_eq_refTranscript,
      ``multi_round_correctness_viaRef,
      ``multi_round_correctness,
      ``logSpaceProver_eq_refTranscript,
      ``logSpaceProver_correct,
      ``blendyProver_eq_refTranscript,
      ``blendyProver_correct,
      ``refTranscript_causal,
      ``multilinearProverEvalForm_causal,
      ``logSpaceProver_causal,
      ``blendyProver_causal,
      ``MvPolynomial.eval_eq_sum_bool_of_degreeOf_le_one,
      ``sum_boolPoint_msb,
      ``ProofComparison.multi_round_correctness_msb,
      ``ProofComparison.Interp.multi_round_correctness_interp] do
    for ax in ← Lean.collectAxioms n do
      unless allowed.contains ax do
        throwError "{n} depends on non-standard axiom {ax}"
  logInfo "axiom check passed"
