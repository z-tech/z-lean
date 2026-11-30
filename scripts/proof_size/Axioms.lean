import SumcheckProtocol
import ProofComparison
open SumcheckProtocol.EvalRef SumcheckProtocol.MultilinearProver
#print axioms refTranscript_toEvalTable
#print axioms eval_eq_sum_chi
#print axioms multilinearProverEvalForm_eq_refTranscript
#print axioms multi_round_correctness_viaRef
#print axioms multi_round_correctness
#print axioms logSpaceProver_eq_refTranscript
#print axioms logSpaceProver_correct
#print axioms blendyProver_eq_refTranscript
#print axioms blendyProver_correct
#print axioms refTranscript_causal
#print axioms multilinearProverEvalForm_causal
#print axioms logSpaceProver_causal
#print axioms blendyProver_causal

#print axioms MvPolynomial.eval_eq_sum_bool_of_degreeOf_le_one
#print axioms sum_boolPoint_msb
#print axioms ProofComparison.multi_round_correctness_msb
#print axioms ProofComparison.Interp.multi_round_correctness_interp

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
  for n in [``SumcheckProtocol.EvalRef.eval_eq_sum_chi,
      ``MvPolynomial.eval_eq_sum_bool_of_degreeOf_le_one,
      ``SumcheckProtocol.EvalRef.refTranscript_toEvalTable,
      ``SumcheckProtocol.EvalRef.multi_round_correctness_viaRef,
      ``SumcheckProtocol.EvalRef.logSpaceProver_correct,
      ``SumcheckProtocol.EvalRef.blendyProver_correct,
      ``SumcheckProtocol.EvalRef.blendyProver_causal,
      ``ProofComparison.multi_round_correctness_msb,
      ``ProofComparison.Interp.multi_round_correctness_interp] do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do throwError "{n} depends on non-standard axiom {ax}"
  logInfo "axiom check passed"

example : type_of% @multi_round_correctness := @multi_round_correctness_viaRef
example : type_of% @multi_round_correctness_viaRef := @multi_round_correctness
