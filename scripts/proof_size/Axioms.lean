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

/-! Statement check: `multi_round_correctness_viaRef` has literally the same type
as `MultilinearProver.multi_round_correctness` (structural `Expr` equality, up to
binder names), and each proves the other's statement. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ty n := (env.find? n).map (·.type)
  let a := ty `SumcheckProtocol.MultilinearProver.multi_round_correctness
  let b := ty `SumcheckProtocol.EvalRef.multi_round_correctness_viaRef
  let c := ty `ProofComparison.multi_round_correctness_msb
  let d := ty `ProofComparison.Interp.multi_round_correctness_interp
  logInfo m!"same statement (Expr.eqv): viaRef {a == b}, msb {a == c}, interp {a == d}"
example : type_of% @multi_round_correctness := @multi_round_correctness_viaRef
example : type_of% @multi_round_correctness_viaRef := @multi_round_correctness
#print axioms ProofComparison.multi_round_correctness_msb
#print axioms ProofComparison.Interp.multi_round_correctness_interp
