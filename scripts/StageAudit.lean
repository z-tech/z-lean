import IOPKnowledge.Stage
import IOPKnowledge.Stage.Examples

/-!
# CI audit for the stage layer

Run with `lake env lean scripts/StageAudit.lean` after building `IOPKnowledgeStage` and
`IOPKnowledgeStageExamples`. It fails if

* a declaration of an `IOPKnowledge.Stage.*` module depends on an axiom other than
  `propext`, `Classical.choice` and `Quot.sound`;
* a definition or theorem of a library module (`IOPKnowledge.Stage.*` minus `Examples`) is not
  reached from the example clients and is not on the allowlist below (dead-code gate);
* an allowlist entry is stale (the name is missing or now reached).

Generated declarations (equation lemmas, `injEq`, `sizeOf_spec`, ...) are not checked for
reachability.
-/

open Lean Elab Command

/-- Library declarations kept without an example client, each with its reason. -/
def stageAllowlist : List (Name × String) :=
  [(`IOPKnowledge.CausalRounds.knowledgeSound, "plain knowledge-soundness endpoint of knowledgeSoundWith"),
   (`IOPKnowledge.ObservedVerifier.Expr.pure, "read-expression combinator"),
   (`IOPKnowledge.ObservedVerifier.answers, "answer table of a compiled read expression"),
   (`StageProgram.Block.input_seq_left, "cursor input of the left phase of `seq`"),
   (`StageProgram.Block.input_seq_right, "cursor input of the right phase of `seq`"),
   (`StageProgram.Schedule.Tape, "used by run_flatten"),
   (`StageProgram.Schedule.run, "used by run_flatten"),
   (`StageProgram.Schedule.concat, "used by run_flatten"),
   (`StageProgram.Schedule.run_concat, "used by run_flatten"),
   (`StageProgram.Block.flatten, "used by run_flatten"),
   (`StageProgram.Block.run_flatten, "adequacy: the compiled schedule runs the authored block")]

private def generatedSuffixes : List String :=
  ["eq_def", "inj", "injEq", "ctorIdx", "sizeOf_spec", "noConfusionType", "eq", "ctorElimType",
   "eq_1", "eq_2", "eq_3", "induct", "elim", "congr_simp", "noConfusion", "recOn", "casesOn",
   "ctorElim", "below", "brecOn"]

elab "#audit_stage" : command => do
  let env ← getEnv
  let modOf (c : Name) : Option Name :=
    (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let inStage (c : Name) := match modOf c with
    | some m => (`IOPKnowledge.Stage).isPrefixOf m | none => false
  let isEx (c : Name) := match modOf c with
    | some m => (`IOPKnowledge.Stage.Examples).isPrefixOf m | none => false
  let isLib (c : Name) := inStage c && !isEx c
  -- axioms
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut badAx : Array MessageData := #[]
  for (c, _) in env.constants.toList do
    if !inStage c || c.isInternal then continue
    checked := checked + 1
    let axs ← liftCoreM <| collectAxioms c
    let nonstd := axs.filter (!std.contains ·)
    unless nonstd.isEmpty do badAx := badAx.push m!"{c}: {nonstd.toList}"
  -- reachability from the examples
  let mut stack : Array Name := #[]
  for (c, _) in env.constants.toList do
    if isEx c then stack := stack.push c
  let mut seen : NameSet := {}
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    for d in ci.getUsedConstantsAsSet.toList do
      if !seen.contains d && inStage d then stack := stack.push d
  let allow := stageAllowlist.map (·.1)
  let mut dead : Array Name := #[]
  let mut libCount : Nat := 0
  for (c, ci) in env.constants.toList do
    if !isLib c || c.isInternal || c.isInternalDetail || isAuxRecursor env c || isNoConfusion env c then
      continue
    if generatedSuffixes.contains c.components.getLast!.toString then continue
    unless ci matches .thmInfo _ | .defnInfo _ | .opaqueInfo _ do continue
    libCount := libCount + 1
    if !seen.contains c && !allow.contains c then dead := dead.push c
  let stale := allow.filter fun c => !env.contains c || seen.contains c
  if badAx.isEmpty && dead.isEmpty && stale.isEmpty then
    logInfo m!"stage audit: {checked} declarations, standard axioms only; {libCount} library \
      declarations, all reached from the examples except {allow.length} allowlisted"
  else
    logError m!"stage audit failed.\nnonstandard axioms: {badAx.toList}\n\
      unreached library declarations: {dead.toList}\nstale allowlist entries: {stale}"

#audit_stage
