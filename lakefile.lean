import Lake
open Lake DSL

package "sumcheck" where
  version := v!"0.1.0"

@[default_target]
lean_lib «SumcheckProtocol» where

lean_lib «InteractiveProtocol» where

lean_lib «IOPKnowledge» where

-- Standalone usage example for `IOPKnowledge` (built in CI; not pulled in by the umbrella).
lean_lib «IOPKnowledgeExample» where
  roots := #[`IOPKnowledge.Example]

-- Stage layer: compile a `StageProgram.Block` to a public-coin IOP and compose completeness,
-- final-read laws and HVZK through `seq`/`foreach` (not pulled in by the umbrella).
lean_lib «IOPKnowledgeStage» where
  roots := #[`IOPKnowledge.Stage]

-- Example clients of the stage layer (built in CI; not pulled in by any umbrella).
lean_lib «IOPKnowledgeStageExamples» where
  roots := #[`IOPKnowledge.Stage.Examples]

@[default_target]
lean_lib «LinearCodes» where

@[default_target]
lean_lib «Upstream» where

-- Research-facing scratch (`LinearCodes/Research/`). Built in CI so it
-- catches API regressions, but excluded from the public umbrella
-- `LinearCodes.lean` so downstream users don't transitively import it.
@[default_target]
lean_lib «LinearCodes.Research» where
  roots := #[`LinearCodes.Research.Capstones]

-- User-facing examples / smoke tests (`LinearCodes/Examples/`). Same
-- reasoning as Research above: built in CI to catch encoder regressions,
-- not pulled in by `import LinearCodes`.
@[default_target]
lean_lib «LinearCodes.Examples» where
  roots := #[`LinearCodes.Examples.RSSmokeTest]

lean_lib «Hasher» where

lean_lib «VectorCommitment» where

-- `native_decide` tests of the separated forest (`VectorCommitment/Tests/`). Built
-- in CI, not pulled in by `import VectorCommitment`, so the library itself has
-- no `native_decide`.
lean_lib «VectorCommitmentTests» where
  roots := #[`VectorCommitment.Tests]

lean_lib «PCP» where

lean_lib «Kilian» where

require "leanprover-community" / mathlib @ git "v4.35.0"
-- Pinned to a specific rev (not `master`) so upstream churn doesn't break CI.
-- Bump deliberately when picking up new CompPoly features.
require CompPoly from git "https://github.com/Verified-zkEVM/CompPoly" @ "v4.35.0"
