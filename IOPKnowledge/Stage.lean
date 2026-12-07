import IOPKnowledge.Stage.CausalRounds
import IOPKnowledge.Stage.ObservedVerifier
import IOPKnowledge.Stage.Contract
import IOPKnowledge.Stage.IOP
import IOPKnowledge.Stage.Honest
import IOPKnowledge.Stage.RepCursor
import IOPKnowledge.Stage.SeqCursor
import IOPKnowledge.Stage.SeqLayout
import IOPKnowledge.Stage.SeqSteps
import IOPKnowledge.Stage.ForEach
import IOPKnowledge.Stage.ReadAll
import IOPKnowledge.Stage.HeadRepeat
import IOPKnowledge.Stage.HVZK
import IOPKnowledge.Stage.ProductLaw
import IOPKnowledge.Stage.AnswerSplit
import IOPKnowledge.Stage.AnswerLocal

/-!
# The stage layer of `IOPKnowledge`

Write a protocol as a `StageProgram.Block` (`skip`, `atom`, `seq`, `foreach`), then obtain the
public-coin IOP and its contract from the block:

| Module | Content |
|---|---|
| `CausalRounds` | round programs whose stage ends at its challenge; claim chain, knowledge soundness, completeness |
| `ObservedVerifier` | read expressions (`read`, `map`, `pair`, `gather`) compiled to query programs |
| `Contract` | `Block.compile`; round-by-round knowledge soundness of the compiled IOP from the rows' certificates |
| `IOP`, `Honest` | `Authoring.toIOP`, `FinalLaw`, query bound; honest local provers and completeness |
| `RepCursor`, `SeqCursor`, `SeqLayout`, `SeqSteps`, `ForEach` | completeness composed through `seq` and `foreach` with no index casts in clients |
| `HeadRepeat` | head row plus repeated row, cast-free |
| `ReadAll` | the read-all verifier: `FinalLaw` by `rfl` |
| `HVZK`, `ProductLaw`, `AnswerSplit`, `AnswerLocal` | HVZK from answer laws; per-phase laws compose through `seq` |

Example clients are in `IOPKnowledge.Stage.Examples` (library `IOPKnowledgeStageExamples`).
`scripts/StageAudit.lean` checks in CI that every library declaration is reached from them or
allowlisted, and that only the standard axioms are used.
-/
