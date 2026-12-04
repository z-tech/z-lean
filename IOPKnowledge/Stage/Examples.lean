import IOPKnowledge.Stage.Examples.FoldClient
import IOPKnowledge.Stage.Examples.HalvingFold
import IOPKnowledge.Stage.Examples.Fold
import IOPKnowledge.Stage.Examples.FoldContract
import IOPKnowledge.Stage.Examples.FoldVariable
import IOPKnowledge.Stage.Examples.MaskedOpen
import IOPKnowledge.Stage.Examples.Sumcheck
import IOPKnowledge.Stage.Examples.SumcheckMv
import IOPKnowledge.Stage.Examples.SumcheckCMv
import IOPKnowledge.Stage.Examples.LoopClient
import IOPKnowledge.Stage.Examples.LevelLoop
import IOPKnowledge.Stage.Examples.SpotIOP
import IOPKnowledge.Stage.Examples.SpotMany
import IOPKnowledge.Stage.Examples.MaskedSeq

/-!
# Example clients of the stage layer

Fold tests (`FoldClient`, `Fold`, `FoldContract` with the full contract, `FoldVariable`), loops with
varying claims (`HalvingFold`, `LoopClient`, `LevelLoop`), sumcheck (`Sumcheck`, `SumcheckMv`,
`SumcheckCMv`), sublinear verifiers (`SpotIOP`, `SpotMany`), and HVZK (`MaskedOpen`, `MaskedSeq`).
-/
