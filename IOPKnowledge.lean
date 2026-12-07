import IOPKnowledge.Contract
import IOPKnowledge.Security
import IOPKnowledge.Conditioning
import IOPKnowledge.ClaimChain
import IOPKnowledge.RoundAgreement
import IOPKnowledge.RoundReduction
import IOPKnowledge.PartialReduction
import IOPKnowledge.RoundCodec
import IOPKnowledge.ProbBridge
import IOPKnowledge.Query
import IOPKnowledge.JointLaw
import IOPKnowledge.Folding
import IOPKnowledge.RoundDegree
import IOPKnowledge.TriangularObservation
import IOPKnowledge.EncodedFold

/-!
# IOPKnowledge — a reusable round-by-round knowledge-soundness library for ideal IOPs

Protocol-neutral, Mathlib-only. Imports no particular protocol.

| Module | Content |
|---|---|
| `Contract` | the ideal public-coin IOP interface, counting probabilities, the security predicates |
| `Security` | the native state function, claim-chain bad events, `KnowledgeSoundWith`, first-message extractor |
| `Conditioning` | fiber bounds lift to exact conditional probabilities; the per-round `KnowledgeSound` expression |
| `ClaimChain` | round-by-round knowledge soundness from a decoder, a claim chain and a nonnegative ledger |
| `RoundCodec` | compressed round-message codec: decode from the running claim, endpoints, degree, honest reconstruction |

An implementation supplies an `IOP` and discharges the premises of
`IOPKnowledge.ClaimChain.knowledgeSoundWith_of_claimChain`.
-/
