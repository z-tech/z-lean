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
import IOPKnowledge.StepRule
import IOPKnowledge.StepSequence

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
| `StepRule` | one round certificate for any message type and challenge type; polynomial, finite-domain-sum and linear-code instances; encodings and masks |
| `StepSequence` | a chain of steps with different rules: error at most the sum of the per-step errors, against adaptive provers |

An implementation supplies an `IOP` and discharges the premises of
`IOPKnowledge.ClaimChain.knowledgeSoundWith_of_claimChain`.
-/
