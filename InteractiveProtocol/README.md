# InteractiveProtocol

A generic interface for public-coin interactive protocols: the verifier's messages are uniformly
random challenges, and the prover may adapt each message to the challenges seen so far.
[`SumcheckProtocol`](../SumcheckProtocol/) instantiates it.

```lean
import InteractiveProtocol
```

## Contents

| Module | Content |
|---|---|
| [`Src/Protocol.lean`](Src/Protocol.lean) | `PublicCoinProtocol S C n`: `n` rounds, challenges from `C`, prover message types per round, transcript, and the verifier's decidable acceptance predicate. `Prover` is an adaptive prover; `generateTranscript` runs it against a challenge vector |
| [`Properties/Probability.lean`](Properties/Probability.lean) | `probEvent` and `probAccept`: exact rational probabilities over uniform challenge vectors |
| [`Properties/Soundness.lean`](Properties/Soundness.lean) | `hasSoundnessError` (every prover is accepted on false statements with probability at most `ε`) and `hasPerfectCompleteness` |
| [`Properties/IPClass.lean`](Properties/IPClass.lean) | The class IP: `IPCertificate` and `InIP`, plus `InIPFamily` for protocols indexed by input size. Shamir's `IP = PSPACE` is not proved |

## Relation to `IOPKnowledge`

This library has interactive proofs only: there are no oracles and no knowledge soundness or zero
knowledge. For interactive oracle proofs and those properties, use
[`IOPKnowledge`](../IOPKnowledge/). The two libraries do not depend on each other.

## Status

No `sorry` and no user-declared `axiom`. CI checks this and compiles the library through
`SumcheckProtocol`.
