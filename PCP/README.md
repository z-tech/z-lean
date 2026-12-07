# PCP

An abstract interface for probabilistically checkable proofs (PCPs), used by
[`Kilian`](../Kilian/) to compile a PCP into an argument.

```lean
import PCP
```

| Module | Content |
|---|---|
| [`Src/Trait.lean`](Src/Trait.lean) | `PCPSystem P`: statement, witness and relation, alphabet, randomness and its distribution, proof length, query complexity, honest prover, verifier queries and decision; `language` and `readAt` |
| [`Src/Security/Soundness.lean`](Src/Security/Soundness.lean) | `HasSoundness P`: a soundness error bound together with its proof. Kilian's theorem consumes PCP soundness through this class |
| [`Probability.lean`](Probability.lean) | `delta_compl_pow_le`: `δ(1 − δ)^N ≤ 1/N`, the inequality behind the missing-positions case of Kilian's soundness proof |

The class is modelled on [`VectorCommitment`](../VectorCommitment/)'s: typed associated members,
and no probabilistic content in the class itself. No concrete PCP is provided.

## Status

No `sorry` and no user-declared `axiom`. CI builds the library and scans it.
