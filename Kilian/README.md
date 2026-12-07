# Kilian

Kilian's protocol, which compiles a PCP and a vector commitment into a three-message argument,
and its soundness theorem from Chiesa, Dall'Agnol, Guan, Spooner and Yogev,
[*Untangling the Security of Kilian's Protocol*](https://eprint.iacr.org/2024/1434), §5.

```lean
import Kilian
```

## The protocol

1. The prover commits to the whole PCP string.
2. The verifier sends the PCP verifier's randomness `ρ`.
3. The prover opens the positions the PCP verifier queries on `ρ`.

The verifier accepts if every opening verifies and the PCP verifier accepts the opened values.
[`Src/Construction.lean`](Src/Construction.lean) has the transcript; [`Src/Honest.lean`](Src/Honest.lean)
has the honest prover and `verifyTranscript`.

## The theorem

`kilian_soundness` ([`Properties/Theorem51.lean`](Properties/Theorem51.lean)), Theorem 5.1: for
every adversary and every `ε > 0`,

```
argumentError ≤ ε_PCP(n) + ε_VC(κ, q) + ε
```

where `ε_PCP` comes from [`PCP`](../PCP/)'s `HasSoundness` and `ε_VC` from
[`VectorCommitment`](../VectorCommitment/)'s `HasPositionBinding`. The theorem is abstract in
both: it holds for any PCP and vector commitment that provide those classes. It also takes three
hypotheses that a concrete instantiation must discharge: the verifier rejects replies of the
wrong length, queries stay within the proof length, and each position is missed by the
rewinding samples with probability at most `1/N` (true when the samples are i.i.d.).

The proof goes through Lemma 5.3 ([`Properties/Lemma53.lean`](Properties/Lemma53.lean)) and the
rewinding reductor of Construction 5.5 ([`Properties/Reductor.lean`](Properties/Reductor.lean)).

No concrete instance is provided. In particular no Merkle tree is yet proved to satisfy
`HasPositionBinding` (see [`VectorCommitment`](../VectorCommitment/README.md#status)).

## Status

**`Properties/Theorem51.lean` does not compile on `main`** (Lean v4.35.0, Mathlib `56a0058`):
two steps of the proof (lines 373 and 413) fail after Mathlib API changes. The rest of the
library builds. The file has no `sorry`, but its docstring's statement that the theorem is fully
proved holds again only once the proof is repaired.

CI does not build this library; `lake build Kilian` builds it.
