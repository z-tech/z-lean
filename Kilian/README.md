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
argumentError ≤ ε_PCP(n) + εVC + ε
```

where `ε_PCP` comes from [`PCP`](../PCP/)'s `HasSoundness`; the theorem holds for any PCP that
provides that class.

The proof goes through Lemma 5.3 ([`Properties/Lemma53.lean`](Properties/Lemma53.lean)) and the
rewinding reductor of Construction 5.5 ([`Properties/Reductor.lean`](Properties/Reductor.lean)).

## What the theorem assumes

Besides `HasSoundness`, `kilian_soundness` takes these hypotheses (`Lemma53.lemma53` takes all
but `hwf`):

- `h_case1`: the probability, over `Lemma53.experiment`, of `Lemma53.disagreeingAnswers` (the
  verifier accepts and the adversary's answer differs from the reductor's string `Π̃` at a
  position the reductor covered) is at most `εVC`. No commitment scheme in this repository
  proves it.
- `h_per_pos`: each position below `ℓ` is queried by the verifier and missed by the rewinding
  samples with probability at most `1/N` (true when the samples are i.i.d.). It bounds case 2
  through `Lemma53.bound_case2`.
- `hwf` (`WellFormedVerifier`): the verifier rejects replies of the wrong length; and
  `h_queries_bound`: queries stay below the proof length `ℓ`.

`h_case1` cannot yet be proved for a hash-based scheme such as ark-mc. In
`Lemma53.experiment` the commit phase, the reductor and the response phase each run under
their own `OracleComp.simulateQ`, which starts from `QueryLog.empty`, so the three phases see
independent oracles. `VectorCommitment.check vk` is a pure function that makes no oracle
query, `vk` is a fixed argument of the experiment, and `Adversary` has no query budget.

Future work: restate the experiment as a single oracle computation whose commitment check is
a `VCContract.VerifierModel` ([`VectorCommitment/Contract/Model.lean`](../VectorCommitment/Contract/Model.lean)).
Then `VCContract.PositionBinding`, which ark-mc is proved to satisfy, would bound case 1.

## Status

No `sorry` and no user-declared `axiom`. `kilian_soundness` depends only on `propext`,
`Classical.choice` and `Quot.sound`. CI builds the library and scans it.
