# IOPKnowledge

Security definitions for public-coin interactive oracle proofs (IOPs), and reusable components for
proving that a protocol meets them. A protocol supplies an `IOP` and proves `IOP.Fulfils`:
perfect completeness, round-by-round knowledge soundness, honest-verifier zero knowledge and a
query bound.

```lean
import IOPKnowledge        -- the contract and the proof components
import IOPKnowledge.Stage  -- the stage layer (separate build target)
```

The library imports no particular protocol. It depends on Mathlib and a few `LinearCodes`
modules (uniform laws and code definitions). [Zook](https://eprint.iacr.org/2026/391)'s Lean
proof is built on it.

## The contract

[`Contract.lean`](Contract.lean) (namespace `IOPContract`) is the specification. It follows
Chiesa–Yogev, *Building Cryptographic Proofs from Hash Functions*
([snargsbook.org](https://snargsbook.org)), with the book's notation and numbering.

| Lean | Book |
|---|---|
| `IOP`, `Query` | public-coin IOP, §23.1, Def. 23.1.3 |
| `Complete` | perfect completeness, Def. 23.1.1 |
| `View`, `ZeroKnowledge` | honest-verifier zero knowledge, Defs. 23.1.7, 23.1.8 |
| `StateFunction`, `KnowledgeSound` | round-by-round knowledge soundness, Defs. 31.1.1, 31.1.6 |
| `QueryComplexity` | query complexity, §23.1 |
| `Fulfils` | all four together, with errors `κ` (per round), `ζ` and query counts `q` |

Probabilities are exact rationals over finite, nonempty coin spaces. Two departures from the book:

- Running time is not expressed. The extractor and simulator are arbitrary functions, not
  polynomial-time ones.
- The relation must be decidable, so that events mentioning it can be counted.

The contract is about the ideal IOP: the verifier reads proof strings directly. Compiling an IOP
to a non-interactive argument with commitments and Fiat–Shamir is not covered here.

## Proving round-by-round knowledge soundness

| Module | Content |
|---|---|
| [`Security`](Security.lean) | The state function built from a claim chain (`nativeState`), its bad events (`chainBad`), the named predicate `KnowledgeSoundWith`, and the first-message extractor |
| [`ClaimChain`](ClaimChain.lean) | **`knowledgeSoundWith_of_claimChain`**: a decoder for the first message, a chain of per-round claims and a per-round error bound give round-by-round knowledge soundness; `knowledgeSound_of_claimChain` gives the contract predicate |
| [`Conditioning`](Conditioning.lean) | Bounds on fibers of a product coin space become exact conditional probabilities; the per-round `KnowledgeSound` expression |
| [`Example`](Example.lean) | A standalone instance of `knowledgeSoundWith_of_claimChain` (build target `IOPKnowledgeExample`). Its extraction problem is trivial on purpose; it shows the interface |

Scope of `ClaimChain`: the extractor decodes the witness from the first prover message only. The
caller supplies the bound for each round; the theorem does the bookkeeping across rounds.

## Components for sumcheck-style protocols

| Module | Content |
|---|---|
| [`RoundReduction`](RoundReduction.lean), [`RoundAgreement`](RoundAgreement.lean) | `round_reduction_prob`: if the incoming claim is false, the outgoing claim is true with probability at most `d / \|F\|`. Any field, challenge drawn from the whole field |
| [`PartialReduction`](PartialReduction.lean) | The first `k` rounds of an `n`-round reduction on their own: `honest_preservation`, and `adaptive_soundness` (error `k·d / \|F\|` against adaptive provers) |
| [`StepRule`](StepRule.lean) | `Separates next valid e`: two distinct valid objects give the same outgoing claim on at most `e` challenges. `step_prob`: under that, a false incoming claim gives a true outgoing claim with probability at most `e / \|Chal\|`, for any object, challenge and claim types. The count `e` is unchanged by an injective re-encoding of the message (`comap`), a term that depends only on the challenge (`add_challenge_term`), or a mask fixed before the challenge (`sub_mask`). Instances: polynomials of degree `≤ d` at a field point (`poly_separates`, `e = d`); a round that sums over any finite domain (`domain_sum_step_prob`), with the Boolean round re-derived as `round_reduction_prob_of_step`; codewords of a linear code with minimum distance `≥ δ` at a random coordinate (`code_separates`, `e = n − δ`); message symbols sent through a linear encoder (`encoder_separates`, `code_step_prob`) |
| [`StepSequence`](StepSequence.lean) | `sequence_soundness`: a run of `n` steps, each with its own object type, challenge type, check and rule. If the initial claim is false, every check passes and the final claim is true with probability at most `∑ j, err j / \|Chal j\|`, against adaptive provers. Full run only (no stop after `k < n` steps) |
| [`RoundDegree`](RoundDegree.lean) | `Deg d f` with closure lemmas, and the hypercube round function with its degree, endpoint and causality laws |
| [`RoundCodec`](RoundCodec.lean) | Round messages sent without the linear coefficient, recovered from the running claim. Any characteristic |
| [`Folding`](Folding.lean) | `foldN` / `foldsN`: folds of the form `g c + θ (g (c + half) − g c)`, correct in every characteristic, with `foldsN_rel` and `foldsN_congr` |
| [`EncodedFold`](EncodedFold.lean) | A degree-bounded sum claim folded through a code: the word is far from the code, or the folded message is unique |
| [`Query`](Query.lean) | Read sets, answer tables and locality of the verifier's query programs |

## Components for zero knowledge

| Module | Content |
|---|---|
| [`JointLaw`](JointLaw.lean) | Equal laws on every fiber give equal joint laws; equal laws survive post-processing |
| [`ProbBridge`](ProbBridge.lean) | Converts between the contract's `prob` (Boolean events) and `LinearCodes.seedProb` (propositions) |
| [`TriangularObservation`](TriangularObservation.lean) | Joint observations of independent masks whose offsets depend on earlier coins (`joint`, `simulate`) |

## The stage layer

[`Stage.lean`](Stage.lean) lets you write a protocol as a block of stages (`skip`, `atom`, `seq`,
`foreach`) and compile it to an `IOP`. Knowledge soundness, completeness and honest-verifier zero
knowledge then follow from per-stage facts:

- `StageProgram.Block.compiled_knowledge`: round-by-round knowledge soundness of the compiled IOP
  from each row's error certificate.
- `LocalProver.complete`, with `steps_seq` and the `foreach` lemmas: completeness composed through
  `seq` and `foreach`, without index casts in client code.
- `Authoring.hvzk`: honest-verifier zero knowledge with error 0 from the law of the read answers.

[`Stage/Examples/`](Stage/Examples/) has worked clients: fold tests, loops, sumcheck, sublinear
spot-check verifiers and masked openings. Build with `lake build IOPKnowledgeStage
IOPKnowledgeStageExamples`.

## Other modules

These modules are not imported by `IOPKnowledge.lean`. Import them by name.

| Module | Content |
|---|---|
| [`Model`](Model.lean) | An IOP model with per-round errors, budgets and a named relation; `capstone_of_parts` assembles the contract from its parts |
| [`Encoding`](Encoding.lean) | Encodings between relations, and pulling the contract back along them |
| [`PerfectSimulation`](PerfectSimulation.lean), [`ObservableHistory`](ObservableHistory.lean) | Zero distinguishing advantage from an exact law; verifier histories with unread cells filled by zero |
| [`SpotCheck`](SpotCheck.lean), [`PolynomialTest`](PolynomialTest.lean), [`AffineOpening`](AffineOpening.lean) | Spot checks on codewords, random evaluation tests, and one random scalar blinding several linear measurements |
| [`CodecInterpolation`](CodecInterpolation.lean), [`CubicConstraint`](CubicConstraint.lean), [`TableExtension`](TableExtension.lean), [`HonestRounds`](HonestRounds.lean), [`PrefixScan`](PrefixScan.lean) | Sumcheck building blocks: recovering a message from evaluations, R1CS round coefficients, Boolean tables and their multilinear extensions, honest replay, prefix runs |
| [`BlockLayout`](BlockLayout.lean), [`MaskCoordinates`](MaskCoordinates.lean), [`CheckedSearch`](CheckedSearch.lean), [`MonotoneSearch`](MonotoneSearch.lean) | Layout and parameter-search utilities |

## Status

No `sorry` and no user-declared `axiom` anywhere in this directory. CI checks this with a text
scan. The main theorems (`knowledgeSoundWith_of_claimChain`, `round_reduction_prob`,
`adaptive_soundness`, `step_prob`, `sequence_soundness`, `compiled_knowledge`) depend only on
`propext`, `Classical.choice` and `Quot.sound`.

CI compiles every module in this directory, including those the umbrella does not import, the
standalone example and the stage-layer examples. To build them locally:

```bash
lake build IOPKnowledge IOPKnowledgeExample IOPKnowledgeStage IOPKnowledgeStageExamples
```
