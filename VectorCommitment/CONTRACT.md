# The vector-commitment contract

A proof-system client fixes a public vector length, commits to a message of that length, and asks to open a batch of positions. It needs to know which values the verifier accepts and what an opening reveals. The contract states those obligations using the existing commit, open, and check operations. The Merkle draft supplies a construction that can be checked against them.

## What a client can ask for

| Claim | What Lean requires |
|---|---|
| `VCContract.Complete I` | For every message of the public length and every sorted, distinct batch of in-range positions, committing and opening the message passes the real verifier with the corresponding message values. |
| `VCContract.PositionBinding vm q ε` | An adversary wins if both batches verify against the same commitment and disagree at any shared position. The probability of winning is at most ε for an experiment using at most q distinct random-oracle inputs across the attack and both verifications. |
| `VCContract.HidingComplete I` | Honest batch verification succeeds for every allowed choice of commitment randomness. |
| `VCContract.SelectiveOpeningPrivacy pm q ε` | For a single batch fixed before commitment, a simulator given its positions and values produces a commitment and proof. Every observer making at most q oracle calls distinguishes the real and simulated views with probability gap at most ε. |

`Fulfils` bundles completeness and binding. `HidingFulfils` bundles randomized completeness, binding, and privacy, with separate budgets and errors. The public instance `I` fixes the keys, length, and position numbering. Security claims name their random-oracle model. Its verifier program must agree with the scheme's actual check for every fixed oracle. The privacy model must also agree with its commit and open operations. A concrete hash requires its own security argument. [Lean definitions](Contract.lean)

For example, suppose both batches open position 5. Acceptance of a proof for positions {1, 5} and a proof for {5, 8} under one commitment is a binding break if they give different values at 5. No second copy of an entire batch or knowledge of the original message is required to formulate this event. [Pure acceptance predicate and binding game](Contract.lean)

## What commit.golf asks of a scheme

Yukon’s 64→32 Pareto track fixes a vector of 2²⁴ entries, 256 bytes per entry, a single 32-byte commitment, and a scored batch of 128 distinct positions. It compares **two worst-case bounds**: cycles for one full commit plus one opening, and bytes of auxiliary opening proof. The opened values and indices are already inputs to verification. The track excludes them from the proof-byte score. The linked track charges 8 model cycles per compression and 30 per forward or inverse permutation call. A Zook forest with several public roots would need a binding construction that authenticates those roots under one 32-byte commitment to meet that interface. [Track and dimensions](https://www.yukon.org/commit-golf?track=commit-golf-64-32-pareto) · [Pinned rules](https://github.com/Layr-Labs/commit.golf/blob/af0566c1027c0f17178fbdaa6bec3da52d03f815/RULES.md)

The same conflicting-opening event supports different security claims depending on **whose hash calls count**. Yukon bounds the joint probability of a break and an adversary spending at most q calls by q/2¹²⁰ for q ≥ 1. Repeated calls count. Both checks use the same sampled primitives, and their calls are outside the adversary budget. Our shared-trace collision theorem instead counts distinct inputs in the whole experiment. Transferring that result requires accounting for verifier work and translating the bound. [Yukon binding game](https://github.com/Layr-Labs/commit.golf/blob/af0566c1027c0f17178fbdaa6bec3da52d03f815/CommitGolf/Binding.lean)

For hiding, Yukon lets the adversary query the primitives **before choosing** two messages and a batch on which their values agree. It retains state, sees an honest commitment and opening for one message, and can query again. The batch cardinality is fixed for the game. Every cardinality, including zero, has to satisfy the statistical distance bound min(1, (t+1)/2¹²⁰), with a shared adversary budget t across the two stages. Our simulator contract makes a different claim for a preselected message and batch. A conversion between the two requires a proof. Zook derives queries from its Fiat–Shamir transcript, so a transfer to that protocol must also justify the timing of query selection. [Yukon hiding game](https://github.com/Layr-Labs/commit.golf/blob/af0566c1027c0f17178fbdaa6bec3da52d03f815/CommitGolf/Hiding.lean) · [Exact error target](https://github.com/Layr-Labs/commit.golf/blob/af0566c1027c0f17178fbdaa6bec3da52d03f815/CommitGolf/Parameters.lean)

Yukon derives its scheme from the submitted machine programs. Its certificate also covers success, termination, query limits for honest commit/open/check, proof size, and execution cost. Its fixed-width compression function and bidirectional permutation differ from our byte-string random oracle. In particular, even the draft’s 75-byte separator exceeds the 64-byte compression input. Costing a parent as a single such call needs an actual encoding and implementation that justifies the count. [Machine and security certificate](https://github.com/Layr-Labs/commit.golf/blob/af0566c1027c0f17178fbdaa6bec3da52d03f815/CommitGolf/Statements.lean)

The branch provides three optional Lean profiles for proofs with these requirements:

| Obligation | Lean entry point |
|---|---|
| Count every adversarial call, including repeats, and check whether a winning run stays within budget | [`AdversaryQueries.PositionBinding`](Profiles/AdversaryQueries.lean) |
| Compare two honest views when a first-stage adversary can use oracle replies to select agreeing messages, positions and retained state | [`TwoStagePrivacy.Indistinguishable`](Profiles/TwoStagePrivacy.lean) |
| Prove a fixed byte width for a losslessly encoded public commitment | [`Resources.RandomizedWidth`](Profiles/Resources.lean) |
| Certify separate honest commit/open/check call bounds, and separate worst-case prover costs and auxiliary opening bytes for a given batch size | [`Resources.RandomizedBounds`](Profiles/Resources.lean) |

For the existing Zook forest format, Lean proves that the auxiliary payload has **16 bytes per disclosed salt plus one digest per transmitted sibling**. The full opening adds the disclosed rows. At Yukon's dimensions those rows alone occupy 32,768 bytes for one scored batch. An uncompressed root list costs one digest per tree. These are serialization facts; a scored proof also needs an upper bound on the number of siblings over every permitted batch. [Forest size theorems](Instances/SeparatedForestSizes.lean)

## Mapping the Merkle Commitment Draft

| Draft object | Role in the contract |
|---|---|
| Floorplan, placement, public length n, protocol and session identifiers | Public configuration. Committer and verifier use the same configuration. A general draft instance admits a length from 1 to its capacity. The forest adapter fixes n to the sum of its tree capacities. |
| Message symbol, possibly a row of field elements | One entry in the commitment alphabet. A queried position opens the whole symbol. |
| Root rt and prover state td | Public commitment and private opening state. Zook's forest extends the single-root form with an ordered list of roots. |
| `MT.Commitdirect` | The direct scheme absorbs message symbols in its bottom internal level. The one-level Lean example uses identity recoding, a public arity up to 255, zero padding, and the real-child count in the root separator. |
| `MT.Commitbased` | The leaf layer recodes each symbol and hashes it with its own salt and vertex separator. The resulting vector of leaf digests goes into the same direct scheme. Its internal addresses and placement stay fixed. |
| `MT.Open` and `MT.Verify` | The contract passes the public query positions and claimed values to the verifier. The authentication data supplies auxiliary siblings and, in based mode, the queried salts. Based verification reconstructs just the queried leaf digests and calls direct verification. |

For the 128-bit profile, each hash receives the 75-byte encoding of protocol ID, session ID, level, one-based vertex index, and real-child count. Query indices exposed by the Lean API start at zero. The draft permits heterogeneous levels, variable arities, and promotion of leftovers. These are properties of the direct floorplan. A concrete implementation must check its alphabet and placement rules when it admits such a plan. [Shared separator](Src/Merkle/Separator.lean) · [Based construction](Instances/DraftBased.lean)

## What is proved

* **Direct example.** `DraftDirect.complete` covers every supported length and legal batch for a one-level direct tree, including a partial block. `constantHash_break` exhibits two honestly generated, conflicting openings under one root for a constant hash. That profile also satisfies the completeness theorem. A second one-row example puts the message byte in its root and satisfies the full binding-only contract with zero error. These two profiles let a reader see exactly what the binding field adds. [Direct construction and counterexample](Examples/DraftDirect.lean) · [Binding-only example](Examples/DraftDirectBinding.lean)
* **Based construction.** `MerkleDraft.Based.complete_of_direct` lifts honest-opening correctness of a supplied direct instance to its salted leaf wrapper for every message, salt vector, and batch. The typeclass adapter lifts this result to `VCContract.HidingComplete`. A singleton salt type models binding-only based mode. [Leaf construction](Instances/DraftBased.lean) · [Contract adapter](Instances/DraftBasedContract.lean)
* **Zook forest.** `SeparatedForest.Contract.hidingComplete_iff` reduces randomized completeness to an explicit statement about the existing forest's commit, open, and check implementations. Proving that statement for every well-formed forest remains open. For binding, the recorded-path collision lemma and adaptive oracle bound are available. Applying them requires extracting the recorded path for each queried row from the batch verifier. Selective-opening privacy for this forest also remains open. [Forest adapter](Instances/SeparatedForestContract.lean) · [Path lemma](Properties/Lemmas/SeparatedPath.lean) · [Oracle bound](Properties/Probability/AdaptiveCollision.lean)

Inspect the contract and the proof status in Lean:

```lean
import VectorCommitment.Contract
import VectorCommitment.Examples.DraftDirectBinding
import VectorCommitment.Instances.DraftBasedContract
import VectorCommitment.Instances.SeparatedForestContract

#print VCContract.Fulfils
#print VCContract.HidingFulfils
#check DraftDirect.complete
#check DraftDirect.constantHash_break
#check DraftDirect.Transparent.fulfils
#check MerkleDraft.Based.complete_of_direct
#check SeparatedForest.Contract.hidingComplete_iff

-- The one-level direct proof supplies the premise for the salted construction.
example {Row Enc Salt : Type} (p : DraftDirect.Profile)
    (L : MerkleDraft.Based.Leaves (DraftDirect.instanceFor p) Row Enc Salt) (fixed : Salt) :
    VCContract.HidingComplete (MerkleDraft.Based.instanceFor L fixed) :=
  MerkleDraft.Based.hidingComplete_of_direct L fixed (DraftDirect.complete p)
```
