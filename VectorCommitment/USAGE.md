# `VectorCommitment` — Usage

For ark-mc, the construction that implements the whole contract, see
[ARK_MC.md](ARK_MC.md). This file describes the separated forest.

## Commit and open rows across several Merkle trees

Import `VectorCommitment.Instances.SeparatedForest` for the draft's **based binary**
construction with one perfect tree per domain range. Use `SeparatedForest.Profile r d`
to fix the row width, digest width, protocol ID, ordered tree depths and session IDs,
and the leaf and parent hash functions. Query positions are zero-based in the
concatenated forest. The public layout fixes their interpretation.

`commit profile rows salts` takes one 16-byte salt per row and returns ordered roots
and prover state. Pass the state and sorted, distinct global positions to `openRows`.
Use `check` for typed openings or `checkBytes` for a length-delimited payload.
`openingBytes` serializes all queried rows, then all their salts, then the missing
siblings in tree order, bottom-up and left-to-right. Unqueried trees contribute no bytes.
`Scheme` exposes these operations through the existing VC interfaces. Its deterministic
commit uses zero salts. The hiding commit takes an explicit vector of 16-byte salts whose length is the
capacity of the public forest. Applications supply their own randomness source.

Each hash input starts with a 75-byte separator. The fields in order are a 32-byte
protocol ID, 32-byte tree session ID, 2-byte level, 8-byte one-based index within
the level, and 1-byte child count. Integers use big-endian encoding. The root is at
level zero. A leaf appends its row followed by its salt and sets the count to one.
A parent appends its two child digests and sets the count to two. Supply distinct
session IDs for each new tree instance. The implementation checks uniqueness within
each public layout; the application allocates IDs across commitments.

The [BLAKE3 fixture](Tests/SeparatedForestBlake3.lean) uses standard 32-byte BLAKE3
digests over the complete separated input. The [fixture generator](Tests/fixtures/separated_forest_blake3.rs) uses the Rust
`blake3` crate at version 1.8.5 and emits the ten digests in leaf-up order. These bytes define a new profile for Zook integration. Existing
Zook roots use a different hash input. Binding, hiding, and a general completeness
theorem for the separated forest remain proof obligations.

## Collision bound

The [adaptive oracle bound](Oracle/AdaptiveCollision.lean), `coupling_trace_le_collisionBound`, ports
ajhavlin’s PR #31 proof to an oracle over serialized byte strings. For at most
`q` distinct inputs and uniform κ-bit answers, the probability of a collision is
at most `q(q−1)/2^(κ+1)`. The [separated path lemma](Instances/SeparatedForest/Path.lean),
`collision_of_conflicting_paths`, shows that two recorded paths opening different rows at the same position under one
root contain a collision. Applying the bound to the forest requires proving that the
batch verifier records such a path for each queried row and accounting for all oracle
queries by the adversary and both verification runs.
