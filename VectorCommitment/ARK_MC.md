# The ark-mc construction in the vector-commitment contract

[ark-mc](https://github.com/arkworks-rs/pq/tree/main/crates/merkle-commitment) is a
Rust Merkle commitment library. Its construction is defined in its
[construction document](https://github.com/arkworks-rs/pq/blob/main/crates/merkle-commitment/docs/tex/construction.tex)
and its security properties in a textbook chapter draft
(`docs/tex/textbook_chapter_draft.tex` in the same repository, "the book" below).
This file reviews what `VectorCommitment` could already say about it, and
records what this branch adds.

## Review of `VectorCommitment` on `main` (5cd3c03)

### What the contract says

`VCContract` ([Contract.lean](Contract.lean), [CONTRACT.md](CONTRACT.md)) fixes a
public instance (keys, length, position numbering) and states, over the
`VectorCommitment` / `HidingVectorCommitment` classes:

| Claim | Meaning |
|---|---|
| `Complete I` | honest batch openings verify, every message and sorted batch |
| `HidingComplete I` | the same for every choice of commitment randomness |
| `PositionBinding vm q ε` | two accepted claims under one commitment never disagree at a shared position, except with probability ε, in a lazy random-oracle game with a budget of q distinct oracle inputs |
| `SelectiveOpeningPrivacy pm q ε` | a simulator given only the batch and its values produces commitment and proof, ε-indistinguishable to q-query observers |

`Fulfils` = complete + binding; `HidingFulfils` = complete + binding + privacy.

### What is proved on `main`

- The contract machinery: `bindingGame_accepts_iff`, and
  `positionBinding_zero_of_no_break` (a scheme with no accepted conflicting pair
  under the pure checker has binding error 0 against adaptive oracle attackers).
- `DraftDirect`: a **one-level** direct tree (one internal vertex, arity ≤ 255,
  partial last block) is `Complete`; a constant hash breaks binding; a
  transparent one-byte profile `Fulfils` with error 0.
- `MerkleDraft.Based.complete_of_direct` / `hidingComplete_of_direct`: a salted
  leaf layer over any complete direct instance is (hiding-)complete.
- `SeparatedForest` (Zook's binary forest): completeness reduced to an explicit
  statement (`hidingComplete_iff`), not proved.
- The older `MerkleCommitment` over `PerfectBinary`: completeness and binding
  under an injective hash; the ROM bounds for binding, extractability, hiding and
  equivocation in `Properties/Probability/Instances/*ROM.lean` and
  `Properties/Theorems/Equivocation.lean` are `sorry`.

### Where it cannot express ark-mc

1. **Separator.** `MerkleDraft.separator` is 75 bytes, big-endian, with a
   one-based index and no message length. ark-mc hashes an 83-byte separator,
   little-endian, zero-based, that also binds the message length `n`
   (`pid ‖ sid ‖ n(8) ‖ level(2) ‖ index(8) ‖ count(1)`).
2. **`MerkleHasher.hashNodes : H → List Digest → Digest`** receives no position;
   the domain separation in `Hasher/DomainEncoded.lean` is per hasher instance,
   not per vertex. ark-mc's vertex hash is a function of the separator.
3. **Shapes.** The only multi-level instances are perfect binary / perfect k-ary
   trees (`Shape.lean`) and binary forests. ark-mc has per-level arity and
   hasher, any length `1 ≤ n ≤ c·∏ aⱼ`, a cap of up to `c` digests, ragged
   vertices zero-padded with the real-child count in the separator, and a
   placement that may promote leftovers unhashed to the next level.
4. **Openings.** ark-mc transmits a pruned multiproof: per level, the siblings
   of the touched vertices that the verifier cannot recompute, in index order.
5. **Direct vs. based.** ark-mc's direct trees hash the symbols in the bottom
   internal level, with no leaf hash; the existing `MerkleHasher` always has a
   `hashLeaf`. `MerkleDraft.Based` covers based trees, but is tied to the
   75-byte separator.

## What this branch adds: [`Instances/ArkMc`](Instances/ArkMc)

A specification of the construction as ark-mc implements it, with the book's
properties stated against it. Proof status is in the table at the end of this
file, kept current as the work proceeds.

Assumptions of the model (each is a restriction of the book's generality that
ark-mc's shipped hashers satisfy):

- One item alphabet `α` for every level: the adapters are folded into the
  hashers. Promotion requires this anyway, and every ark-mc preset uses one
  digest type throughout (32-byte SHA-256 digests, 28-byte BLAKE3 digests;
  direct trees over 32-byte symbols for SHA-256).
- A level hasher sees the separator and the **real** children only; padding is
  the hasher's business. The byte layouts in `Encoding.lean` show that the
  padded SHA-256 and keyed-BLAKE3 encodings are injective, which is what turns
  a collision of the abstract hasher into a collision of the byte hash.
- The placement is an input (one carry bit per level), as in the book; the
  minimum-hash dynamic program is not formalised, only validity.
