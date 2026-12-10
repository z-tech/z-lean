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
- The contract's adapter accepts the empty batch (with empty values), because
  the contract asks for completeness on the empty batch; ark-mc itself rejects
  an empty query set.
- Random-oracle statements use `byteOracle κ` (one query per hashed byte
  string) and fixed-width injective digest encodings (`RomConfig.enc`).
- The book's `q + 2L` queries are counted as one budget `q` of distinct oracle
  inputs over the whole experiment, as the contract's `PositionBinding` does.

## What the contract assumes

Taken together, the properties hold in the **programmable random oracle
model**. Only equivocation needs the oracle to be programmable; without it,
the rest hold in the ordinary random oracle model. Binding and completeness
alone need only a collision-resistant hash.

| Contract | Assumption |
|---|---|
| All properties | programmable random oracle |
| All but equivocation | random oracle |
| Completeness and position binding | collision-resistant hash |

| Property | Needs | Why |
|---|---|---|
| Completeness | nothing | It holds for any hash function. |
| Position binding | collision resistance | `colliding_paths` shows that two accepted openings that disagree contain a hash collision. That is an ordinary reduction, with no random oracle. The q(q−1)/2^(κ+1) bound is the same fact computed in the random oracle model. |
| Extractability, multi-extractability | random oracle | The extractor rebuilds the message from the list of hash queries the adversary made (`E : QueryLog → …`). A collision-resistant hash gives it nothing to read, so this cannot follow from collision resistance. |
| Hiding | random oracle | Each leaf is the hash of its symbol with a secret salt. Its digest looks uniformly random only if the hash behaves like a random function, which is more than collision resistance gives. |
| Equivocation | programmable random oracle | The simulator must choose hash answers. Without that it is false (proved). |

The collision-resistance row is stated in Lean as an explicit reduction
(an accepted conflict yields a collision of a level hasher, and
`Encoding.lean` turns that into a collision of the byte hash), not as a
computational game: the contract has no collision-resistance game.

## Status of the book's properties

All files are in `Instances/ArkMc/`. Every entry below is proved: there is no
`sorry`, `axiom` or `native_decide` anywhere in `Instances/ArkMc`, and
`#print axioms` on the main theorems shows only `propext`, `Classical.choice`
and `Quot.sound`. `lake build VectorCommitment` passes.

| Book property (textbook_chapter_draft.tex) | Lean | Needs | Status |
|---|---|---|---|
| Placement validity (l. 348) | `Placement.lean`: `placement_validity` | nothing | Proved |
| Injective byte encoding (l. 672) | `Encoding.lean`: `Sep.bytes_inj`, `sha256Vertex_inj`, `sha256Leaf_inj`, `blake3Message_inj_children`, `sha256Level_collision`, `blake3Level_collision` | nothing | Proved, under `Sep.Fits` (fields fit their byte widths) |
| Completeness (l. 768) | `complete`, `contract_complete`, `complete_based`, `hidingComplete` | nothing | Proved, for valid configurations |
| Colliding paths (l. 800) | `Binding.lean`: `colliding_paths`, `no_conflict`; `Based.lean`: `colliding_paths_based`; `BindingRom.lean`: `log_colliding_paths` (collision in the oracle log) | collision resistance | Proved |
| Binding, ROM bound (l. 832) | `BindingRom.lean`: `binding_rom_canonical`, error q(q−1)/2^(κ+1) | random oracle | Proved for the canonical verifier (1) |
| Binding of an honest commitment (l. 864) | `Security.lean`: `honest_binding` (deterministic); `BindingRom.lean`: `honest_binding_rom`, error q(q−1)/2^(κ+1) | collision resistance (deterministic); random oracle (bound) | Proved (1) |
| Extractability (l. 911) | `Extract.lean`: `RomConfig.extract` (the extractor), `extractable_rom_canonical` (error (q+capWidth)²(maxArity+1)/2^κ), `extractable_rom_canonical_tight` (q(q−1)/2^(κ+1) + q(capWidth + q·maxArity)/2^κ) | random oracle | Proved for the canonical verifier (1) |
| Consistency with the extracted tree (claim, l. 949) | `Extract.lean`: `extract_consistent` (claimed values = extracted values), `extract_opening` (accepted proof = opening of the extracted trapdoor) | random oracle | Proved (2) |
| Multi-extractability (l. 981, l. 997) | `Security.lean`: `multi_extractable_rom`; `Extract.lean`: `multi_extractable_rom_canonical` | random oracle | Proved |
| Cap hiding (l. 1026), cap + opening hiding (l. 1068) | `Privacy.lean`: `privacy_rom'` (contract `SelectiveOpeningPrivacy`, error n·q/2^s + V·q/2^κ; the empty batch is the cap-only case) | random oracle | Proved, with two added hypotheses, each shown necessary (3) |
| Equivocation (l. 1137) | `Equivocation.lean`: `Equiv.equivocation_rom_false`; `ProgEquivocation`, `equivocation_prom_tight` (book's error), `Equiv.progEquivocation_tight` (error n·q/2^s), `equivocation_prom_closed` | programmable random oracle | Proved, with the book's error; false if the simulator cannot program the oracle (proved) (4) |

Notes on statements that differ from a first reading of the book:

1. **Canonical verifier.** The ROM bounds are stated for `romVerifier`
   (`RomVerify.lean`), whose every level hash is one oracle query of exactly the
   hashed bytes. The contract's `VerifierModel.faithful` fixes a verifier's
   verdict under every oracle but not which points it queries; the proofs read
   the hashed inputs from the query log. Whether the bounds hold for every
   faithful verifier is open (no counterexample is known).
2. **Opening of the extracted trapdoor.** The accepted proof equals the
   canonical opening read off the extracted tree, not `openProof` recomputed
   under an oracle consistent with the log: `Counterexample.opening_ne_openProof`
   shows the latter can differ when a sibling subtree is not in the log. The
   query set must be nonempty (the adapter accepts the empty batch without a
   proof).
3. **Hiding hypotheses.** Both are necessary, and both counterexamples are
   proved. `hcoins` (the prover model's coins do not depend on the oracle):
   without it a faithful model can switch to public salts away from the
   reference oracle (`privacy_rom_without_hcoins_false`, `CoinsCounter.lean`;
   one symbol, 2-bit salts, an observer with one query separates two messages
   with probabilities ≥ 255/256 and 1/256). `hfit` (`n < 2^64`, fewer than
   `2^16` levels): without it leaves `0` and `2^64` share a separator, so equal
   symbols with equal salts give equal digests and an observer with no queries
   separates two messages (`privacy_rom_without_hfit_false`, `FitCounter.lean`;
   `n = 2^64 + 1`, 0-bit salts, cap = leaves). The level-wrap half of `hfit` is
   not separately refuted.
4. **Equivocation needs a programmable oracle.** With a simulator that can
   only query the oracle, equivocation is false for every realistic salt and
   digest size (`Equiv.equivocation_rom_false`; the cap is fixed before the
   values, and two values cannot both open). The book's proof conditions hidden
   labels, i.e. programs the oracle. `ProgEquivocation` lets the opening stage
   hand the observer a programmed log; it is proved with the book's error and
   with the sharper `n·q/2^s`.

`Oracle.lean` is a general library on the lazy random oracle used above:
identical-until-bad, guessing hidden salts, fresh answers, bad answers.
