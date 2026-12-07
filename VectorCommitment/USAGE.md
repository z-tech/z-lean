# `VectorCommitment` — Usage

This doc shows the minimal end-to-end flow for using `VectorCommitment` to commit, open, and check. After L1, the example below works for real; at L0, only the typecheck and the size-0 smoke test pass.

---

## 1. The demo hasher

A toy, deterministic hasher over `ZMod 65521`. Non-cryptographic by design — the point is that Rust can mirror the arithmetic bit-for-bit.

```lean
import VectorCommitment

open VectorCommitment

def MyHasher : Type := Unit

instance : MerkleHasher MyHasher where
  Symbol      := ZMod 65521
  Digest      := ZMod 65521
  Salt        := Unit
  decEqDigest := inferInstance
  defaultSalt := ⟨()⟩
  sampleSalt  := fun _ _ => ()
  hashLeaf    := fun _ x _ => x * 31 + 17
  hashNodes   := fun _ cs => (cs.map id).foldl (fun acc d => acc * 31 + d) 1
```

`Salt := Unit` makes this a non-hiding hasher (see [HIDING.md](HIDING.md)).

---

## 2. The shape

A perfect binary tree with 4 leaves (depth 2):

```lean
def shape : PerfectBinary := PerfectBinary.mk 4
```

---

## 3. The scheme

Bundle the hasher value and the shape into a `MerkleCommitment`:

```lean
def scheme : MerkleCommitment MyHasher PerfectBinary :=
  MerkleCommitment.mk () shape
```

---

## 4. Round-trip

Commit to `[1, 2, 3, 4]`, open at indices `{1, 3}`, check the proof:

```lean
def msg : List (ZMod 65521) := [1, 2, 3, 4]

def committed := scheme.commit msg

def opening := Opening.fromMessageIndices msg [1, 3] |>.toOption.get!

def proof := scheme.open msg committed.snd [1, 3]

lemma roundtrip : scheme.check committed.fst.root opening proof = true := by
  native_decide
```

The `native_decide` discharges the goal by actually running `commit` / `open` / `check` at elaboration time.

---

## 5. Cross-checking against `ark-mt`

To use `VectorCommitment` as a correctness oracle for the Rust crate:

1. On the Rust side, instantiate `MerkleHasher` with the same `x * 31 + 17` (leaf) and `acc * 31 + d` (inner) arithmetic, over a matching modular ring (`ZMod 65521` ↔ a `Fp<65521>` newtype).
2. Run `commit` on `[1, 2, 3, 4]` and `open` at indices `{1, 3}`.
3. Compare:
   - the root digest (`committed.fst.root` in Lean ↔ `commitment.root()` in Rust);
   - the digest list inside the opening proof (`proof` in Lean ↔ `OpeningProof::digests()` in Rust).

If both match exactly, the Rust implementation agrees with the Lean spec on this input.

---

## 6. What doesn't work yet at L0

- `commit` / `open` / `check` bodies are `sorry`; the round-trip lemma above only typechecks.
- The real demo arrives at L1. See [ROADMAP.md](ROADMAP.md).
- `HidingVectorCommitment` is a separate typeclass — see [HIDING.md](HIDING.md) to understand why this hasher (`Salt = Unit`) doesn't satisfy it.

---

## 7. For Rust users coming from `ark-mt`

| Rust (`ark-mt`)                    | Lean (`VectorCommitment`)                |
|------------------------------------|----------------------------|
| `MerkleHasher` trait               | `MerkleHasher` typeclass   |
| `MerkleShape` trait                | `MerkleShape` typeclass    |
| `MerkleCommitment<H, S>`           | `MerkleCommitment H S`     |
| `MerkleCommitment::commit(message)`| `scheme.commit msg`        |
| `Opening::from_pairs`              | `Opening.fromPairs`        |
| `OpeningProof<H>`                  | `OpeningProof H`           |
| `CappedMerkleCommitment`           | `CappedMerkleCommitment`   |

Naming convention: Rust `snake_case` becomes Lean `camelCase`; Rust generics `<H, S>` become Lean explicit args `H S`. Otherwise the surface area is intentionally identical so a reader can move between the two crates without re-learning the API.

## Commit and open rows across several Merkle trees

Import `VectorCommitment.Src.Merkle.SeparatedForest` for the draft's **based binary**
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


The [adaptive oracle bound](Properties/Probability/AdaptiveCollision.lean) ports
ajhavlin’s PR #31 proof to an oracle over serialized byte strings. For at most
`q` distinct inputs and uniform κ-bit answers, the probability of a collision is
at most `q(q−1)/2^(κ+1)`. The [separated path lemma](Properties/Lemmas/SeparatedPath.lean)
shows that two recorded paths opening different rows at the same position under one
root contain a collision. Applying the bound to the forest requires proving that the
batch verifier records such a path for each queried row and accounting for all oracle
queries by the adversary and both verification runs.
