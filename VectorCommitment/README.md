# VectorCommitment

Vector commitments in Lean: an interface with commit, open and check, a runnable Merkle tree, and
a contract that states completeness, position binding and hiding against a random oracle. It
follows Chiesa–Yogev, *Building Cryptographic Proofs from Hash Functions*
([snargsbook.org](https://snargsbook.org)), §11, §12 and §20, and mirrors the Rust crates
[`ark-vc` and `ark-mt`](https://github.com/arkworks-rs/ark-vc).

```lean
import VectorCommitment
```

## Where to start

| Document | Read it for |
|---|---|
| [`USAGE.md`](USAGE.md) | A worked commit, open and check with a toy hasher |
| [`CONTRACT.md`](CONTRACT.md) | What a proof system can ask of a vector commitment (`VCContract`), and how it compares with the commit.golf games |
| [`DESIGN.md`](DESIGN.md) | The architecture and its mapping to the book and the Rust crates |
| [`HIDING.md`](HIDING.md) | Why hiding is a separate typeclass |
| [`ROADMAP.md`](ROADMAP.md) | Milestone history |

## Layout

| Directory | Content |
|---|---|
| [`Src/`](Src/) | The `VectorCommitment` and `HidingVectorCommitment` classes, and the Merkle tree: shapes (perfect binary, k-ary, arbitrary length), capped trees, separated forests. Everything here is computable |
| [`Src/Security/`](Src/Security/) | Abstract security classes (`HasPositionBinding`, `HasHiding`, `HasStraightlineExtractor`, `HasEquivocation`) that higher-level theorems, such as Kilian's, bind on |
| [`Contract.lean`](Contract.lean), [`Contract/`](Contract/) | `VCContract`: `Complete`, `PositionBinding` with an oracle-query budget, `SelectiveOpeningPrivacy`, and `Fulfils` / `HidingFulfils` |
| [`Instances/`](Instances/), [`Profiles/`](Profiles/) | The Merkle commitment draft's based construction and the separated forest as contract instances; alternative binding and privacy games and resource profiles |
| [`Properties/`](Properties/) | Theorems about the Merkle tree, and the random-oracle model |
| [`Examples/`](Examples/), [`Tests/`](Tests/) | Small instances, and `native_decide` round-trip tests with golden values |

## Status

What is proved and builds:

- **Merkle completeness.** `mt_completeness`: honest openings verify for every message and
  position set.
- **Binding and hiding with idealised hashes.** `mt_binding` and `mt_other_binding` assume
  injective leaf and node hashes. `mt_root_hiding` is a structural statement about the root.
- **Random-oracle collision bound.** `coupling_trace_le_collisionBound` bounds collisions among
  the distinct oracle inputs of an adaptive computation.
- **Contract instances.** The draft's based construction is complete whenever its direct
  instance is (`complete_of_direct`). `Examples/DraftDirect` is complete, and
  `Examples/DraftDirectBinding` is a one-byte example with zero binding error.

What is not proved:

- **Random-oracle security of the Merkle tree.** The binding, hiding, extractability and
  equivocation bounds in `Properties/Probability/Instances/` are `sorry` (9 in total), as is
  `birthdayBound` in `Properties/Probability/Collision.lean`. No Merkle construction is yet
  proved to meet `VCContract.PositionBinding`.
- **Distributional hiding.** `mt_privacy` is a `True` placeholder.

What does not build on `main` (Lean v4.35.0, Mathlib `56a0058`):

- `Properties/Lemmas/CollisionLemma.lean` and `Properties/Probability/Collision.lean` fail to
  compile after Mathlib API changes. The modules importing them also fail: the
  `Properties/Probability/Instances/` files, `Properties/Theorems/Extractability.lean`, and the
  `VectorCommitment` umbrella. `ROADMAP.md`'s claim that only one `sorry` remains predates this
  and is out of date.

CI does not build or scan this library. To build the parts that compile:

```bash
lake build VectorCommitment.Contract VectorCommitment.Tests VectorCommitment.Properties.Theorems.Binding
```
