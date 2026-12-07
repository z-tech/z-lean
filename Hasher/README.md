# Hasher

Typeclasses for hash functions, one per call shape. They mirror the Rust traits in
[`ark_interop`](https://github.com/z-tech/z/blob/main/crates/interoperability/src/hasher.rs), so
Lean and Rust code bind on the same interface.

```lean
import Hasher
```

| Class | Shape | Use it for |
|---|---|---|
| [`Compress K H`](Compress.lean) | `K` digests to one | Merkle internal nodes (`K = 2` for binary trees) and other fixed-arity compression |
| [`HashValue H`](HashValue.lean) | one value to one digest | Merkle leaves, commitments to a single value |
| [`VarArityHash H`](VarArityHash.lean) | variable-length input to one digest | Fiat–Shamir transcripts and other genuinely variable inputs. Prefer the fixed-shape classes when they fit |
| [`DomainEncoded S`](DomainEncoded.lean) | scope value to a `UInt64` domain tag | Domain separation |

Domain separation is part of the hasher's state, not a method argument, so a call site cannot
forget it. The encoding must be injective on each consumer's scope space.

The classes carry no security assumptions. Security properties of a concrete hash, such as
collision resistance or behaving as a random oracle, are stated where they are used, for example
in [`VectorCommitment`](../VectorCommitment/).

## Status

Definitions only; no theorems and no `sorry`. CI does not build this library; `lake build Hasher`
builds it.
