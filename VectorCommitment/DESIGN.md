# `VectorCommitment` — the interface

**Spec reference:** *Building Cryptographic Proofs from Hash Functions* (Chiesa & Yogev), chapters "Basic commitment scheme" (§11), "Merkle commitment scheme" (§12), and "Merkle commitment scheme optimizations" (§20). [snargsbook.org](https://snargsbook.org/) · [book source](https://github.com/hash-based-snargs-book/hash-based-snargs-book).
**Rust counterpart:** [`arkworks-rs/ark-vc`](https://github.com/arkworks-rs/ark-vc), the trait crate `ark-vc`.

This document describes the abstract interface in [`Src/Trait.lean`](Src/Trait.lean). See [HIDING.md](HIDING.md) for the two-class hiding rationale, and [CONTRACT.md](CONTRACT.md) for the security contract stated over these classes.

---

## 1. Design principles

1. **The book's three-method core is the API.** `Commit`, `Open`, `Check` — nothing more at the top level.
2. **Every associated type we add is a known concession.** The Rust trait keeps three associated types; Lean inherits the same discipline.
3. **Hiding is a distinct capability, not a parameter of a single scheme.** `VectorCommitment` and `HidingVectorCommitment` are separate typeclasses; downstream code that requires hiding bounds on the second. See [HIDING.md](HIDING.md).
4. **Computability for `Src/`.** Everything under `VectorCommitment/Src/` is `def` (not `noncomputable`), so the tests exercise real round-trips. Probability statements live under `VectorCommitment/Properties/`, `Contract/` and `Instances/` and may be `noncomputable`.

---

## 2. What the book says the API has to cover

| # | Feature | Book reference |
|---|---|---|
| 1 | `Commit : Σ^ℓ → (C, td)` | §12 Def. |
| 2 | `Open : (td, I) → π` on subset `I ⊆ [ℓ]` | §12 Def. |
| 3 | `Check : (C, I, m[I], π) → {0,1}` | §12 Def., Eq. 12.5 |
| 4 | Message alphabet `Σ` | §12 Def. |
| 5 | Hiding via per-leaf salts | §12.6 |

Subset opening is primary, not an extension, and single-index check is derived from it.

---

## 3. Key design choices (with Rust-side anchors)

### 3.1 One interface, many schemes

A scheme is a type `V` with an instance `[VectorCommitment V]`. The instances in this library are the separated forest (`SeparatedForest.Scheme`) and ark-mc (`ArkMc.Scheme`, `ArkMc.BasedScheme`). Downstream protocol theorems (Kilian's Theorem 5.1) bind abstractly on `[VectorCommitment V]`.

### 3.2 Hiding is a separate class

`HidingVectorCommitment V` extends `VectorCommitment V` with `commit_hiding`, which takes its randomness explicitly, as a typed value drawn from a per-key `Randomness` family (for example an exact-length vector of fresh per-leaf salts). Full analysis in [HIDING.md](HIDING.md).

### 3.3 The abstract `VectorCommitment` typeclass mirrors `ark-vc/src/vc.rs`

```lean
class VectorCommitment (V : Type) where
  Alphabet         : Type
  Index            : Type
  UniversalParams  : Type
  CommitterKey     : Type
  VerifierKey      : Type
  Commitment       : Type
  CommitmentState  : Type
  Proof            : Type
  /-- Trusted setup. Returns universal parameters; tests fix the RNG seed. -/
  setup  : (maxLen maxQueries : Nat) → ULift.{0} UInt64 → UniversalParams
  /-- Trim universal parameters to a specific length / query budget. -/
  trim   : UniversalParams → (len queries : Nat) → CommitterKey × VerifierKey
  /-- Commit to a message vector. Returns the commitment and an opaque state
      (containing the trapdoor). -/
  commit : CommitterKey → List Alphabet → Commitment × CommitmentState
  /-- Construct an opening proof for a subset of locations. -/
  «open» : CommitterKey → List Alphabet → Commitment → List Index → List Alphabet → CommitmentState → Proof
  /-- Verify an opening proof. Returns `true` for an honest proof and
      `false` for a forged one. -/
  check  : VerifierKey → Commitment → List Index → List Alphabet → Proof → Bool
```

`ProverChannel` / `VerifierChannel` are deliberately omitted. The Rust trait threads transcripts through the channel for Fiat-Shamir composition. When integrating with [`InteractiveProtocol/Src/Protocol.lean`](../InteractiveProtocol/Src/Protocol.lean), VectorCommitment's `commit` output becomes a `ProverMessage`.

`MultiVectorCommitment` ([`Src/Multi.lean`](Src/Multi.lean)) mirrors `ark-vc/src/mvc.rs`: the same operations over several vectors at once.

---

## 4. Non-goals

- **R1CS / `gadget.rs`.** Lean has no R1CS DSL.
- **Verified compilation to Rust.** `VectorCommitment` is a specification, not a code generator.
