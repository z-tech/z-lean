# z-lean

z-lean is a suite of [Lean 4](https://lean-lang.org/) libraries for formalizing hash-based proof systems. This repository contains machine-checked definitions and security proofs for the main components of these systems: interactive oracle proofs, vector commitments, linear codes, and sumcheck.

Each library can be imported on its own. Together they cover the components from which a complete protocol and its security proof are assembled.

**WARNING:** This is research code under active development. APIs change between commits, and some theorems are stated but not yet proved (see [Verification](#verification)).

## Directory structure

This repository contains four groups of Lean libraries:

* [**IOP**](#iop): Interactive oracle proofs and their security definitions, with round-by-round knowledge soundness and composition of protocols from stages.
* [**VectorCommitment**](#vectorcommitment): Vector commitments and Merkle trees, and Kilian's protocol for compiling a PCP into an argument.
* [**LinearCodes**](#linearcodes): Linear codes, a runnable Reed–Solomon encoder, and mutual correlated agreement.
* [**Sumcheck**](#sumcheck): The sumcheck protocol, with a computable prover and verifier and proofs of completeness and soundness.

### IOP

* [`IOPKnowledge`](IOPKnowledge/): A security contract for public-coin IOPs covering completeness, knowledge soundness, privacy, and query bounds. Round-by-round knowledge soundness follows from per-round error bounds.
* [`IOPKnowledge.Stage`](IOPKnowledge/Stage.lean): A layer for writing a protocol as sequenced and repeated stages and compiling it to an IOP. Completeness and honest-verifier zero knowledge compose across stages.
* [`PCP`](PCP/): An interface for probabilistically checkable proofs and their soundness error.

### VectorCommitment

* [`VectorCommitment`](VectorCommitment/): A vector commitment interface with commit, open, and check, a Merkle tree instance, and security contracts for position binding and hiding.
* [`Hasher`](Hasher/): Hash-function interfaces for fixed-arity compression, single-value hashing, and variable-arity hashing.
* [`Kilian`](Kilian/): Kilian's protocol, which compiles a PCP and a vector commitment into a three-message argument, with its soundness theorem.

### LinearCodes

* [`LinearCodes`](LinearCodes/): A `LinearCode` typeclass, a runnable Reed–Solomon encoder with its distance and list-decoding properties, and the BCGM25 mutual correlated agreement framework.
* [`Upstream`](Upstream/): Combinatorics lemmas used by the list-decoding bounds and intended for Mathlib.

### Sumcheck

* [`SumcheckProtocol`](SumcheckProtocol/): The sumcheck protocol over multivariate polynomials, built on [CompPoly](https://github.com/Verified-zkEVM/CompPoly). The prover, verifier, and transcript are computable, and completeness and soundness are proved. It includes an inner-product specialization.
* [`InteractiveProtocol`](InteractiveProtocol/): A generic interface for public-coin interactive protocols, which `SumcheckProtocol` instantiates.

Each library has its own README describing its theorems and status: [`IOPKnowledge`](IOPKnowledge/README.md), [`VectorCommitment`](VectorCommitment/README.md), [`Hasher`](Hasher/README.md), [`Kilian`](Kilian/README.md), [`PCP`](PCP/README.md), [`LinearCodes`](LinearCodes/README.md), [`Upstream`](Upstream/README.md), [`SumcheckProtocol`](SumcheckProtocol/README.md), and [`InteractiveProtocol`](InteractiveProtocol/README.md).

## Build guide

The Lean version is pinned in [`lean-toolchain`](lean-toolchain), and [elan](https://github.com/leanprover/elan) installs it automatically. Fetch the prebuilt [Mathlib](https://github.com/leanprover-community/mathlib4) cache, then build:

```bash
lake exe cache get
lake build
```

`lake build` builds `SumcheckProtocol`, `LinearCodes`, and `Upstream`. Build any other library by name:

```bash
lake build IOPKnowledge IOPKnowledgeStage
lake build VectorCommitment Kilian
```

To use a library from another Lake project, add this repository to your `lakefile.lean` and import the library:

```lean
require sumcheck from git "https://github.com/z-tech/z-lean" @ "main"
```

```lean
import SumcheckProtocol
```

## Verification

CI rejects any `sorry` or user-declared `axiom` in `IOPKnowledge`, `LinearCodes`, `Upstream`, `SumcheckProtocol`, and `InteractiveProtocol`. It compiles the default targets (`SumcheckProtocol`, `LinearCodes`, `Upstream`) and the `IOPKnowledge` stage layer with its examples. Modules of `IOPKnowledge` outside the stage layer are scanned but not compiled by CI; [`IOPKnowledge/README.md`](IOPKnowledge/README.md#status) says how to build them.

`VectorCommitment`, `Hasher`, `Kilian`, and `PCP` are neither scanned nor built by CI. In `VectorCommitment`, Merkle completeness and binding under injective hashes are proved, while the random-oracle probability bounds are stated but not yet proved. Parts of `VectorCommitment` and Kilian's soundness theorem do not currently compile; see [`VectorCommitment/README.md`](VectorCommitment/README.md#status) and [`Kilian/README.md`](Kilian/README.md#status).

## Contributing

See [`AGENTS.md`](AGENTS.md) for branch, CI, and coding conventions.

## License

This repository is licensed under the Apache License 2.0. See [`LICENSE`](LICENSE).
