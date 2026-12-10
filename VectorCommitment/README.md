# VectorCommitment

Vector commitments in Lean: an interface with commit, open and check, Merkle tree instances, and
a contract that states completeness, position binding, extractability, hiding and equivocation
against a random oracle. It follows Chiesa–Yogev, *Building Cryptographic Proofs from Hash
Functions* ([snargsbook.org](https://snargsbook.org)), §11, §12 and §20. The interface mirrors the
Rust trait crate [`ark-vc`](https://github.com/arkworks-rs/ark-vc); the main instance is the Rust
Merkle commitment library ark-mc ([ARK_MC.md](ARK_MC.md)).

```lean
import VectorCommitment
```

## Where to start

| Document | Read it for |
|---|---|
| [`USAGE.md`](USAGE.md) | Committing and opening rows with the separated forest |
| [`CONTRACT.md`](CONTRACT.md) | What a proof system can ask of a vector commitment (`VCContract`) |
| [`DESIGN.md`](DESIGN.md) | The `VectorCommitment` interface and its mapping to the book and `ark-vc` |
| [`HIDING.md`](HIDING.md) | Why hiding is a separate typeclass |
| [`ARK_MC.md`](ARK_MC.md) | The ark-mc construction and its proof that it implements the contract |

## Layout

| Directory | Content |
|---|---|
| [`Contract.lean`](Contract.lean), [`Contract/`](Contract/) | `VCContract`: the contract, `NonHiding` (completeness, position binding, extractability) and `Hiding` (adds hiding and equivocation). What a client reads. See [`CONTRACT.md`](CONTRACT.md) |
| [`Oracle/`](Oracle/) | The lazy random oracle: identical until bad, guessing, eager sampling, answering from a log, the adaptive collision bound, and the binding and extraction games from log events |
| [`Instances/ArkMc/`](Instances/ArkMc/) | ark-mc: the construction (`Spec/`), its deterministic properties (`Deterministic/`), random-oracle binding and extraction (`Rom/`), hiding and equivocation (`Hiding/`), the necessity results (`Counterexamples/`), and `Implements.lean`, the proof that it implements the contract. See [`ARK_MC.md`](ARK_MC.md) |
| [`Instances/SeparatedForest/`](Instances/SeparatedForest/) | The separated forest: its construction, its path lemma, the contract instance and its byte sizes |
| [`Src/`](Src/) | The `VectorCommitment`, `HidingVectorCommitment` and `MultiVectorCommitment` classes, and the abstract security class `HasPositionBinding` (`Src/Security/`), which Kilian's theorem binds on |
| [`Properties/`](Properties/) | The random-oracle model `Probability/RandomOracle.lean`, at this path because Kilian imports it |
| [`Tests/`](Tests/) | `native_decide` tests of the separated forest, including a BLAKE3 fixture. A separate Lake library, `VectorCommitmentTests`, not imported by `VectorCommitment` |

## Status

What is proved and builds:

- **ark-mc implements the contract.** `ArkMc.arkMc_implements_non_hiding` (unsalted trees,
  `NonHiding`) and `ArkMc.arkMc_implements_hiding` (salted trees, `Hiding`). Their
  assumptions and bounds are in [`CONTRACT.md`](CONTRACT.md) and [`ARK_MC.md`](ARK_MC.md).
  Both depend only on `propext`, `Classical.choice` and `Quot.sound`.
- **Random-oracle collision bound.** `coupling_trace_le_collisionBound` bounds collisions among
  the distinct oracle inputs of an adaptive computation.
- **Separated forest paths.** `collision_of_conflicting_paths`: two recorded paths opening
  different rows at the same position under one root contain a collision.

What is not proved:

- **Separated forest.** Completeness is reduced to an explicit statement
  (`hidingComplete_iff`), not proved. Binding, extraction, hiding and equivocation are open.
- **`HasPositionBinding`.** No scheme in this library has an instance.

`VectorCommitment` contains no `sorry` and no `native_decide`; the `native_decide` tests are in the separate library `VectorCommitmentTests`.

CI builds the library, its tests and Kilian (`lake build VectorCommitment VectorCommitmentTests Kilian`) and fails on `sorry`, `axiom` or `native_decide` in `Contract.lean`, `Contract/`, `Oracle/` or `Instances/`.
