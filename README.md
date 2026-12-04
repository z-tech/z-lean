# z-lean

Lean 4 libraries for formalizing interactive proof systems, sumcheck, linear codes, and vector commitments.

## Choose a component by proof goal

Use the module in the middle column as a Lean import. Each link opens the definitions and theorem statements, including the hypotheses a protocol instance must discharge.

| I want to prove… | Import | Where to start |
|---|---|---|
| My public-coin IOP satisfies a security contract | [`IOPKnowledge.Contract`](IOPKnowledge/Contract.lean) | Define the statement–witness relation and an `IOP`. Use `IOP.Fulfils` to see the completeness, knowledge soundness, privacy, and query obligations together. |
| My round checks imply knowledge soundness | [`IOPKnowledge.ClaimChain`](IOPKnowledge/ClaimChain.lean) | Supply a first-message decoder, a predicate on transcript prefixes, a terminal argument, and per-round error bounds. The [worked two-round proof](IOPKnowledge/Example.lean) shows how they fit together. |
| A verifier decision depends only on the oracle answers it reads | [`IOPKnowledge.Query`](IOPKnowledge/Query.lean) | Use the read-set and answer-table lemmas for your verifier’s query program. |
| My commitment scheme satisfies a security contract | [`VectorCommitment.Contract`](VectorCommitment/Contract.lean) | Use `VCContract.Fulfils` for honest openings and position binding. Use `HidingFulfils` when the commitment and an opened batch must also be simulatable. The [contract guide](VectorCommitment/CONTRACT.md) maps the Merkle draft to these obligations. |
| My verifier checks selected entries of a committed vector | [`VectorCommitment.Src.Trait`](VectorCommitment/Src/Trait.lean) | Use `VectorCommitment` for commit, open, and check operations. If the proof needs position binding, state that security assumption separately using [`HasPositionBinding`](VectorCommitment/Src/Security/PositionBinding.lean). |
| I need a proof-size or prover-cost bound for a batch | [`VectorCommitment.Profiles.Resources`](VectorCommitment/Profiles/Resources.lean) | Fix the batch size, the auxiliary proof encoding, and the machine cost model. Bound full commitment and opening work separately. |
| Honest Merkle openings verify | [`VectorCommitment.Properties.Theorems.Completeness`](VectorCommitment/Properties/Theorems/Completeness.lean) | Apply `MerkleCommitment.mt_completeness` to a perfect binary tree with a power-of-two leaf count, one message entry per leaf, and in-range queries with matching values. The [Merkle instance](VectorCommitment/Src/Merkle/Instance.lean) exposes the scheme through the vector-commitment interface. |
| I need one commitment over several row ranges with shared opening paths | [`VectorCommitment.Src.Merkle.SeparatedForest`](VectorCommitment/Src/Merkle/SeparatedForest.lean) | Commit salted rows to an ordered forest, then check a single batched opening. The [profile and wire-format guide](VectorCommitment/USAGE.md#commit-and-open-rows-across-several-merkle-trees) describes the position separators and the status of the security proofs. |
| Two accepted Merkle openings at one position must agree | [`VectorCommitment.Properties.Theorems.Binding`](VectorCommitment/Properties/Theorems/Binding.lean) | `MerkleCommitment.mt_binding` assumes injective leaf and node hashes and equal authentication-path lengths for the two singleton openings under the same root. The [random-oracle binding instance](VectorCommitment/Properties/Probability/Instances/BindingROM.lean) still has open proof obligations for the cryptographic probability bound. |
| A sumcheck claim stays sound after just the first *k* rounds | [`IOPKnowledge.PartialReduction`](IOPKnowledge/PartialReduction.lean) | Use `adaptive_soundness` for a causal sequence of round messages. For a Boolean-cube inner product of multilinear polynomials, use [`SumcheckProtocol.IP.InnerProductReduction`](SumcheckProtocol/IP/InnerProductReduction.lean) for the specialized bound. |
| My compressed sumcheck message reconstructs the honest round | [`IOPKnowledge.RoundCodec`](IOPKnowledge/RoundCodec.lean) | Use the running claim to recover the omitted coefficient. For agreement bounds on polynomial messages, use [`SumcheckProtocol.Properties.Lemmas.AgreementBridge`](SumcheckProtocol/Properties/Lemmas/AgreementBridge.lean). |
| Masked answers have the same distribution for two witnesses | [`LinearCodes.Uniform`](LinearCodes/Uniform.lean) | Prove that your masks preserve the uniform law. Use [`IOPKnowledge.JointLaw`](IOPKnowledge/JointLaw.lean) to assemble conditional laws and carry equality through verifier postprocessing. |
| My binary-field transform computes the intended encoding | [`LinearCodes.NovelBasisFFT`](LinearCodes/NovelBasisFFT.lean) | Apply `transform_eq_encode`, or `transform_zeroExtend_eq_encode` for a zero-extended message. |
| I need the canonical sumcheck protocol or an RS distance bound | [`SumcheckProtocol`](SumcheckProtocol.lean) or [`LinearCodes`](LinearCodes.lean) | Choose the computable prover and verifier for canonical sumcheck, or the Reed–Solomon encoder and its distance and agreement theorems. See the library guides below. |

To inspect the assumptions for a round-by-round proof, paste this into a Lean file in the project:

```lean
import IOPKnowledge.Example

#check IOPKnowledge.ClaimChain.knowledgeSoundWith_of_claimChain
#print IOPKnowledge.Example.TwoRound.twoRound_knowledgeSound
```

## Sumcheck and linear-code guides

### [`SumcheckProtocol/`](SumcheckProtocol/) — sumcheck protocol

Machine-checked completeness and soundness for the canonical
sumcheck protocol on multivariate polynomials, built on
[`CMvPolynomial`](https://github.com/Verified-zkEVM/CompPoly).
Prover, verifier, and transcript generation are fully computable
(`#eval`-able end-to-end). Inner-product sumcheck specialisation
with a multilinear soundness-error bound of `n · 2 / |𝔽|`.
**0 `sorry`**, **0 axioms**, enforced by CI.
**See [`SumcheckProtocol/README.md`](SumcheckProtocol/README.md)**
and stability tiers at
[`SumcheckProtocol/doc/stability.md`](SumcheckProtocol/doc/stability.md).

### [`LinearCodes/`](LinearCodes/) — linear codes + MCA framework

A `LinearCode` typeclass, a runnable Reed-Solomon encoder with seven
proved properties (length, additivity, scalar-multiplicativity,
Singleton-MDS distance, injectivity, Johnson list-decoding radius,
encoder↔`Polynomial.eval` bridge), and the BCGM25 MCA capstones
(Theorems 6.1, 6.2, 9.2) proved end-to-end at the integer-tight
BCH+25 bound. **0 `sorry`**, **0 axioms**, enforced by CI. **See
[`LinearCodes/README.md`](LinearCodes/README.md).** Quick tour for
new users: [`LinearCodes/doc/getting-started.md`](LinearCodes/doc/getting-started.md).

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
