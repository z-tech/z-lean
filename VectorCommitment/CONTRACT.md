# The vector-commitment contract

A client fixes a public vector length, commits to a message of that length, and
later opens a batch of positions. The contract states what the client can rely
on: which openings the verifier accepts, and what a commitment and its openings
reveal.

## Properties and what they rely on

| Property | Lean definition | Relies on | Meaning |
|---|---|---|---|
| Completeness | `VCContract.Complete I`, `VCContract.HidingComplete I` in [Contract/Basic.lean](Contract/Basic.lean) | nothing | An honest commitment and opening of any batch verifies, for every message (and, in hiding mode, every choice of randomness). |
| Position binding | `VCContract.PositionBinding vm q ε` in [Contract.lean](Contract.lean) | collision resistance (stated in the random oracle model) | No adversary produces two accepted openings under one commitment that disagree at a shared position, except with probability ε, using at most q distinct oracle inputs. |
| Extractability | `ArkMc.Extractable vm q ε` in [Instances/ArkMc/Security.lean](Instances/ArkMc/Security.lean) | random oracle | An extractor that reads the adversary's oracle queries recovers a message, and every accepted opening agrees with it, except with probability ε. |
| Hiding | `VCContract.SelectiveOpeningPrivacy pm q ε` in [Contract.lean](Contract.lean) | random oracle | A simulator given only the opened positions and values produces a commitment and opening that no observer making q oracle calls tells apart from the real ones, except with advantage ε. |
| Equivocation | `ArkMc.ProgEquivocation pm q ε` in [Instances/ArkMc/Equivocation.lean](Instances/ArkMc/Equivocation.lean) | programmable random oracle | A simulator publishes a commitment before it knows the message, and later opens it to any values. It may choose oracle answers when it opens. |

For the contract as a whole:

- **All properties:** the programmable random oracle model.
- **All except equivocation:** the random oracle model.
- **Completeness and position binding only:** a collision-resistant hash.

Binding is stated as a random oracle game, but for Merkle trees it follows from
an explicit reduction: two accepted, conflicting openings contain a hash
collision. Extraction and hiding cannot follow from collision resistance, and
equivocation is false if the simulator cannot program the oracle (proved for
ark-mc, `Equiv.equivocation_rom_false`).

`Fulfils` bundles completeness and binding; `HidingFulfils` bundles hiding
completeness, binding and hiding. Extractability and equivocation are defined
next to the ark-mc instance and are not yet part of these bundles.

**Conventions.** The public instance `I` fixes the keys, the length and the
position numbering. A `VerifierModel` is an oracle program that must agree with
the scheme's verifier under every fixed oracle; a `ProverModel` must likewise
agree with commit and open. Binding counts distinct oracle inputs over the whole
experiment, verification included; hiding and equivocation bound the observer's
calls, repeats included. A concrete hash needs its own argument that it behaves
as the assumed oracle.

## Instances

| Instance | Proved |
|---|---|
| ark-mc, [Instances/ArkMc](Instances/ArkMc) | Every property above, with no `sorry`. Statements, error bounds and hypotheses: [ARK_MC.md](ARK_MC.md). |
| One-level direct tree, [Examples/DraftDirect.lean](Examples/DraftDirect.lean) | Completeness. A constant hash breaks binding (`constantHash_break`); a one-byte transparent profile `Fulfils` with error 0 ([DraftDirectBinding.lean](Examples/DraftDirectBinding.lean)). |
| Salted leaves over a direct tree, [Instances/DraftBased.lean](Instances/DraftBased.lean) | Hiding completeness, from completeness of the direct tree (`MerkleDraft.Based.complete_of_direct`). |
| Zook forest, [Instances/SeparatedForestContract.lean](Instances/SeparatedForestContract.lean) | Completeness reduced to an explicit statement (`hidingComplete_iff`), not proved. Binding and hiding open. |

## Variant games

commit.golf ([rules](https://github.com/Layr-Labs/commit.golf/blob/af0566c1027c0f17178fbdaa6bec3da52d03f815/RULES.md))
states binding and hiding differently: it counts every adversary call, repeats
included, and lets the hiding adversary query the oracle before choosing its
messages and batch. These variants are stated, not proved for any instance:

| Game | Lean |
|---|---|
| Binding counting every adversary call | [`AdversaryQueries.PositionBinding`](Profiles/AdversaryQueries.lean) |
| Hiding with a first stage that picks messages and batch | [`TwoStagePrivacy.Indistinguishable`](Profiles/TwoStagePrivacy.lean) |
| Commitment width, call counts, prover cost, proof bytes | [`Resources`](Profiles/Resources.lean) |
