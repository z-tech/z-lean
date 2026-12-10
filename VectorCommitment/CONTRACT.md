# The vector commitment contract

A client fixes a public vector length, commits to a message of that length, and
later opens a batch of positions. The contract states what the client can rely
on. All of it is in one file, [Contract.lean](Contract.lean), in two forms:

- **`VCContract.NonHiding`**: completeness, position binding, extractability.
- **`VCContract.Hiding`**: extends `NonHiding` with completeness for every
  choice of randomness, hiding and equivocation.

## Properties and what they rely on

| Property | Lean | In | Relies on |
|---|---|---|---|
| Completeness | `Complete` | both | nothing |
| Position binding | `PositionBinding` | both | collision resistance (stated in the random oracle model) |
| Extractability | `Extractable` | both | random oracle |
| Completeness for every choice of randomness | `HidingComplete` | `Hiding` | nothing |
| Hiding | `SelectiveOpeningPrivacy` | `Hiding` | random oracle |
| Equivocation | `ProgEquivocation` | `Hiding` | programmable random oracle |

So `NonHiding` holds in the random oracle model, and `Hiding` in the
programmable random oracle model. Without extractability, completeness and
binding need only a collision-resistant hash.

- **Binding.** Stated as a random oracle game, but for Merkle trees it follows
  from an explicit reduction: two accepted, conflicting openings contain a hash
  collision.
- **Extraction and hiding.** Neither can follow from collision resistance.
- **Equivocation.** False if the simulator cannot program the oracle; this is
  proved for ark-mc (`Equiv.equivocation_rom_false`).

## Checking that a scheme implements the contract

A scheme implements the contract by a theorem whose conclusion is
`NonHiding vm q εBind εExt` or `Hiding pm q εBind εExt εHide εEquiv`. To check
it:

1. Read [Contract.lean](Contract.lean).
2. Read the theorem's statement, not its proof:
   - the instance;
   - the verifier model `vm` and prover model `pm`;
   - the error bounds;
   - any hypotheses.
3. Run `#print axioms` on the theorem. It should list only `propext`,
   `Classical.choice` and `Quot.sound`.

The models are oracle programs defined in
[Contract/Model.lean](Contract/Model.lean). Each must agree with the scheme's
own verifier, or its own commit and open, under every fixed oracle
(`faithful`), so it cannot differ from the scheme it stands for.

How oracle queries are counted:

- Binding and extraction count distinct oracle inputs over the whole
  experiment, verification included.
- Hiding and equivocation bound the observer's calls, repeats included.

A concrete hash needs its own argument that it behaves as the assumed oracle.

## Instances

| Instance | Result |
|---|---|
| ark-mc, unsalted trees | `ArkMc.arkMc_implements_non_hiding`: `NonHiding`, every valid configuration |
| ark-mc, salted trees | `ArkMc.arkMc_implements_hiding`: `Hiding`, every valid configuration, assuming the prover's salts do not depend on the oracle and fewer than 2^64 symbols and 2^16 levels; both assumptions are shown necessary. Details in [ARK_MC.md](ARK_MC.md) |
| One-level direct tree, [Examples/DraftDirect.lean](Examples/DraftDirect.lean) | Completeness. A constant hash breaks binding (`constantHash_break`); a one-byte transparent profile is complete and binding with error 0 ([DraftDirectBinding.lean](Examples/DraftDirectBinding.lean)) |
| Salted leaves over a direct tree, [Instances/DraftBased.lean](Instances/DraftBased.lean) | Completeness for every salt vector, from completeness of the direct tree (`MerkleDraft.Based.complete_of_direct`) |
| Zook forest, [Instances/SeparatedForestContract.lean](Instances/SeparatedForestContract.lean) | Completeness reduced to an explicit statement (`hidingComplete_iff`), not proved. Binding, extraction, hiding and equivocation open |

## Variant games

commit.golf ([rules](https://github.com/Layr-Labs/commit.golf/blob/af0566c1027c0f17178fbdaa6bec3da52d03f815/RULES.md))
states binding and hiding differently:

- it counts every adversary call, repeats included;
- its hiding adversary may query the oracle before it chooses its messages
  and batch.

These variants are stated, not proved for any instance:

| Game | Lean |
|---|---|
| Binding counting every adversary call | [`AdversaryQueries.PositionBinding`](Profiles/AdversaryQueries.lean) |
| Hiding with a first stage that picks messages and batch | [`TwoStagePrivacy.Indistinguishable`](Profiles/TwoStagePrivacy.lean) |
| Commitment width, call counts, prover cost, proof bytes | [`Resources`](Profiles/Resources.lean) |
