# VectorCommitment: plan to cut and restructure

Measured on branch `vc-ark-mc-construction` at `754ce94`. `VectorCommitment/`
has 80 Lean files and 17,733 lines. If every task below is done it ends near
11,000 lines.

Line counts for unreferenced code come from a name scan (a declaration whose
name appears nowhere else in the repository). They are estimates: the test for
each deletion is that both builds still pass.

## What the survey found

1. **Only three modules are used outside `VectorCommitment`**, all by `Kilian`:
   `Src/Trait.lean`, `Src/Security/PositionBinding.lean` and
   `Properties/Probability/RandomOracle.lean`. Everything else can move or go
   without touching another library.
2. **There are three Merkle constructions.**
   - The first one, `MerkleCommitment` over `Shape` (`Src/Merkle/`,
     `Properties/Theorems/`, `Properties/Lemmas/`, their tests): about 4,070
     lines. Proved complete and binding for an injective hash only.
   - The Merkle draft and Zook forest (`DraftDirect`, `DraftBased`,
     `SeparatedForest` and their contract adapters): about 1,035 lines.
     Completeness only, partly reduced rather than proved.
   - ark-mc (`Instances/ArkMc/`): about 10,900 lines. Implements the whole
     contract.
3. **There are two security interfaces.** `Src/Security/` has the classes
   `HasPositionBinding`, `HasHiding`, `HasStraightlineExtractor` and
   `HasEquivocation` (357 lines). `Contract.lean` has `VCContract.NonHiding` and
   `Hiding`. Kilian uses only `HasPositionBinding`.
4. **The generic random-oracle theory is written three times** inside the
   ark-mc folder: `Oracle.lean` (1,140 lines), the first 400 lines of
   `Privacy.lean`, and about 630 lines of `Equivocation.lean` (lazy-oracle
   lemmas, eager tables, identical-until-bad). Smaller pieces sit in
   `RomVerify.lean`, `BindingRom.lean` and `Extract.lean`.
5. **Two proofs are copied.** The probability argument of
   `extractable_rom_canonical_tight` (75 lines) is repeated in
   `extractable_rom_based`, and that of `binding_rom_canonical` in
   `binding_rom_based`.
6. **About 1,500 lines are in declarations nothing refers to.** Roughly 500 of
   those are final results or tests and should stay.
7. **This branch is behind `main`.** z-tech/z-lean#42 deleted the four
   `Properties/Probability/Instances/*ROM.lean` files (326 lines) on `main`;
   they are still here.

## Rules for every task

- One task is one commit.
- After each: `lake build VectorCommitment` and `lake build` pass, and
  `#print axioms` on `ArkMc.arkMc_implements_non_hiding` and
  `ArkMc.arkMc_implements_hiding` still shows only `propext`,
  `Classical.choice` and `Quot.sound`.
- No theorem statement is weakened. A deleted theorem is listed in the commit
  message.
- `Contract.lean` stays definitions only.

## Phase 0: catch up with main

| # | Task | Lines |
|---|---|---|
| 0.1 | Merge `main` into the branch. Resolve `Properties.lean` and `Collision.lean` in favour of `main`. | −326 |

## Phase 1: delete dead code

These need no decision.

| # | Task | Lines |
|---|---|---|
| 1.1 | Delete `Contract/AuthenticatedBatches.lean`. Nothing imports it, so it is not even built. | −66 |
| 1.2 | Delete the equivocation route that goes through the hiding simulator and loses a factor 2: `progEquivocation_of_privacy`, `equivocation_prom`, `equivocation_prom_closed` and the helpers only they use. `equivocation_prom_tight` replaces them. First confirm the tight proof uses none of them. | about −300 |
| 1.3 | Delete unreferenced helper lemmas in `Instances/ArkMc/Oracle.lean` (17 declarations). | about −220 |
| 1.4 | Delete unreferenced lemmas in `Properties/Lemmas/PathCopath.lean` (6), `Properties/Probability/RandomOracle.lean` (4), `Privacy.lean` (3), `Equivocation.lean` (2), `Extract.lean` (`toOuterMeasure_eq_map`, `extract_eq_layers` if unused), `RomVerify.lean` (1). | about −200 |
| 1.5 | Delete declarations with no user in `Src/`: `Merkle/Capability.lean` (all three classes), `DataStructures.lean`, `Error.CheckError`, `Multi.HidingMultiVectorCommitment`, `Merkle/MultiVector.lean`. | about −80 |
| 1.6 | After 0.1, `Src/Security/Hiding.lean`, `Extractability.lean` and `Equivocation.lean` have no user (only the deleted ROM files imported them). Delete them. `PositionBinding.lean` stays for Kilian. | −163 |

Phase 1 total: about −1,030, plus −326 from phase 0.

## Phase 2: remove duplication

| # | Task | Lines |
|---|---|---|
| 2.1 | **One oracle library.** Create `Properties/Probability/LazyOracle/` and move there, out of the ark-mc folder: `Oracle.lean`; the generic sections of `Privacy.lean` (uniform distributions, eager evaluation, chains of fresh queries, identical-until-bad); the generic sections of `Equivocation.lean` (lazy-oracle lemmas, eager tables, erasing and splitting); `evalLog`, `Agrees` and `logOracle` from `RomVerify.lean`; `run_suffix`, `FreshHit` and `run_freshHit_le` from `Extract.lean`. Then merge the duplicates: `lookup_mem` and `QueryLog.mem_of_lookup` are one lemma; identical-until-bad and the eager table exist twice; `(Vector.ofFn f).get i = f i` is proved three times. | about −400 |
| 2.2 | **One extraction-game lemma.** State once, in the oracle library or `Contract/Lemmas.lean`: if every accepted contradicting opening gives a log collision or a fresh hit of a set `D` with `|D| ≤ c + |log|·M`, then `Extractable vm q (q(q−1)/2^(κ+1) + q(c + q·M)/2^κ)`. Use it for both the unsalted and the salted theorem. | about −90 |
| 2.3 | **One binding-game lemma.** Same idea: if every accepted break gives a log collision, then `PositionBinding vm q (q(q−1)/2^(κ+1))`. Use it for both. | about −25 |

Phase 2 total: about −515. After it, a new instance proves only its own
combinatorial lemma ("a conflict gives a collision") and gets the bound free.

## Phase 3: the older constructions

Decided on 2026-12-10.

| # | Task | Lines |
|---|---|---|
| 3.1 | **Delete the first construction**: `Src/Merkle/{Scheme,Shape,Capped,Refinement,Instance,Hasher,Capability,MultiVector}.lean`, all of `Properties/Theorems/`, `Properties/Lemmas/{CollisionLemma,PathCopath,PathPruning}.lean`, `Properties/Probability/{ROHasher,Collision}.lean` if nothing that stays uses them, and `Tests/{Shape,Scheme,Trait,Hasher}Tests.lean`. Nothing outside `VectorCommitment` uses it, and ark-mc proves more for a more general tree. | about −4,070 |
| 3.2 | **Delete the Merkle draft examples, keep the Zook forest.** Delete `Examples/DraftDirect.lean`, `Examples/DraftDirectBinding.lean`, `Instances/DraftBased.lean`, `Instances/DraftBasedContract.lean`: they are special cases of ark-mc. Keep `Src/Merkle/{SeparatedForest,Separator}.lean`, `Instances/SeparatedForest*.lean`, `Properties/Lemmas/SeparatedPath.lean` and the two forest test files. | about −460 |
| 3.3 | **Delete the variant games**: `Profiles/` and the "Variant games" section of `CONTRACT.md`. | −267 |
| 3.4 | **Dropped: bridging Kilian to the contract.** `HasPositionBinding.bindingError_lifts` cannot be proved for any real scheme. It bounds, for an arbitrary distribution, the probability that an opening verifies and its value differs from an arbitrary "witness" value, with no opening required for the witness. A point mass on one honest opening and any other witness value makes that probability 1, so the field forces `bindingError ≥ 1`. Kilian's theorem therefore rests on a class no binding scheme satisfies. Fixing that means restating the field with an opening for the witness and redoing part of Kilian's proof, which is its own piece of work. `Src/Security/PositionBinding.lean` stays untouched here. | 0 |

## Phase 4: structure

These barely change the line count; they make the library readable.

| # | Task |
|---|---|
| 4.1 | Split the three large ark-mc files. `Privacy.lean` (2,074) into symbolic trees, the opening forest, the two experiments, and the theorem. `Equivocation.lean` (2,198) into the counterexample (`equivocation_rom_false`) and the programmable simulator. `Extract.lean` (1,416) into the extractor, consistency, the game, and the trapdoor-opening result. Target: no file over 700 lines. |
| 4.2 | Lay out `Instances/ArkMc/` by layer: `Spec/` (tree, placement, encoding, salted construction), `Deterministic/` (completeness, colliding paths), `Rom/` (verifiers, binding, extraction), `Hiding/` (privacy, equivocation), `Counterexamples/` (the three necessity results), and `Implements.lean` on top. |
| 4.3 | Layout of the whole library: `Contract.lean` and `Contract/` (what a client reads), `Oracle/` (the library from 2.1), `Instances/`, `Tests/`. `Src/` keeps only `Trait.lean` and what Kilian needs. |
| 4.4 | Put the `native_decide` tests in their own Lake library, so the main library has no `native_decide` at all. |
| 4.5 | Add a CI check that fails on `sorry`, `axiom` or `native_decide` under `Contract*` and `Instances/`, and prints the line count, so growth is visible in review. |

## Order

0.1, then phase 1 in any order, then 2.1 before 2.2 and 2.3, then phase 3,
then phase 4. Do 4.1 and 4.2 last: they move every file, and would make the
earlier diffs unreadable if done first.

## Expected result

| | Lines |
|---|---|
| Now | 17,733 |
| After phases 0 to 2 | about 15,850 |
| After phase 3 | about 11,050 |
