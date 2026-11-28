# SumcheckProtocol — Stability Tiers

The `SumcheckProtocol/` tree is in active development. Tiers below
describe what downstream consumers should expect.

## Stable (safe to depend on)

Breaking changes will be called out in PR descriptions and the
CHANGELOG.

- **Symbolic protocol** — the canonical sumcheck protocol over
  `CPoly.CMvPolynomial`:
  - [`Src/Prover.lean`](../Src/Prover.lean) — `honestProverMessageAt`,
    `sumcheckHonestProver`
  - [`Src/Verifier.lean`](../Src/Verifier.lean) — `verifierCheck`,
    `isVerifierAccepts`
  - [`Src/Transcript.lean`](../Src/Transcript.lean) —
    `Transcript`, `nextClaim`, `generateHonestTranscript`
  - [`IP/Statement.lean`](../IP/Statement.lean) —
    `SumcheckProtocolStatement`, `sumcheckClaimIsCorrect`,
    `sumcheckProtocol`
- **Theorems** on the symbolic protocol:
  - `perfect_completeness`
    ([`Properties/Theorems/Completeness.lean`](../Properties/Theorems/Completeness.lean))
  - `sumcheck_hasSoundnessError`
    ([`Properties/Theorems/Soundness.lean`](../Properties/Theorems/Soundness.lean))
- **Inner-product sumcheck** ([`IP/InnerProduct.lean`](../IP/InnerProduct.lean)):
  `InnerProductStatement`, `toSumcheck` reduction,
  completeness/soundness, the multilinear `n · 2 / |𝔽|` corollary.
- **#SAT ∈ IP** ([`IP/SharpSAT/`](../IP/SharpSAT/)):
  arithmetization, `honestClaim_arithmetize_eq_numSatisfying`,
  `sharpSAT_inIPFamily_concrete`.

## Recently landed (may evolve)

Public names unlikely to change but locations / signatures may.

- **VSBW eval-table prover** for multilinears
  ([`Src/MultilinearProver.lean`](../Src/MultilinearProver.lean) +
  [`Properties/MultilinearProver.lean`](../Properties/MultilinearProver.lean) +
  [`Properties/MultilinearProverBridge.lean`](../Properties/MultilinearProverBridge.lean)).
  `multi_round_correctness` (all rounds, all multilinear `p`) and
  `fold_correctness` are proven unconditionally.
- **Evaluation-form reference and space-efficient provers**
  (ePrint 2024/524): reference spec `refTranscript`
  ([`Src/EvalRef.lean`](../Src/EvalRef.lean)); LogSpaceSC
  ([`Src/LogSpaceProver.lean`](../Src/LogSpaceProver.lean)) and BlendySC
  ([`Src/BlendyProver.lean`](../Src/BlendyProver.lean)); proofs in
  [`Properties/EvalRef/`](../Properties/EvalRef/). All three provers equal
  `refTranscript` (`*_eq_refTranscript`, `*_causal`); the symbolic
  guarantee follows from `refTranscript_toEvalTable`
  (`Properties/EvalRef/Symbolic.lean`). Functional correctness only:
  space/time bounds are not verified. See the experiment report
  `EXPERIMENT.md` (repo root, not part of the library).
- **MSB / LSB convention layer** ([`Src/Convention.lean`](../Src/Convention.lean)).
  Council direction: collapse to **MSB-only**; LSB wrappers will be
  removed.
- **Coefficient prover scaffold** ([`IP/CoefficientProver.lean`](../IP/CoefficientProver.lean) +
  [`Src/RoundEvaluator.lean`](../Src/RoundEvaluator.lean)). The
  `RoundPolyEvaluator` structure is stable; the operational `respond`
  still routes through symbolic `eval₂Poly` — performance work pending.
- **Computable evaluation-form verifier**
  ([`Src/EvalFormVerifier.lean`](../Src/EvalFormVerifier.lean) +
  [`Properties/EvalFormVerifier.lean`](../Properties/EvalFormVerifier.lean)):
  `isEvalVerifierAccepts`, using CompPoly's `BarycentricDomain.eval`, with
  per-round degree bounds, arbitrary domain lists and partial runs.
  Verdict equal to `isVerifierAccepts` on the decoded transcript for every
  received transcript (`isEvalVerifierAccepts_eq_decode`). See
  [`eval-form-verifier.md`](eval-form-verifier.md).
- **Partial-run sumcheck** (P1 roadmap): a `k : Fin (n+1)` stop
  parameter is planned; the symbolic protocol will gain this as a
  generalization rather than a separate variant.

## Partial — known incomplete

Things proven against a weaker spec than their headline name suggests.
Do not rely on these for downstream proofs without reading the
docstring carefully.

- `compute_correctness_table`
  ([`Properties/MultilinearProver.lean`](../Properties/MultilinearProver.lean#L153)) —
  table-internal; the bridge to `honestProverMessageEvalsAt` is
  `compute_correctness` (`Properties/MultilinearProverBridge.lean`).
- `fold_msb_succ_lerp_form`
  ([`Properties/MultilinearProver.lean`](../Properties/MultilinearProver.lean#L194)) —
  algebraic invariant only; the full statement is `fold_correctness`
  ([`Properties/MultilinearProverBridge.lean`](../Properties/MultilinearProverBridge.lean)).
- `multilinearProverEvalForm_length_and_head`
  ([`Properties/MultilinearProver.lean`](../Properties/MultilinearProver.lean#L224)) —
  length + first round message only; full transcript equivalence is
  `multi_round_correctness`.
- `eval_substRound0` / `eval_substRound0_multilinear`
  ([`Src/SubstRound0.lean`](../Src/SubstRound0.lean)) — proven; upstreaming
  to CompPoly as `substAt` still pending.
- Eval-form soundness lift
  ([`IP/InnerProductNative.lean`](../IP/InnerProductNative.lean#L288)) —
  native-side deferred.

## Removed: noncomputable eval-form IP wrapper

The previously-shipped eval-form IP wrapper (`Src/EvalFormVerifier.lean`,
`IP/EvalForm.lean`, `IP/CoefficientProver.lean`, `IP/InnerProductNative.lean`,
`Properties/EvalForm.lean`) routed its round-polynomial check through
`Lagrange.interpolate` from Mathlib, which is `noncomputable`. The whole
point of the eval-form was *efficiency relative to the symbolic protocol*,
and a noncomputable "efficient" path is self-defeating — correctness is
already established by the symbolic protocol. These files were **deleted**
in the P0 council fallout commit.

The eval-form *prover* (`Src/EvalForm.lean::honestProverMessageEvalsAt`)
remains and is computable; it's the prover-side evaluation tuple used by
the VSBW multilinear prover. To resurrect a verifier that consumes this
output, the next implementer should:

1. Define a computable `evalAt evalPoints qEvals challenge` using an
   explicit barycentric formula on scalars (no `Polynomial 𝔽` infra).
2. Restate the verifier acceptance predicate in terms of `evalAt`.
3. (Optional) Prove `evalAt = (Lagrange.interpolate ...).eval challenge`
   if existing proofs are to be ported.

The old code is recoverable from git history. Steps 1–3 are now done
computably by `Src/EvalFormVerifier.lean` (listed above under "Recently
landed"); the IP wrapper and native soundness lift were not restored.

## Future direction — degree d > 1

The VSBW eval-table prover is multilinear-only by design. Extending to
general individual degree `d > 1` requires a redesign (the
`Vector 𝔽 (2^n)` eval-table representation fundamentally only carries
Boolean-hypercube information). Two viable tracks documented in
[`doc/vsbw-degree-d.md`](vsbw-degree-d.md):

- **Track 1 (CoefficientProver)**: general-purpose symbolic walk;
  resurrects the deleted `IP/CoefficientProver.lean` scaffold with a
  *computable* verifier. ~2-3 weeks.
- **Track 2 (ProductEvalTable)**: optimized for product polynomials
  `p = ∏ fⱼ` (inner-product, GKR-style). Keeps VSBW's O(2^n)
  advantage. ~1-2 months.

The existing multilinear prover would be the `(k=1, d=1)` instance of
Track 2.

## Out of scope (for now)

- **Fiat–Shamir / NIZK soundness.** The placeholder
  `InteractiveProtocol/Properties/FiatShamir.lean` (a `True := by
  sorry` stub) has been **deleted**. A ROM-model formalization is a
  multi-month investment and is not currently planned. If you need
  Fiat–Shamir, fork the Arc III scaffold from pre-`4336abd` history.
- **Batched sumcheck**, **zero-knowledge sumcheck**, **small-field
  sumcheck** (BCKL24-style), **polynomial-commitment oracle final-query
  verifier**: all P2 features; not started.

## How to read theorem statements

If a name ends in `_uniform`, `_partial`, `_at_zero`, or appears in
the "Partial" tier above, read the docstring carefully — the
statement is honestly proven but **narrower** than the name might
suggest. The maintainer's policy is to push the qualifier into the
first line of the docstring; if you find one that doesn't, please
file an issue.
