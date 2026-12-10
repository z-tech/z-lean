import VectorCommitment.Src.Merkle.Scheme

/-!
# §12.7 — Merkle commitment equivocation

This file used to contain a placeholder `theorem mt_equivocation : … := True := sorry`.
The placeholder has been removed: shipping a vacuous-`True` theorem to a public
spec is a credibility hit and downstream code never bound to the symbol.

The real distributional content lives in two places:

* **Abstract obligation** — the `HasEquivocation` typeclass in
  [`Src/Security/Equivocation.lean`](../../Src/Security/Equivocation.lean).
  Carries the `(RootSim, OpeningSim)` simulator pair, the distinguisher
  advantage, and the error bound as typeclass fields.

* **Merkle ROM instance** — none yet. A placeholder instance whose fields
  were `sorry` was removed. Proved equivocation for ark-mc's construction,
  with a programmable random oracle, is in z-tech/z-lean#41
  (`Instances/ArkMc/Equivocation.lean`).

A standalone `theorem mt_equivocation : …` would duplicate the typeclass-level
statement with weaker plumbing and no consumers — kept as documentation only.
-/
