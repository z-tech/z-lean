# Upstream

General lemmas that z-lean needs and that belong in Mathlib. Modules here import only Mathlib,
so they can be moved there unchanged.

```lean
import Upstream
```

| Module | Content |
|---|---|
| [`Combinatorics/Corradi.lean`](Combinatorics/Corradi.lean) | Corrádi's lemma (Jukna, *Extremal Combinatorics*, Lemma 5.5): if `m` subsets of an `N`-element set each have `a` elements and pairwise intersections of at most `b`, then `m(a² − bN) ≤ N(a − b)`. `LinearCodes` uses it for the Johnson bound on list decoding |

## Status

No `sorry` and no user-declared `axiom`. CI checks this and builds the library (`Upstream` is a
default target).
