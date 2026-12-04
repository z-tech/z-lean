import SumcheckProtocol.Src.EvalRef

/-!
# Streaming primitives shared by LogSpaceSC and BlendySC

* `loopSum N g` — an accumulating `for i in 0..N` loop (`Fin.foldl`).
* `lagSum r w g` — sequential Lagrange-weight generation of
  Chiesa–Fedele–Fenzi–Zitek-Estrada (ePrint 2024/524) §4.1: a depth-first
  traversal of the binary tree whose level-`i` nodes hold `∏_{k<i} χ_{b_k}(r_k)`.
  Each visited node costs one multiplication; the only state is the root-to-node
  product `w` on the recursion stack (`O(ℓ)` field elements). Leaves are visited
  in increasing MSB index order, so a consumer reading the input at leaf `a`
  reads it sequentially. The traversal is written as an internal iterator
  (recursion that hands each leaf weight to a consumer) instead of the paper's external
  `LagInit`/`LagNext` state machine; the tree, visiting order and multiplication
  count are the same.
-/

namespace SumcheckProtocol.EvalRef

/-- Accumulating loop `acc := 0; for i < N: acc := acc + g i`. -/
def loopSum {M : Type*} [AddCommMonoid M] (N : ℕ) (g : Fin N → M) : M :=
  Fin.foldl N (fun acc i => acc + g i) 0

/-- §4.1 sequential Lagrange evaluation as a depth-first traversal: the leaves
`a ∈ {0,1}^j` are visited in increasing order, each with its weight
`w · χ_a(r)`, and the consumer `step` updates a single threaded state
(the paper's `LagNext` followed by the caller's update). -/
def lagSum {𝔽 M : Type*} [CommRing 𝔽] :
    {j : ℕ} → (r : Fin j → 𝔽) → (w : 𝔽) → (step : M → Fin (2 ^ j) → 𝔽 → M) → (acc : M) → M
  | 0, _, w, step, acc => step acc ⟨0, Nat.one_pos⟩ w
  | _ + 1, r, w, step, acc =>
      lagSum (Fin.tail r) (w * r 0) (fun s a v => step s (consIdx 1 a) v)
        (lagSum (Fin.tail r) (w * (1 - r 0)) (fun s a v => step s (consIdx 0 a) v) acc)

end SumcheckProtocol.EvalRef
