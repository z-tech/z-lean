import SumcheckProtocol.Src.LagrangeStream

/-!
# LogSpaceSC (ePrint 2024/524, §3)

Round `j` (with `j` previous challenges `r`) makes one pass over the input:

    p_j(β) = Σ_{b1 ∈ {0,1}^j} χ_{b1}(r) · Σ_{b3 ∈ {0,1}^m} f(b1, β, b3).

The input is accessed through `f : Fin (2^n) → 𝔽`; no table is copied or
folded. The Lagrange weights `χ_{b1}(r)` come from the sequential generator
`lagSum` (§4.1). Round `0` is the same formula with `j = 0` (paper step 1).
The round-`i` message is a function of the first `i` challenges only: its
argument is `prefixOf ch i : Fin i → 𝔽`.
-/

namespace SumcheckProtocol.EvalRef

variable {𝔽 : Type*} [CommRing 𝔽]

/-- One LogSpaceSC round: `(p_j(0), p_j(1))`. -/
def logSpaceMessage {j m n : ℕ} (f : Fin (2 ^ n) → 𝔽) (h : j + 1 + m = n) (r : Fin j → 𝔽) :
    𝔽 × 𝔽 :=
  lagSum r 1 (fun s a v =>
    (s.1 + v * loopSum (2 ^ m) fun c => f (roundIdx h a 0 c),
     s.2 + v * loopSum (2 ^ m) fun c => f (roundIdx h a 1 c)))
    (0, 0)

/-- LogSpaceSC transcript. -/
def logSpaceProver {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) : List (𝔽 × 𝔽) :=
  List.ofFn fun i => logSpaceMessage f (snoc_split_eq i) (prefixOf ch i)

end SumcheckProtocol.EvalRef
