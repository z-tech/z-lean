import SumcheckProtocol.Src.MultilinearProver

/-!
# Evaluation-form reference specification for multilinear sumcheck provers

An independent, table-level correctness target for multilinear sumcheck
provers (LinearTimeSC, LogSpaceSC, BlendySC of Chiesa–Fedele–Fenzi–Zitek-Estrada,
*A Time-Space Tradeoff for the Sumcheck Prover*, ePrint 2024/524).

For a Boolean evaluation table `f : {0,1}^n → 𝔽` (MSB-indexed, as in
`Src/MultilinearProver.lean`: variable `0` is the most significant bit), previous
challenges `r ∈ 𝔽^j` and current Boolean coordinate `b`, the reference message is

    q_j(b) = Σ_{a ∈ {0,1}^j} Σ_{c ∈ {0,1}^m} χ_a(r) · f(a, b, c)        (j + 1 + m = n)

where `χ_a(r) = ∏_i eq(r_i, a_i)` is the multilinear Lagrange weight
(`eq(w, x) = w·x + (1-w)(1-x)`, the factor of CompPoly's `eqTilde_eq_prod`).

Nothing here calls a prover algorithm. The table is accessed through a function
`f : Fin (2^n) → 𝔽` (an input-access interface), so streaming algorithms that
never materialise a table can be compared against the same target.

Index arithmetic has one constructor, `catIdx` (bit-string concatenation, i.e.
Mathlib's `finProdFinEquiv`); `consIdx`, `snocIdx` and `roundIdx` are instances.
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

variable {𝔽 : Type*}

/-! ### Index arithmetic -/

/-- Mixed-radix pairing `(x, y) ↦ B·x + y` (`x` is the high-order part): Mathlib's
`finProdFinEquiv`, re-typed along `A * B = N`. -/
def pairIdx {A B N : ℕ} (h : A * B = N) (x : Fin A) (y : Fin B) : Fin N :=
  Fin.cast h (finProdFinEquiv (x, y))

theorem two_pow_mul_two_pow {p q n : ℕ} (h : p + q = n) : 2 ^ p * 2 ^ q = 2 ^ n := by
  rw [← h, pow_add]

/-- Concatenate bit strings `a ∈ {0,1}^p`, `c ∈ {0,1}^q`: value `2^q·a + c`. -/
def catIdx {p q n : ℕ} (h : p + q = n) (a : Fin (2 ^ p)) (c : Fin (2 ^ q)) : Fin (2 ^ n) :=
  pairIdx (two_pow_mul_two_pow h) a c

/-- Prepend a top (most significant) bit: value `2^j·b + a`. -/
def consIdx {j : ℕ} (b : Fin 2) (a : Fin (2 ^ j)) : Fin (2 ^ (j + 1)) :=
  catIdx (Nat.add_comm 1 j) b a

/-- Append a low (least significant) bit: value `2·a + b`. -/
def snocIdx {j : ℕ} (a : Fin (2 ^ j)) (b : Fin 2) : Fin (2 ^ (j + 1)) :=
  catIdx rfl a b

/-- The round split `(a, b, c) ∈ {0,1}^j × {0,1} × {0,1}^m` of an index in `{0,1}^n`. -/
def roundIdx {j m n : ℕ} (h : j + 1 + m = n) (a : Fin (2 ^ j)) (b : Fin 2) (c : Fin (2 ^ m)) :
    Fin (2 ^ n) :=
  catIdx h (snocIdx a b) c

/-! ### Lagrange weights -/

/-- A bit as a field element. -/
def bitVal [Zero 𝔽] [One 𝔽] (b : Fin 2) : 𝔽 := if b = 1 then 1 else 0

/-- One coordinate of the equality kernel: `eq(w, x) = w·x + (1-w)(1-x)`
(the factor in CompPoly's `CMlPolynomialEval.eqTilde_eq_prod`). -/
def eqf [CommRing 𝔽] (w x : 𝔽) : 𝔽 := w * x + (1 - w) * (1 - x)

/-- MSB Lagrange weight `χ_a(r) = ∏_i eq(r_i, a_i)` for `a ∈ {0,1}^j`. -/
def chi [CommRing 𝔽] {j : ℕ} (r : Fin j → 𝔽) (a : Fin (2 ^ j)) : 𝔽 :=
  ∏ i : Fin j, eqf (r i) (boolPoint_msb a i)

/-! ### Reference messages -/

/-- `q(b) = Σ_{a,c} χ_a(r) · f(a, b, c)` for the split `j + 1 + m = n`. -/
def refEval [CommRing 𝔽] {j m n : ℕ} (f : Fin (2 ^ n) → 𝔽) (h : j + 1 + m = n)
    (r : Fin j → 𝔽) (b : Fin 2) : 𝔽 :=
  ∑ a : Fin (2 ^ j), ∑ c : Fin (2 ^ m), chi r a * f (roundIdx h a b c)

theorem round_split {n : ℕ} (i : Fin n) : i.val + 1 + (n - (i.val + 1)) = n := by omega

/-- Reference round-`i` message `(q_i(0), q_i(1))`, given the `i` previous challenges. -/
def refMessage [CommRing 𝔽] {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (i : Fin n) (r : Fin i.val → 𝔽) :
    𝔽 × 𝔽 :=
  (refEval f (round_split i) r 0, refEval f (round_split i) r 1)

/-- The first `i` challenges. -/
def prefixOf {n : ℕ} (ch : Fin n → 𝔽) (i : Fin n) : Fin i.val → 𝔽 :=
  fun j => ch ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt)⟩

/-- Reference transcript: round `i` uses only the challenges before `i`. -/
def refTranscript [CommRing 𝔽] {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) :
    List (𝔽 × 𝔽) :=
  List.ofFn fun i => refMessage f i (prefixOf ch i)

end SumcheckProtocol.EvalRef
