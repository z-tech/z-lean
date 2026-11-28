import SumcheckProtocol.Src.MultilinearProver
import SumcheckProtocol.Src.EvalForm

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

Index arithmetic is expressed with a single constructor `pairIdx`
(`(x, y) ↦ B·x + y`); `consIdx`, `snocIdx`, `catIdx` and `roundIdx` are its
instances for prepending a top bit, appending a low bit, concatenating two bit
strings, and the round split `(a, b, c)`.
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

variable {𝔽 : Type*}

/-! ### Index arithmetic -/

theorem pairIdx_lt {A B N : ℕ} (h : A * B = N) {x y : ℕ} (hx : x < A) (hy : y < B) :
    B * x + y < N := by
  subst h
  calc B * x + y < B * x + B := by omega
    _ = B * (x + 1) := by ring
    _ ≤ B * A := Nat.mul_le_mul_left _ hx
    _ = A * B := Nat.mul_comm _ _

/-- Mixed-radix pairing `(x, y) ↦ B·x + y`; `x` is the high-order part. -/
def pairIdx {A B N : ℕ} (h : A * B = N) (x : Fin A) (y : Fin B) : Fin N :=
  ⟨B * x.val + y.val, pairIdx_lt h x.isLt y.isLt⟩

theorem two_mul_two_pow (j : ℕ) : 2 * 2 ^ j = 2 ^ (j + 1) := (pow_succ' 2 j).symm

theorem two_pow_mul_two (j : ℕ) : 2 ^ j * 2 = 2 ^ (j + 1) := (pow_succ 2 j).symm

theorem two_pow_mul_two_pow {p q n : ℕ} (h : p + q = n) : 2 ^ p * 2 ^ q = 2 ^ n := by
  rw [← h, pow_add]

/-- Prepend a top (most significant) bit: value `2^j·b + a`. -/
def consIdx {j : ℕ} (b : Fin 2) (a : Fin (2 ^ j)) : Fin (2 ^ (j + 1)) :=
  pairIdx (two_mul_two_pow j) b a

/-- Append a low (least significant) bit: value `2·a + b`. -/
def snocIdx {j : ℕ} (a : Fin (2 ^ j)) (b : Fin 2) : Fin (2 ^ (j + 1)) :=
  pairIdx (two_pow_mul_two j) a b

/-- Concatenate bit strings `a ∈ {0,1}^p`, `c ∈ {0,1}^q`: value `2^q·a + c`. -/
def catIdx {p q n : ℕ} (h : p + q = n) (a : Fin (2 ^ p)) (c : Fin (2 ^ q)) : Fin (2 ^ n) :=
  pairIdx (two_pow_mul_two_pow h) a c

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

/-- Reference round-`i` message `(q_i(0), q_i(1))`, given the `i` previous challenges. -/
def refMessage [CommRing 𝔽] {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (i : Fin n) (r : Fin i.val → 𝔽) :
    𝔽 × 𝔽 :=
  (refEval f (snoc_split_eq i) r 0, refEval f (snoc_split_eq i) r 1)

/-- The first `i` challenges. -/
def prefixOf {n : ℕ} (ch : Fin n → 𝔽) (i : Fin n) : Fin i.val → 𝔽 :=
  fun j => ch ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt)⟩

/-- Reference transcript: round `i` uses only the challenges before `i`. -/
def refTranscript [CommRing 𝔽] {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) :
    List (𝔽 × 𝔽) :=
  List.ofFn fun i => refMessage f i (prefixOf ch i)

end SumcheckProtocol.EvalRef
