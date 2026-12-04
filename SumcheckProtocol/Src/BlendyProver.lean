import SumcheckProtocol.Src.LagrangeStream
import Batteries.Data.Vector.Basic

/-!
# BlendySC (ePrint 2024/524, §§4.1–4.4)

The `n` rounds are partitioned into consecutive stages with lengths `stages`
(`stages.sum = n`; the paper's `k` stages of length `n/k`, or any uneven
partition). For a stage with `P` previous variables, `L` stage variables and
`Q` later variables (`P + L + Q = n`):

* §4.2 `blendyAux`: `AUX[b2] = Σ_{b1} χ_{b1}(r1) · Σ_{b3} f(b1, b2, b3)`, one pass
  over the input: for each `b1` (weights `χ_{b1}(r1)` from the sequential
  generator `lagSum`, §4.1) and each `b2`, `AUX[b2] += χ_{b1}(r1) · Σ_{b3} f(b1,b2,b3)`
  on a single `2^L` accumulator table.
* §4.2 `prefixSums`: exclusive prefix sums `PS[i] = Σ_{k<i} AUX[k]` (length
  `2^L + 1`, so a block sum is `PS[hi] - PS[lo]`; the paper's inclusive
  `S[j] - S[i-1]` with `S[-1] = 0`).
* §4.3 `blendyMessage`: in-stage round `j` (`j + 1 + E = L`), eq. (1):
  `p(β) = Σ_{a ∈ {0,1}^j} LagVector[a] · (PS[(2a+β+1)·2^E] - PS[(2a+β)·2^E])`.
* §4.4 step 2(f) `lagUpdate`: `LagVector'[2a+β] = LagVector[a] · χ_β(r_j)`.
* §4.4 `blendyRounds`: stages in sequence; a stage reads only the challenges of
  earlier rounds (`ch ⟨P + j, _⟩` is read after the round-`(P+j)` message).

The input is accessed through `f : Fin (2^n) → 𝔽` and is read once per stage.
A zero-length stage is skipped (no AUX pass).
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

variable {𝔽 : Type*} [CommRing 𝔽]

/-- Index of `(b1, b2, b3) ∈ {0,1}^P × {0,1}^L × {0,1}^Q`. -/
def auxIdx {P L Q n : ℕ} (h : P + (L + Q) = n) (b1 : Fin (2 ^ P)) (b2 : Fin (2 ^ L))
    (b3 : Fin (2 ^ Q)) : Fin (2 ^ n) :=
  catIdx h b1 (catIdx rfl b2 b3)

/-- §4.2 `Aux_f(r1)`: `AUX[b2] = Σ_{b1} χ_{b1}(r1) · Σ_{b3} f(b1, b2, b3)`. -/
def blendyAux {P L Q n : ℕ} (f : Fin (2 ^ n) → 𝔽) (h : P + (L + Q) = n) (r1 : Fin P → 𝔽) :
    Vector 𝔽 (2 ^ L) :=
  lagSum r1 1
    (fun aux b1 v => Vector.ofFn fun b2 => aux[b2] + v * loopSum (2 ^ Q) fun b3 => f (auxIdx h b1 b2 b3))
    (Vector.replicate (2 ^ L) 0)

/-- §4.2 exclusive prefix sums `PS[i] = Σ_{k<i} x[k]`, one linear scan. -/
def prefixSums {N : ℕ} (x : Vector 𝔽 N) : Vector 𝔽 (N + 1) :=
  x.scanl (· + ·) 0

theorem half_lt_two_pow {j : ℕ} (i : Fin (2 ^ (j + 1))) : i.val / 2 < 2 ^ j := by
  have : i.val < 2 ^ j * 2 := by rw [← pow_succ]; exact i.isLt
  omega

/-- §4.4 step 2(f): `LagVector'[2a+β] = LagVector[a] · χ_β(w)`. -/
def lagUpdate {j : ℕ} (v : Vector 𝔽 (2 ^ j)) (w : 𝔽) : Vector 𝔽 (2 ^ (j + 1)) :=
  let w0 := 1 - w
  Vector.ofFn fun i => v[i.val / 2]'(half_lt_two_pow i) * (if i.val % 2 = 0 then w0 else w)

theorem block_le {j E L : ℕ} (hL : j + 1 + E = L) (a : Fin (2 ^ j)) (b : Fin 2) :
    2 ^ E * (2 * a.val + b.val) + 2 ^ E ≤ 2 ^ L := by
  have ha := a.isLt
  have hb := b.isLt
  have : 2 * a.val + b.val + 1 ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
  calc 2 ^ E * (2 * a.val + b.val) + 2 ^ E = 2 ^ E * (2 * a.val + b.val + 1) := by ring
    _ ≤ 2 ^ E * 2 ^ (j + 1) := Nat.mul_le_mul_left _ this
    _ = 2 ^ L := by rw [← hL, ← pow_add]; ring_nf

/-- §4.3 eq. (1): in-stage round `j` with `E` later in-stage variables. -/
def blendyMessage {L j E : ℕ} (ps : Vector 𝔽 (2 ^ L + 1)) (hL : j + 1 + E = L)
    (lag : Vector 𝔽 (2 ^ j)) : 𝔽 × 𝔽 :=
  let q : Fin 2 → 𝔽 := fun b => loopSum (2 ^ j) fun a =>
    lag[a] * (ps[2 ^ E * (2 * a.val + b.val) + 2 ^ E]'(by have := block_le hL a b; omega)
      - ps[2 ^ E * (2 * a.val + b.val)]'(by
        have := block_le hL a b; have := Nat.two_pow_pos E; omega))
  (q 0, q 1)

/-- The rounds of one stage, from in-stage round `j` on (`e` rounds left). The
challenge of global round `P + j` is read only after that round's message. -/
def blendyStage {n L : ℕ} (ps : Vector 𝔽 (2 ^ L + 1)) (ch : Fin n → 𝔽) (P : ℕ) :
    (j e : ℕ) → j + e = L → P + L ≤ n → Vector 𝔽 (2 ^ j) → List (𝔽 × 𝔽)
  | _, 0, _, _, _ => []
  | j, e + 1, hL, hn, lag =>
      blendyMessage ps (show j + 1 + e = L by omega) lag ::
        blendyStage ps ch P (j + 1) e (by omega) hn (lagUpdate lag (ch ⟨P + j, by omega⟩))

/-- §4.4: the stages in sequence, starting after `P` variables. -/
def blendyRounds {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) :
    (stages : List ℕ) → (P : ℕ) → P + stages.sum = n → List (𝔽 × 𝔽)
  | [], _, _ => []
  | 0 :: Ls, P, hP => blendyRounds f ch Ls P (by simpa using hP)
  | (L + 1) :: Ls, P, hP =>
      have h : P + (L + 1 + Ls.sum) = n := by rw [List.sum_cons] at hP; omega
      let ps := prefixSums (blendyAux f h fun i : Fin P => ch ⟨i.val, by omega⟩)
      blendyStage ps ch P 0 (L + 1) (by omega) (by omega) (Vector.replicate (2 ^ 0) 1)
        ++ blendyRounds f ch Ls (P + (L + 1)) (by omega)

/-- BlendySC with stage lengths `stages` (`stages.sum = n`). -/
def blendyProver {n : ℕ} (stages : List ℕ) (hs : stages.sum = n) (f : Fin (2 ^ n) → 𝔽)
    (ch : Fin n → 𝔽) : List (𝔽 × 𝔽) :=
  blendyRounds f ch stages 0 (by omega)

end SumcheckProtocol.EvalRef
