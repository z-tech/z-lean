import Mathlib.Algebra.Field.Basic
import Lean.Elab.Tactic.Omega

/-!
# Shared folding and total finite readers

Protocol-independent operations used by sumcheck, the verifier, and simulation.
The same fold implementation is used for scalar rows and vector-valued kernels.
Folds use the form `g c + θ (g (c + half) - g c)`, which is correct in every characteristic.
-/

namespace IOPKnowledge.Folding
variable {F : Type}

/-- Read a finite vector, returning zero outside its range. -/
def cellD [Zero F] {L : ℕ} (s : Fin L → F) (i : ℕ) : F := if h : i < L then s ⟨i, h⟩ else 0

/-- one top-bit fold of ℕ-indexed columns, `half` columns after the fold (`foldOnce` pattern) -/
def foldN {W : Type} [Add W] [Sub W] [SMul F W] (θ : F) (half : ℕ) (g : ℕ → W) : ℕ → W :=
  fun c => g c + θ • (g (c + half) - g c)

/-- `j` folds of a stage with `μ` column bits; `θ i` is `θ_i` (`1 ≤ i ≤ j`) -/
def foldsN {W : Type} [Add W] [Sub W] [SMul F W] (μ : ℕ) (θ : ℕ → F) : ℕ → (ℕ → W) → ℕ → W
  | 0, g => g
  | j + 1, g => foldN (θ (j + 1)) (2 ^ (μ - (j + 1))) (foldsN μ θ j g)

/-- A relation preserved by one butterfly holds at every live column after a
bounded sequence of folds. The input arrays may have arbitrary tails. -/
theorem foldsN_rel {U V : Type} [Add U] [Sub U] [SMul F U] [Add V] [Sub V] [SMul F V]
    (R : U → V → Prop) (step : ∀ t : F, ∀ {a b x y}, R a x → R b y →
      R (a + t • (b - a)) (x + t • (y - x))) (μ : ℕ) (θ : ℕ → F)
    {g : ℕ → U} {h : ℕ → V} (start : ∀ i < 2^μ, R (g i) (h i)) :
    ∀ j, j ≤ μ → ∀ i, i < 2^(μ-j) → R (foldsN μ θ j g i) (foldsN μ θ j h i)
  | 0, _, i, hi => start i (by simpa using hi)
  | j+1, hj, i, hi => by
    have width : 2^(μ-j) = 2^(μ-(j+1)) + 2^(μ-(j+1)) := by
      rw [show μ-j = μ-(j+1)+1 by omega, Nat.pow_succ, Nat.mul_two]
    exact step _ (foldsN_rel R step μ θ start j (by omega) i (by omega))
      (foldsN_rel R step μ θ start j (by omega) _ (by omega))

variable [Field F]

/-- a typed `m × K` matrix as ℕ-indexed data (zero outside) -/
def natOf2 {m K : ℕ} (k : Fin m → Fin K → F) : ℕ → ℕ → F :=
  fun c i => if h : c < m ∧ i < K then k ⟨c, h.1⟩ ⟨i, h.2⟩ else 0

/-- Folds depend only on challenges already consumed. -/
theorem foldsN_congr {W : Type} [Add W] [Sub W] [SMul F W] (μ : ℕ)
    (θ θ' : ℕ → F) (g : ℕ → W) :
    ∀ j, (∀ i, 1 ≤ i → i ≤ j → θ i = θ' i) → foldsN μ θ j g = foldsN μ θ' j g
  | 0, _ => rfl
  | j + 1, h => by
    simp only [foldsN]
    rw [foldsN_congr μ θ θ' g j (fun i h1 h2 => h i h1 (by omega)),
      h (j + 1) (by omega) le_rfl]

end IOPKnowledge.Folding
