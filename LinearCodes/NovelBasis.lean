import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-! # LCH14 novel polynomial basis over a characteristic-two field

The subspace vanishing polynomials of Lin–Chung–Han (2014), used by the additive
NTT / Reed–Solomon encoding over an 𝔽₂-subspace: `W₀ = X`,
`W_{j+1} = Wⱼ · (Wⱼ + Wⱼ(βⱼ))`. Over a characteristic-two field with an
𝔽₂-independent sequence `β`, `Wⱼ` is the (monic, degree `2^j`) polynomial
vanishing on the span of `β₀,…,β_{j-1}`.

This is the canonical novel-basis definition; the degree and forward-transform
results live in `LinearCodes.NovelBasisDegree` and `LinearCodes.NovelBasisFFT`.

Protocol-neutral mathematics for the generic linear-codes layer. What is proved
here: the recurrence and the normalized/tensor bases, and that the novel-basis
Reed–Solomon `encode` is 𝔽-linear. Standing obligations: `Wⱼ` degree/vanishing,
`encode = additive-FFT`, and the faithful affine-subspace domain. -/
namespace LinearCodes.NovelBasis
open Polynomial
open scoped BigOperators
variable {F : Type*} [Field F]

/-- LCH14 subspace vanishing polynomials `Wⱼ` for an 𝔽₂-basis sequence `β`. -/
noncomputable def Wpoly (beta : ℕ → F) : ℕ → F[X]
  | 0     => X
  | (j+1) => (Wpoly beta j) * (Wpoly beta j + C ((Wpoly beta j).eval (beta j)))

@[simp] theorem Wpoly_zero (beta : ℕ → F) : Wpoly beta 0 = X := rfl

theorem Wpoly_succ (beta : ℕ → F) (j : ℕ) :
    Wpoly beta (j + 1)
      = (Wpoly beta j) * (Wpoly beta j + C ((Wpoly beta j).eval (beta j))) := rfl

/-- Normalized novel basis `Ŵⱼ = Wⱼ / Wⱼ(βⱼ)` (scaled so `Ŵⱼ(βⱼ) = 1`). -/
noncomputable def What (beta : ℕ → F) (j : ℕ) : F[X] :=
  C ((Wpoly beta j).eval (beta j))⁻¹ * Wpoly beta j

/-- Tensor basis `b_i = ∏ Ŵⱼ` over the set bits `j < k` of `i`. A length-`m`
coefficient vector in this basis is a polynomial of degree `< m`, so the code is
the Reed–Solomon code of that degree bound. -/
noncomputable def basis (beta : ℕ → F) (k i : ℕ) : F[X] :=
  ∏ j ∈ (Finset.range k).filter (fun j => i.testBit j), What beta j

@[simp] theorem basis_zero_bits (beta : ℕ → F) (k : ℕ) : basis beta k 0 = 1 := by
  simp [basis]

/-- Reed–Solomon encoding in the novel basis on an explicit evaluation domain
`dom : Fin D → F`: evaluate the degree-`<m` polynomial `∑ᵢ cᵢ·b_i` at each point.
The LCH14 additive NTT realizes this on an affine 𝔽₂-subspace domain
(`xᵢ = offset + ⟨bits of i⟩`, embedding `i`'s bits as field elements — **not** the
`ℕ`-cast, which collapses in characteristic two); `encode = additive-FFT` and the
faithful domain are standing obligations. -/
noncomputable def encode (beta : ℕ → F) (k m D : ℕ) (dom : Fin D → F) (c : Fin m → F) :
    Fin D → F :=
  fun x => ∑ i : Fin m, c i * (basis beta k i.val).eval (dom x)

/-- `encode` is additive. -/
theorem encode_add (beta : ℕ → F) (k m D : ℕ) (dom : Fin D → F) (c d : Fin m → F)
    (x : Fin D) :
    encode beta k m D dom (fun i => c i + d i) x
      = encode beta k m D dom c x + encode beta k m D dom d x := by
  simp only [encode]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- `encode` is homogeneous. With `encode_add` the code is 𝔽-linear. -/
theorem encode_smul (beta : ℕ → F) (k m D : ℕ) (dom : Fin D → F) (a : F) (c : Fin m → F)
    (x : Fin D) :
    encode beta k m D dom (fun i => a * c i) x = a * encode beta k m D dom c x := by
  simp only [encode]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The zero message encodes to the zero codeword. -/
@[simp] theorem encode_zero (beta : ℕ → F) (k m D : ℕ) (dom : Fin D → F) (x : Fin D) :
    encode beta k m D dom (fun _ => 0) x = 0 := by
  simp [encode]

end LinearCodes.NovelBasis
