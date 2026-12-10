import VectorCommitment.Instances.ArkMc.BindingRom
import VectorCommitment.Instances.ArkMc.Extract

/-! # ark-mc implements the vector commitment contract

The statements a reviewer reads, after `Contract.lean`. Each names the scheme
(an ark-mc configuration `r` whose every level hashes with the random oracle,
for messages of `n` symbols), the verifier model, and the error bounds.
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {κ : Nat}

/-- **Unsalted ark-mc trees implement the non-hiding contract**, for every
valid configuration, with the canonical verifier. Binding error
`q(q−1)/2^(κ+1)`; extraction error `(q + capWidth)²(maxArity + 1)/2^κ`. -/
theorem arkMc_implements_non_hiding (r : RomConfig κ) (n : Nat) (H₀ : List UInt8 → Digest κ)
    (hv : (r.at H₀).valid n = true) (q : Nat) :
    NonHiding (romVerifier r n H₀) q
      ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1))
      (((q + r.capWidth : ℝ≥0∞) ^ 2 * (r.maxArity + 1)) / 2 ^ κ) where
  complete := contract_complete (r.at H₀) n hv
  binding := binding_rom_canonical r n H₀ q
  extractable := extractable_rom_canonical r n H₀ q

end ArkMc
