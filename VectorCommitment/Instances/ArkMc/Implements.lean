import VectorCommitment.Instances.ArkMc.Rom.BindingRom
import VectorCommitment.Instances.ArkMc.Rom.Extract
import VectorCommitment.Instances.ArkMc.Rom.ExtractBased
import VectorCommitment.Instances.ArkMc.Hiding.Equivocation

/-! # ark-mc implements the vector commitment contract

The statements a reviewer reads, after `Contract.lean`. Each names the scheme
(an ark-mc configuration `r` whose every level hashes with the random oracle,
for messages of `n` symbols), the verifier and prover models, the error bounds
and any hypotheses.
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

/-- The deterministic commit of a salted tree uses the fixed salt everywhere,
so completeness follows from completeness for every salt vector. -/
theorem complete_based_fixed {α Sym Salt : Type} [DecidableEq α] (k : BasedKey α Sym Salt)
    (hv : k.cfg.valid k.n = true) : Complete (basedInstance k) := by
  intro msg qs
  have h := hidingComplete k hv msg qs (Vector.replicate k.n k.fixed)
  have e : msg.toList.length = k.n := Vector.length_toList
  change checkBased k (commitBased k.cfg k.leaf msg.toList (List.replicate msg.toList.length k.fixed)).1
    (qs.val.map Fin.val) (qs.val.map msg.get)
    (openBased k.cfg k.leaf msg.toList (List.replicate msg.toList.length k.fixed) (qs.val.map Fin.val)) = true
  change checkBased k (commitBased k.cfg k.leaf msg.toList (Vector.replicate k.n k.fixed).toList).1
    (qs.val.map Fin.val) (qs.val.map msg.get)
    (openBased k.cfg k.leaf msg.toList (Vector.replicate k.n k.fixed).toList (qs.val.map Fin.val)) = true at h
  rw [Vector.toList_replicate] at h
  rw [e]
  exact h

/-- Vectors related by `HEq` have equal lists once their lengths are equal. -/
theorem toList_eq_of_heq {α : Type} {a b : Nat} {x : Vector α a} {y : Vector α b}
    (hab : a = b) (h : HEq x y) : x.toList = y.toList := by
  subst hab; cases h; rfl

/-- For the salted instance, oblivious coins keep the salt list: the oracle's
key has the same length as the reference key by `hck`. -/
theorem coins_toList_of_oblivious {m s : Nat} (r : RomConfig κ) (n : Nat)
    (saltBytes : List.Vector Bool s → List UInt8) (fixed : List.Vector Bool s)
    (H₀ : List UInt8 → Digest κ)
    (pm : ProverModel _ (romVerifierBased (m := m) r n saltBytes fixed H₀))
    (hck : ∀ H, pm.ckAt H = r.basedKey n saltBytes fixed H) (hcoins : pm.ObliviousCoins) :
    ∀ H c, (pm.coinsAt H c).toList = c.toList := fun H c =>
  toList_eq_of_heq (by rw [hck]; rfl) (hcoins H c)

/-- **Salted ark-mc trees implement the hiding contract**, for every valid
configuration, with the canonical salted verifier and any prover model that
runs the honest commit and open. Binding error `q(q−1)/2^(κ+1)`; extraction
error `q(q−1)/2^(κ+1) + q·(capWidth + q·maxArity + n)/2^κ`; hiding and
equivocation error `n·q/2^s + V·q/2^κ` (`V` internal vertices, `s` salt bits).

Hypotheses beyond validity, each shown necessary by a counterexample
(`CoinsCounter.lean`, `FitCounter.lean`): `hcoins`, the contract's
`ProverModel.ObliviousCoins` (the prover's salts do not depend on the oracle);
`hfit`, fewer than `2^64` symbols and `2^16` levels.
`hsalt` (salts are encoded injectively) and `huniform` (honest salts are
uniform) describe the honest prover. -/
theorem arkMc_implements_hiding {m s : Nat} (r : RomConfig κ) (n : Nat)
    (saltBytes : List.Vector Bool s → List UInt8) (hsalt : Function.Injective saltBytes)
    (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ) (hv : (r.at H₀).valid n = true)
    (pm : ProverModel _ (romVerifierBased (m := m) r n saltBytes fixed H₀))
    (hck : ∀ H, pm.ckAt H = r.basedKey n saltBytes fixed H)
    (hcoins : pm.ObliviousCoins)
    (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat) :
    Hiding pm q
      ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1))
      ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) +
        ((q * (r.capWidth + q * r.maxArity + n) : ℕ) : ℝ≥0∞) / 2 ^ κ)
      ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ)
      ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ) where
  complete := complete_based_fixed _ hv
  binding := binding_rom_based r n saltBytes fixed H₀ q
  extractable := extractable_rom_based r n saltBytes fixed H₀ q
  hidingComplete := hidingComplete _ hv
  privacy := privacy_rom' r n saltBytes hsalt fixed _ (fun _ => rfl) pm hck (coins_toList_of_oblivious r n saltBytes fixed H₀ pm hck hcoins) hfit huniform q
  equivocation := equivocation_prom_tight r n saltBytes hsalt fixed _ (fun _ => rfl) pm hck (coins_toList_of_oblivious r n saltBytes fixed H₀ pm hck hcoins) hfit
    huniform q

end ArkMc
