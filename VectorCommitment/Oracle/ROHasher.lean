import VectorCommitment.Properties.Probability.RandomOracle

/-!
# The Merkle random-oracle spec

`MerkleROSpec κ` is the `OracleSpec` of a random oracle over byte-string
queries with `κ`-bit answers. Kilian's adversary (`Kilian.Adversary`) is
parametrised by an oracle spec, and this is the one for a Merkle tree.
-/

namespace ROHasher

/-- The `OracleSpec` corresponding to a Merkle RO with `κ`-bit digests. -/
def MerkleROSpec (κ : Nat) : OracleSpec where
  Domain := List ByteArray
  Range  := List.Vector Bool κ
  decEqDomain := inferInstance
  fintypeRange := inferInstance
  inhabitedRange := ⟨List.Vector.replicate κ false⟩

end ROHasher
