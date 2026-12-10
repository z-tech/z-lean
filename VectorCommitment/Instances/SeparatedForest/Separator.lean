/-! Fixed-width vertex addressing for the 128-bit profile of the Merkle draft. -/
namespace MerkleDraft

abbrev Id := Vector UInt8 32

private def be (width value : Nat) : List UInt8 :=
  (List.range width).reverse.map fun i => UInt8.ofNat (value / 256 ^ i)

/-- Draft λ = 128 profile, using big-endian fields and one-based vertex indices.
Callers bound level, index and real-child count to their respective widths. -/
def separator (pid sid : Id) (level index children : Nat) : List UInt8 :=
  pid.toList ++ sid.toList ++ be 2 level ++ be 8 index ++ be 1 children

@[simp] theorem separator_length (pid sid : Id) (level index children : Nat) :
    (separator pid sid level index children).length = 75 := by
  simp [separator, be]

end MerkleDraft
