import VectorCommitment.Src.Merkle.SeparatedForest

namespace SeparatedForest.Tests

-- An order-sensitive test digest makes field, child, and sibling ordering observable.
-- The literal roots and siblings below were computed independently of the Lean traversal.
private def hash (xs : List UInt8) : Bytes 4 := IdHash (xs.foldl mix (2166136261 : UInt32))
where
  mix (h : UInt32) (b : UInt8) := (h ^^^ b.toUInt32) * 16777619
  IdHash (h : UInt32) := #v[(h >>> 24).toUInt8, (h >>> 16).toUInt8, (h >>> 8).toUInt8, h.toUInt8]

private def fill (n : Nat) (x : UInt8) : Bytes n := Vector.replicate n x
private def profile : Profile 1 4 :=
  ⟨fill 32 80, [⟨fill 32 65, 2⟩, ⟨fill 32 66, 1⟩], hash, hash⟩
private def rows := Array.ofFn (fun i : Fin 6 => fill 1 (UInt8.ofNat i))
private def salts := Array.ofFn (fun i : Fin 6 => fill 16 (UInt8.ofNat (16+i)))

private def test : Bool := (_root_.Id.run do
  let some (roots, st) := commit profile rows salts | return false
  unless roots == [#v[224, 100, 119, 212], #v[84, 174, 148, 127]] do return false
  let qs := [0, 1, 5]
  let some op := openRows profile st qs | return false
  unless op.siblings == [#v[160, 123, 139, 150], #v[136, 87, 165, 224]] do return false
  let vals : List (Bytes 1) := qs.map (fun i => rows[i]!)
  let bytes := openingBytes vals op
  unless checkBytes profile roots qs bytes do return false
  for mask in [:64] do
    let q := (List.range 6).filter (fun i => mask.testBit i)
    let some o := openRows profile st q | return false
    unless checkBytes profile roots q (openingBytes (q.map (fun i => rows[i]!)) o) do return false
  let wrongSession : Profile 1 4 := {profile with trees := [⟨fill 32 67, 2⟩, ⟨fill 32 66, 1⟩]}
  let dupSession := {profile with trees := [⟨fill 32 65, 2⟩, ⟨fill 32 65, 1⟩]}
  return !(checkBytes wrongSession roots qs bytes || checkBytes ({profile with pid := fill 32 0} : Profile 1 4) roots qs bytes ||
    checkBytes profile roots.reverse qs bytes || checkBytes profile roots [0,0,5] bytes ||
    checkBytes profile roots [1,0,5] bytes || checkBytes profile roots [0,1,6] bytes ||
    checkBytes profile roots qs (bytes.dropLast) || checkBytes profile roots qs (bytes ++ [0]) ||
    checkBytes profile roots qs (bytes ++ [0,0,0,0]) ||
    check profile roots qs vals {op with siblings := op.siblings.reverse} ||
    check profile roots qs vals {op with salts := op.salts.reverse} ||
    check profile roots qs vals.reverse op || (commit dupSession rows salts).isSome))

example : test = true := by native_decide

private inductive Client where | mk
private instance : Parameters Client 1 4 where
  profile := profile
  saltAt seed i := fill 16 (seed.toUInt8 + UInt8.ofNat i)

private abbrev VC := Scheme Client 1 4

private def viaInterface : Bool := (_root_.Id.run do
  let qs := [0, 1, 5]
  let vals : List (Bytes 1) := qs.map (fun i => rows[i]!)
  let pp := HidingVectorCommitment.setup_hiding (V := VC) 6 3 ⟨0⟩
  let (ck, vk) := HidingVectorCommitment.trim_hiding (V := VC) pp 6 3
  let (root, st) := HidingVectorCommitment.commit_hiding (V := VC) ck rows.toList ⟨16⟩
  let op := HidingVectorCommitment.open_hiding (V := VC) ck rows.toList root qs vals st
  let some (expected, _) := commit profile rows salts | return false
  return @BEq.beq (Option (List (Bytes 4))) _ root (some expected) && HidingVectorCommitment.check_hiding (V := VC) vk root qs vals op)

example : viaInterface = true := by native_decide

end SeparatedForest.Tests
