import VectorCommitment.Instances.SeparatedForest.Forest

/-! Independent BLAKE3 known-answer fixture. The digest table was computed with Rust
`blake3 1.8.5` (standard 32-byte hash of each complete preimage). The Lean callback
recognizes only those exact preimages. This exercises serialization, tree addressing,
and the opening payload without adding a hash implementation to the generic scheme. -/
namespace SeparatedForest.Tests.Blake3

private def bytes (n : Nat) (s : String) : Bytes n := IdBytes <| s.toList
where
  digit (c : Char) := if c ≤ '9' then c.toNat - '0'.toNat else 10 + c.toNat - 'a'.toNat
  IdBytes (cs : List Char) : Bytes n := Vector.ofFn fun i =>
    UInt8.ofNat (16 * digit cs[2*i.val]! + digit cs[2*i.val+1]!)

private def digests : Array (Bytes 32) := #[
  bytes 32 "7541c0ceb88940dd3504543ad04d80c7d618b44ac2c909cfa1270654b565424f",
  bytes 32 "43bcde728dbbe255ca71c3fe083235ce55cf8254531753de98253ef4dc419784",
  bytes 32 "ed50f41a06c08877911f378c835e7562033fea38bffc87a5844e21a2096022f0",
  bytes 32 "8226ead6884f40ca9b5ce1dc151c2e552735469469521665d007340d54ac715f",
  bytes 32 "1f19cc1c0e7ff4af28faedc2ec6ccc27b021de1ce1e386f28c3dfde89d3feba0",
  bytes 32 "c4fa6aab40509a1502135830332239407b527e9aa5f2a23c6a6b77b3903b2038",
  bytes 32 "b35d1c7c893abb04e1daedf1e16a0b322dafe6c222e60e139e146e9293aaf3aa",
  bytes 32 "8e5611871d7eb6083fb2d4d5015a174b9623c886df25b1539da205030f68307e",
  bytes 32 "8f9ae8af404fce123b70f573c0d4a441128089f8663abf0b10f253f0f3435856",
  bytes 32 "e02ddba0bd11f59e818d2fb31d5d85522c906218aa02a5c1efece40e7316bc48"]

private def repeated (n : Nat) (b : UInt8) : Bytes n := Vector.replicate n b

-- Literal prefix for these small addresses, independent of the production encoder.
private def prefixBytes (sid level index count : UInt8) : List UInt8 :=
  List.replicate 32 80 ++ List.replicate 32 sid ++ [0, level] ++
    [0, 0, 0, 0, 0, 0, 0, index, count]

private def leafEntry (sid depth index pos : UInt8) : List UInt8 :=
  prefixBytes sid depth index 1 ++ List.replicate 16 pos ++ List.replicate 16 (16+pos)

private def nodeEntry (sid level index : UInt8) (left right : Nat) : List UInt8 :=
  prefixBytes sid level index 2 ++ digests[left]!.toList ++ digests[right]!.toList

private def hash (s : List UInt8) : Bytes 32 := IdLookup
where
  IdLookup := (([leafEntry 65 2 1 0, leafEntry 65 2 2 1, leafEntry 65 2 3 2, leafEntry 65 2 4 3,
      nodeEntry 65 1 1 0 1, nodeEntry 65 1 2 2 3, nodeEntry 65 0 1 4 5,
      leafEntry 66 1 1 4, leafEntry 66 1 2 5, nodeEntry 66 0 1 7 8].zip digests.toList).lookup s).getD default

private def agreesWithRust : Bool := (_root_.Id.run do
  let p : Profile 16 32 :=
    ⟨repeated 32 80, [⟨repeated 32 65, 2⟩, ⟨repeated 32 66, 1⟩], hash, hash⟩
  let rows := Array.ofFn (fun i : Fin 6 => repeated 16 (UInt8.ofNat i))
  let salts := Array.ofFn (fun i : Fin 6 => repeated 16 (UInt8.ofNat (16+i)))
  let some (roots, st) := commit p rows salts | return false
  let qs := [0, 1, 5]
  let some op := openRows p st qs | return false
  let vals := qs.map (fun i => rows[i]!)
  let payload := vals.flatMap Vector.toList ++ [salts[0]!, salts[1]!, salts[5]!].flatMap Vector.toList ++
    digests[5]!.toList ++ digests[7]!.toList
  return roots == [digests[6]!, digests[9]!] && openingBytes vals op == payload &&
    checkBytes p roots qs payload)

example : agreesWithRust = true := by native_decide

end SeparatedForest.Tests.Blake3
