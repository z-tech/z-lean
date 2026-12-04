import VectorCommitment.Src.Trait

/-! Based binary Merkle forests for row oracles. Each tree is a separate draft instance
with its own session ID. The public layout orders the roots and assigns global positions.
The profile fixes the hash operations, row width, digest width, and identifiers. -/
namespace SeparatedForest

abbrev Bytes (n : Nat) := Vector UInt8 n
abbrev Salt := Bytes 16
abbrev Id := Bytes 32

structure TreeSpec where
  sid : Id
  depth : Nat
deriving Repr, DecidableEq

structure Profile (rowBytes digestBytes : Nat) where
  pid : Id
  trees : List TreeSpec
  leafHash : List UInt8 → Bytes digestBytes
  nodeHash : List UInt8 → Bytes digestBytes

private def be (width value : Nat) : List UInt8 :=
  (List.range width).reverse.map fun i => UInt8.ofNat (value / 256 ^ i)

/-- Draft λ = 128 profile, using big-endian fields and one-based vertex indices.
Depth < 64 ensures every index of a perfect binary tree fits the 64-bit field. -/
def separator (pid sid : Id) (level index children : Nat) : List UInt8 :=
  pid.toList ++ sid.toList ++ be 2 level ++ be 8 index ++ be 1 children

@[simp] theorem separator_length (pid sid : Id) (level index children : Nat) :
    (separator pid sid level index children).length = 75 := by
  simp [separator, be]

private def valid (trees : List TreeSpec) : Bool :=
  !trees.isEmpty && (trees.map TreeSpec.sid).Nodup && trees.all (·.depth < 64)

def capacity (trees : List TreeSpec) := (trees.map fun t => 2 ^ t.depth).sum

/-- Bytes submitted for one vertex: a fixed separator and two fixed-width fields. -/
def vertexInput (sep : List UInt8) (a : Bytes x) (b : Bytes y) : List UInt8 :=
  sep ++ (a.toList ++ b.toList)

theorem vertexInput_inj (sep : List UInt8) {a a' : Bytes x} {b b' : Bytes y}
    (h : vertexInput sep a b = vertexInput sep a' b') : a = a' ∧ b = b' := by
  have h' := List.append_cancel_left h
  have hlen : a.toList.length = a'.toList.length := by simp
  exact ⟨Vector.toList_inj.mp (List.append_inj_left h' hlen),
    Vector.toList_inj.mp (List.append_inj_right h' hlen)⟩

def parentInput (p : Profile r d) (t : TreeSpec) (level i : Nat) (a b : Bytes d) :=
  vertexInput (separator p.pid t.sid level (i+1) 2) a b

def leafInput (p : Profile r d) (t : TreeSpec) (i : Nat) (row : Bytes r) (salt : Salt) :=
  vertexInput (separator p.pid t.sid t.depth (i+1) 1) row salt

private def parent (p : Profile r d) (t : TreeSpec) (level i : Nat) (a b : Bytes d) :=
  p.nodeHash (parentInput p t level i a b)

private def leaf (p : Profile r d) (t : TreeSpec) (i : Nat) (row : Bytes r) (salt : Salt) :=
  p.leafHash (leafInput p t i row salt)

private def levels (p : Profile r d) (t : TreeSpec) : Nat → Array (Bytes d) → List (Array (Bytes d))
  | 0, xs => [xs]
  | j+1, xs =>
    xs :: levels p t j (Array.ofFn fun i : Fin (xs.size / 2) =>
      parent p t j i xs[2*i.val]! xs[2*i.val+1]!)

structure State (d : Nat) where
  salts : Array Salt
  layers : List (List (Array (Bytes d)))

/-- Explicit independent salt input; callers choose the salt sampler. -/
def commit (p : Profile r d) (rows : Array (Bytes r)) (salts : Array Salt) :
    Option (List (Bytes d) × State d) := do
  guard (0 < d && valid p.trees && rows.size == capacity p.trees && salts.size == rows.size)
  let mut offset := 0
  let mut roots := #[]
  let mut layers := #[]
  for t in p.trees do
    let n := 2 ^ t.depth
    let leaves := Array.ofFn fun i : Fin n => leaf p t i rows[offset+i.val]! salts[offset+i.val]!
    let ls := levels p t t.depth leaves
    let top ← ls.getLast?
    roots := roots.push (← top[0]?)
    layers := layers.push ls
    offset := offset + n
  return (roots.toList, ⟨salts, layers.toList⟩)

structure Opening (d : Nat) where
  salts : List Salt
  siblings : List (Bytes d)
deriving Inhabited

private def queriesOK (qs : List Nat) (n : Nat) : Bool :=
  qs.Pairwise (· < ·) && qs.all (· < n)

private def localQs (qs : List Nat) (offset n : Nat) :=
  (qs.filter fun q => offset ≤ q && q < offset + n).map (· - offset)

/-- Each pair of active siblings contributes one parent. Only missing siblings
are transmitted, in ascending slot order at each level. -/
private def parents (qs : List Nat) := (qs.map (· / 2)).eraseReps

def openRows (p : Profile r d) (st : State d) (qs : List Nat) : Option (Opening d) := do
  guard (queriesOK qs (capacity p.trees) && st.layers.length == p.trees.length)
  let mut siblings := #[]
  let mut offset := 0
  for (t, ls) in p.trees.zip st.layers do
    let mut active := localQs qs offset (2^t.depth)
    for layer in ls.take t.depth do
      for i in active do
        let sib := i ^^^ 1
        unless active.contains sib do siblings := siblings.push (← layer[sib]?)
      active := parents active
    offset := offset + 2^t.depth
  return ⟨← qs.mapM (fun i => st.salts[i]?), siblings.toList⟩

private def reconstruct (p : Profile r d) (t : TreeSpec) (qs : List Nat)
    (leaves : List (Bytes d)) (siblings : List (Bytes d)) :
    Option (Bytes d × List (Bytes d)) := do
  let mut active := qs.zip leaves
  let mut rest := siblings
  for level in (List.range t.depth).reverse do
    let mut next := #[]
    for i in parents (active.map Prod.fst) do
      let mut pair := #[]
      for child in [2*i, 2*i+1] do
        match active.lookup child with
        | some h => pair := pair.push h
        | none =>
          let h :: tail := rest | none
          rest := tail
          pair := pair.push h
      next := next.push (i, parent p t level i pair[0]! pair[1]!)
    active := next.toList
  let [(0, root)] := active | none
  return (root, rest)

def check (p : Profile r d) (roots : List (Bytes d)) (qs : List Nat)
    (rows : List (Bytes r)) (proof : Opening d) : Bool := (_root_.Id.run do
  unless 0 < d && valid p.trees && queriesOK qs (capacity p.trees) && roots.length == p.trees.length &&
      qs.length == rows.length && qs.length == proof.salts.length do return false
  let mut offset := 0
  let mut inputs := rows.zip proof.salts
  let mut rest := proof.siblings
  for (t, root) in p.trees.zip roots do
    let localIndices := localQs qs offset (2^t.depth)
    unless localIndices.isEmpty do
      let leaves := (localIndices.zip inputs).map fun (i, row, salt) => leaf p t i row salt
      let some (got, tail) := reconstruct p t localIndices leaves rest | return false
      unless got == root do return false
      rest := tail
      inputs := inputs.drop localIndices.length
    offset := offset + 2^t.depth
  return rest.isEmpty && inputs.isEmpty)

/-- Zook row-oracle payload order. Query indices and all lengths come from the verifier. -/
def openingBytes (rows : List (Bytes r)) (op : Opening d) : List UInt8 :=
  rows.flatMap Vector.toList ++ op.salts.flatMap Vector.toList ++ op.siblings.flatMap Vector.toList

private def readFixed (width : Nat) (input : List UInt8) : Option (Bytes width × List UInt8) := do
  let chunk := (input.take width).toArray
  if h : chunk.size = width then return (⟨chunk, h⟩, input.drop width) else none

private def readMany (width count : Nat) (input : List UInt8) :
    Option (List (Bytes width) × List UInt8) := do
  let mut rest := input
  let mut chunks := #[]
  for _ in [:count] do
    let (x, tail) ← readFixed width rest
    chunks := chunks.push x
    rest := tail
  return (chunks.toList, rest)

/-- Verify exactly one length-delimited opening payload. Reject trailing bytes, including
whole extra digests; no counts, positions, or widths are accepted from the payload. -/
def checkBytes (p : Profile r d) (roots : List (Bytes d)) (qs : List Nat)
    (payload : List UInt8) : Bool := (_root_.Id.run do
  unless valid p.trees && queriesOK qs (capacity p.trees) && d > 0 do return false
  let some (rows, tail) := readMany r qs.length payload | return false
  let some (salts, tail) := readMany 16 qs.length tail | return false
  let some (siblings, []) := readMany d (tail.length / d) tail | return false
  return check p roots qs rows ⟨salts, siblings⟩)

/-- Default public profile for this protocol instance. -/
class Parameters (tag : Type) (r d : outParam Nat) where
  profile : Profile r d

/-- Distinct type for each consuming protocol and row/digest-width combination. -/
inductive Scheme (tag : Type) (r d : Nat) where | mk

private def commitWith (p : Profile r d) (rows : List (Bytes r)) (salts : Array Salt) :
    Option (List (Bytes d)) × Option (State d) :=
  if rows.length != capacity p.trees then (none, none) else
    match commit p rows.toArray salts with
    | some (roots, st) => (some roots, some st)
    | none => (none, none)

private def verifyWith (p : Profile r d) (roots : Option (List (Bytes d))) (qs : List Nat)
    (rows : List (Bytes r)) (op : Option (Opening d)) : Bool :=
  match roots, op with
  | some rs, some proof => check p rs qs rows proof
  | _, _ => false

instance [cfg : Parameters tag r d] : VectorCommitment (Scheme tag r d) where
  Alphabet := Bytes r
  Index := Nat
  UniversalParams := Profile r d
  CommitterKey := Profile r d
  VerifierKey := Profile r d
  Commitment := Option (List (Bytes d))
  CommitmentState := Option (State d)
  Proof := Option (Opening d)
  setup _ _ _ := cfg.profile
  trim p _ _ := (p, p)
  commit p rows := commitWith p rows (Array.replicate rows.length default)
  «open» p _ _ qs _ st := st.bind (fun s => openRows p s qs)
  check := verifyWith

instance [cfg : Parameters tag r d] : HidingVectorCommitment (Scheme tag r d) where
  Randomness p := Vector Salt (capacity p.trees)
  commit_hiding p rows salts := commitWith p rows salts.toArray

end SeparatedForest
