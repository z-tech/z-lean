import VectorCommitment.Instances.DraftBased

/-! The PDF's based construction as a vector commitment. Public positions and
answers enter through the checker arguments. The proof transmits only the salts
and the direct authentication proof. -/
namespace MerkleDraft.Based
open VCContract VectorCommitment

variable {D Row Enc Salt : Type} [VectorCommitment D] {I : Instance D}

/-- The public leaf parameters and a fixed salt identify the based scheme. The
deterministic operation still hashes each adapted leaf with that fixed salt. -/
inductive Scheme (L : Leaves I Row Enc Salt) (fixed : Salt) where | mk

private def asMessage (n : Nat) (xs : List Row) : Option (Vector Row n) :=
  if h : xs.length = n then some ⟨xs.toArray, by simpa using h⟩ else none

private theorem asMessage_toList (xs : Vector Row n) : asMessage n xs.toList = some xs := by
  simp [asMessage, Vector.toList]

private def asBatch {n : Nat} (qs : List (Fin n)) : Option (Batch n) :=
  if h : qs.Pairwise (· < ·) then some ⟨qs, h⟩ else none

private theorem asBatch_val (qs : Batch n) : asBatch qs.val = some qs := by
  simp [asBatch, qs.property]

private abbrev St (I : Instance D) (Salt : Type) := Vector Salt I.length × Message I × CommitmentState D

private def listCommit (L : Leaves I Row Enc Salt) (msg : List Row) (salts : Vector Salt I.length) :
    Option (Commitment D) × Option (St I Salt) :=
  match asMessage I.length msg with
  | none => (none, none)
  | some xs =>
    let (rt, st) := commit L xs salts
    (some rt, some st)

private def listOpen (_L : Leaves I Row Enc Salt) (msg : List Row) (root : Option (Commitment D))
    (indices : List (Fin I.length)) (st : Option (St I Salt)) : Option (List Salt × Proof D) := do
  let xs ← asMessage I.length msg
  let qs ← asBatch indices
  let rt ← root
  let state ← st
  let op := openBatch xs qs rt state
  return (op.disclosed.map (fun pos => pos.2.2), op.authentication)

private def listCheck (L : Leaves I Row Enc Salt) (root : Option (Commitment D))
    (indices : List (Fin I.length)) (vals : List Row) (proof : Option (List Salt × Proof D)) : Bool :=
  match root, asBatch indices, proof with
  | some rt, some qs, some (salts, auth) =>
    vals.length == indices.length && salts.length == indices.length &&
      verify L rt qs ⟨indices.zip (vals.zip salts), auth⟩
  | _, _, _ => false

/-- Each role receives its own direct key and the salted leaf hash. The public
layout, position numbering and adapter stay fixed in the scheme type. -/
structure Key (K Enc Salt Out : Type) where
  direct : K
  hash : List UInt8 → Enc → Salt → Out

private def Leaves.withKeys (L : Leaves I Row Enc Salt) (ck : CommitterKey D) (vk : VerifierKey D)
    (hash : List UInt8 → Enc → Salt → Alphabet D) :
    Leaves {I with ck := ck, vk := vk} Row Enc Salt where
  pid := L.pid
  sid := L.sid
  depth := L.depth
  length_positive := L.length_positive
  length_encodable := L.length_encodable
  adapt := L.adapt
  adapt_injective := L.adapt_injective
  hash := hash

abbrev CK (D Enc Salt : Type) [VectorCommitment D] := Key (CommitterKey D) Enc Salt (Alphabet D)
abbrev VK (D Enc Salt : Type) [VectorCommitment D] := Key (VerifierKey D) Enc Salt (Alphabet D)

instance {L : Leaves I Row Enc Salt} {fixed : Salt} : VectorCommitment (Scheme L fixed) where
  Alphabet := Row
  Index := Fin I.length
  UniversalParams := CK D Enc Salt × VK D Enc Salt
  CommitterKey := CK D Enc Salt
  VerifierKey := VK D Enc Salt
  Commitment := Option (Commitment D)
  CommitmentState := Option (St I Salt)
  Proof := Option (List Salt × Proof D)
  setup _ _ _ := (⟨I.ck, L.hash⟩, ⟨I.vk, L.hash⟩)
  trim pp _ _ := pp
  commit k msg := listCommit (I := {I with ck := k.direct}) (L.withKeys k.direct I.vk k.hash) msg (Vector.replicate I.length fixed)
  «open» k msg root qs _ st := listOpen (I := {I with ck := k.direct}) (L.withKeys k.direct I.vk k.hash) msg root qs st
  check k := listCheck (I := {I with vk := k.direct}) (L.withKeys I.ck k.direct k.hash)

instance {L : Leaves I Row Enc Salt} {fixed : Salt} : HidingVectorCommitment (Scheme L fixed) where
  Randomness _ := Vector Salt I.length
  commit_hiding k := listCommit (I := {I with ck := k.direct}) (L.withKeys k.direct I.vk k.hash)

def instanceFor (L : Leaves I Row Enc Salt) (fixed : Salt) : Instance (Scheme L fixed) where
  ck := ⟨I.ck, L.hash⟩
  vk := ⟨I.vk, L.hash⟩
  length := I.length
  index := id
  index_injective := Function.injective_id

private theorem zip_disclosed (qs : List (Fin n)) (msg : Vector Row n) (salts : Vector Salt n) :
    qs.zip ((qs.map msg.get).zip (qs.map salts.get)) =
      qs.map (fun i => (i, msg[i], salts[i])) := by
  induction qs with
  | nil => rfl
  | cons i qs ih =>
    change _ :: qs.zip ((qs.map msg.get).zip (qs.map salts.get)) =
      _ :: qs.map (fun i => (i, msg[i], salts[i]))
    rw [ih]
    rfl

private theorem honestListCheck (L : Leaves I Row Enc Salt) (hc : Complete I)
    (msg : Vector Row I.length) (qs : Batch I.length) (salts : Vector Salt I.length) :
    let (rt, st) := listCommit L msg.toList salts
    listCheck L rt qs.val (values msg qs) (listOpen L msg.toList rt qs.val st) = true := by
  have hv := complete_of_direct L hc msg salts qs
  cases h : commit L msg salts with
  | mk root st =>
    simp only [h] at hv
    simp only [listCommit, asMessage_toList, h, listOpen, asBatch_val, listCheck,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    simp only [openBatch, List.map_map, Function.comp_def, values, List.length_map,
      beq_self_eq_true, Bool.true_and]
    change verify L root qs ⟨qs.val.zip ((qs.val.map msg.get).zip (qs.val.map st.1.get)), _⟩ = true
    rw [zip_disclosed]
    exact hv

/-- Every complete direct scheme gives a complete based scheme under the hiding
commit operation, for every choice of salts. -/
theorem hidingComplete_of_direct (L : Leaves I Row Enc Salt) (fixed : Salt) (hc : Complete I) :
    HidingComplete (instanceFor L fixed) := by
  intro msg qs salts
  change (match listCommit L msg.toList salts with
    | (rt, st) => listCheck L rt (qs.val.map id) (values msg qs)
        (listOpen L msg.toList rt (qs.val.map id) st) = true)
  simp only [List.map_id_fun]
  exact honestListCheck L hc msg qs salts

/-- Fixing every leaf salt also gives correct deterministic commit/open/check. -/
theorem complete_fixed_of_direct (L : Leaves I Row Enc Salt) (fixed : Salt) (hc : Complete I) :
    Complete (instanceFor L fixed) := by
  intro msg qs
  exact hidingComplete_of_direct L fixed hc msg qs (Vector.replicate I.length fixed)

end MerkleDraft.Based
