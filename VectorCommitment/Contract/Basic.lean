import VectorCommitment.Src.Trait

/-! Public instances, batch openings, completeness and conflicting accepted claims. -/
namespace VCContract

open VectorCommitment

structure Instance (V : Type) [VectorCommitment V] where
  ck : CommitterKey V
  vk : VerifierKey V
  length : Nat
  index : Fin length → Index V
  index_injective : Function.Injective index

/-- Canonical batch of positions: in range by type, strictly increasing by proof. -/
abbrev Batch (n : Nat) := {qs : List (Fin n) // qs.Pairwise (· < ·)}

variable {V : Type} [VectorCommitment V]

abbrev Message (I : Instance V) := Vector (Alphabet V) I.length

def indices (I : Instance V) (qs : Batch I.length) := qs.val.map I.index

def values {n : Nat} {α : Type} (msg : Vector α n) (qs : Batch n) := qs.val.map msg.get

def honestCheck (I : Instance V) (msg : Message I) (qs : Batch I.length)
    (cm : Commitment V) (st : CommitmentState V) : Bool :=
  let is := indices I qs
  let vs := values msg qs
  check I.vk cm is vs («open» I.ck msg.toList cm is vs st)

/-- One claimed opening; the proof can authenticate several positions. -/
structure Claim (I : Instance V) where
  qs : Batch I.length
  answers : Vector (Alphabet V) qs.val.length
  proof : Proof V

def Claim.disagrees {I : Instance V} (a b : Claim I) : Prop :=
  ∃ i x y, (i, x) ∈ a.qs.val.zip a.answers.toList ∧
    (i, y) ∈ b.qs.val.zip b.answers.toList ∧ x ≠ y

structure Break (I : Instance V) where
  cm : Commitment V
  first : Claim I
  second : Claim I

/-- A winning break against the pure checker. Its batches share a commitment
and can query different sets of positions. -/
def Break.AcceptedAt {I : Instance V} (b : Break I) (vk : VerifierKey V) : Prop :=
  check vk b.cm (indices I b.first.qs) b.first.answers.toList b.first.proof = true ∧
  check vk b.cm (indices I b.second.qs) b.second.answers.toList b.second.proof = true ∧
  b.first.disagrees b.second

end VCContract
