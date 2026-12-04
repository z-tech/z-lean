import VectorCommitment.Contract
import VectorCommitment.Src.Merkle.Separator

/-! The based construction in the Merkle Commitment Draft (pp. 3–5) in terms of a
direct vector commitment. The direct instance owns the public floorplan, placement,
and proof ordering. A based opening authenticates the derived leaf digests under
that same instance after disclosing the selected message symbols and their salts. -/
namespace MerkleDraft.Based

open VCContract VectorCommitment

variable {D Row Enc Salt : Type} [VectorCommitment D]

/-- The single leaf component at the bottom of a well-formed floorplan. This
instantiation uses the 75-byte separator. Row and salt alphabets remain generic. -/
structure Leaves (I : Instance D) (Row Enc Salt : Type) where
  pid : MerkleDraft.Id
  sid : MerkleDraft.Id
  depth : Fin (2 ^ 16)
  length_positive : 0 < I.length
  length_encodable : I.length < 2 ^ 64
  adapt : Row → Enc
  adapt_injective : Function.Injective adapt
  hash : List UInt8 → Enc → Salt → Alphabet D

variable {I : Instance D} (L : Leaves I Row Enc Salt)

def digest (i : Fin I.length) (row : Row) (salt : Salt) : Alphabet D :=
  L.hash (MerkleDraft.separator L.pid L.sid L.depth.val (i.val + 1) 1) (L.adapt row) salt

def leaves (msg : Vector Row I.length) (salts : Vector Salt I.length) : Message I :=
  Vector.ofFn fun i => digest L i msg[i] salts[i]

/-- The prover retains the salts, leaf digest row, and direct decommitment state.
The caller supplies the message again when opening. -/
def commit (msg : Vector Row I.length) (salts : Vector Salt I.length) :
    Commitment D × (Vector Salt I.length × Message I × CommitmentState D) :=
  let ds := leaves L msg salts
  let (root, st) := VectorCommitment.commit I.ck ds.toList
  (root, salts, ds, st)

/-- Indices here are the public positions attached to the opened preimages. The
wire format can omit them when the verifier already knows the batch. -/
structure Opening (I : Instance D) (Row Salt : Type) where
  disclosed : List (Fin I.length × Row × Salt)
  authentication : Proof D

def openBatch (msg : Vector Row I.length) (qs : Batch I.length) (root : Commitment D)
    (st : Vector Salt I.length × Message I × CommitmentState D) : Opening I Row Salt :=
  let ds := st.2.1
  ⟨qs.val.map (fun i => (i, msg[i], st.1[i])),
   VectorCommitment.«open» I.ck ds.toList root (indices I qs) (values ds qs) st.2.2⟩

def verify (root : Commitment D) (qs : Batch I.length) (op : Opening I Row Salt) : Bool :=
  op.disclosed.map Prod.fst == qs.val &&
    VectorCommitment.check I.vk root (indices I qs)
      (op.disclosed.map fun (i, row, salt) => digest L i row salt) op.authentication

/-- Honest-opening correctness of the draft's based wrapper follows from the
direct scheme's correctness, for every row vector, salt vector, and legal batch. -/
theorem complete_of_direct (h : Complete I) (msg : Vector Row I.length)
    (salts : Vector Salt I.length) (qs : Batch I.length) :
    let (root, st) := commit L msg salts
    verify L root qs (openBatch msg qs root st) = true := by
  have projection : (leaves L msg salts).get = fun i => digest L i msg[i] salts[i] := by
    funext i
    simp [leaves, Vector.get, Fin.cast]
  have ok := h (leaves L msg salts) qs
  cases hc : VectorCommitment.commit I.ck (leaves L msg salts).toList with
  | mk root st =>
    simp only [commit, hc]
    simpa [verify, openBatch, List.map_map, Function.comp_def, honestCheck, values, projection, hc] using ok

end MerkleDraft.Based
