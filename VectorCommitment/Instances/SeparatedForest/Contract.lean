import VectorCommitment.Instances.SeparatedForest.Forest
import VectorCommitment.Contract

namespace SeparatedForest
namespace Contract

/-- A public scheme instance fixes its ordered trees, row width, and digest width.
The executable scheme checks these public conditions again when committing or verifying. -/
structure Layout (r d : Nat) where
  profile : Profile r d
  digest_nonzero : 0 < d
  trees_valid : valid profile.trees = true

variable {tag : Type} {r d : Nat} [Parameters tag r d]

/-- The same public profile supplies both keys. Positions number rows across all
trees in public order; the public layout fixes the message length. -/
def instanceFor (layout : Layout r d) : VCContract.Instance (Scheme tag r d) where
  ck := layout.profile
  vk := layout.profile
  length := capacity layout.profile.trees
  index i := i.val
  index_injective := fun _ _ h => Fin.ext h

/-- A batch of finite positions in increasing order always passes the executable
forest guard, including the empty batch. -/
theorem queriesOK_fin {n : Nat} (qs : List (Fin n)) (h : qs.Pairwise (· < ·)) :
    queriesOK (qs.map Fin.val) n = true := by
  simp only [queriesOK, Bool.and_eq_true, decide_eq_true_eq, List.pairwise_map, List.all_eq_true]
  refine ⟨h, ?_⟩
  intro j hj
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
  exact x.isLt

/-- The PDF's based commit specialized to sorted row ranges of one public forest.
The roots and retained prover state agree with the generic randomized operation. -/
theorem commit_hiding_eq_some (p : Profile r d) (rows : List (Bytes r))
    (salts : Vector Salt (capacity p.trees)) (hsize : rows.length = capacity p.trees)
    (roots : List (Bytes d)) (st : State d)
    (hc : commit p rows.toArray salts.toArray = some (roots, st)) :
    HidingVectorCommitment.commit_hiding (V := Scheme tag r d) p rows salts =
      (some roots, some st) := by
  change commitWith p rows salts.toArray = _
  simp [commitWith, hsize, hc]

/-- The implementation retains the encoded rows' authentication data in its state. -/
theorem open_eq_openRows (p : Profile r d) (rows : List (Bytes r)) (roots : List (Bytes d))
    (qs : List Nat) (values : List (Bytes r)) (st : State d) :
    VectorCommitment.«open» (V := Scheme tag r d) p rows (some roots) qs values (some st) =
      openRows p st qs := rfl

/-- Equality with the typed verifier for every batch, including rejected ones. -/
theorem check_eq_check (p : Profile r d) (roots : List (Bytes d)) (qs : List Nat)
    (values : List (Bytes r)) (op : Opening d) :
    VectorCommitment.check (V := Scheme tag r d) p (some roots) qs values (some op) =
      check p roots qs values op := rfl

theorem check_rejects_bad_queries (p : Profile r d) (roots : List (Bytes d)) (qs : List Nat)
    (values : List (Bytes r)) (op : Opening d) (h : queriesOK qs (capacity p.trees) = false) :
    check p roots qs values op = false := by
  simp [check, h]

theorem contract_indices_valid (layout : Layout r d)
    (qs : VCContract.Batch (capacity layout.profile.trees)) :
    queriesOK (VCContract.indices (instanceFor (tag := tag) layout) qs)
        (capacity layout.profile.trees) = true :=
  queriesOK_fin qs.val qs.property

/-- The based binary forest's concrete completeness statement. Each successful
operation supplies the next operation's inputs. A commit or opening failure
makes the statement false even for an empty batch. -/
def HonestBatches (p : Profile r d) : Prop :=
  ∀ (msg : Vector (Bytes r) (capacity p.trees)) (qs : VCContract.Batch (capacity p.trees))
    (salts : Vector Salt (capacity p.trees)),
    (do
      let (roots, st) ← commit p msg.toArray salts.toArray
      let op ← openRows p st (qs.val.map Fin.val)
      return check p roots (qs.val.map Fin.val) (VCContract.values msg qs) op).getD false = true

theorem hidingComplete_iff (layout : Layout r d) :
    VCContract.HidingComplete (instanceFor (tag := tag) layout) ↔ HonestBatches layout.profile := by
  let p := layout.profile
  have step (msg : Vector (Bytes r) (capacity p.trees)) (qs : VCContract.Batch (capacity p.trees))
      (salts : Vector Salt (capacity p.trees)) :
      (let (cm, st) := HidingVectorCommitment.commit_hiding (V := Scheme tag r d) p msg.toList salts
       VCContract.honestCheck (instanceFor (tag := tag) layout) msg qs cm st = true) ↔
        (do
          let (roots, st) ← commit p msg.toArray salts.toArray
          let op ← openRows p st (qs.val.map Fin.val)
          return check p roots (qs.val.map Fin.val) (VCContract.values msg qs) op).getD false = true := by
    change (match commitWith p msg.toList salts.toArray with
      | (cm, st) => VCContract.honestCheck (instanceFor (tag := tag) layout) msg qs cm st = true) ↔ _
    have pack : commitWith p msg.toList salts.toArray =
        (match commit p msg.toArray salts.toArray with
          | some (roots, st) => (some roots, some st)
          | none => (none, none)) := by
      simp [commitWith, Vector.toList]
      cases commit p msg.toArray salts.toArray <;> rfl
    rw [pack]
    cases hc : commit p msg.toArray salts.toArray with
    | none => rfl
    | some result =>
      obtain ⟨roots, st⟩ := result
      let positions := qs.val.map Fin.val
      let vs := qs.val.map msg.get
      change VectorCommitment.check (V := Scheme tag r d) p (some roots) positions vs
          (openRows p st positions) = true ↔
        ((openRows p st positions).bind (fun op => some (check p roots positions vs op))).getD false = true
      cases openRows p st positions <;> rfl
  constructor
  · intro h msg qs salts
    exact (step msg qs salts).mp (h msg qs salts)
  · intro h msg qs salts
    exact (step msg qs salts).mpr (h msg qs salts)

end Contract
end SeparatedForest
