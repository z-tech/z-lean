import VectorCommitment.Instances.ArkMc.Deterministic.Binding
import VectorCommitment.Contract.Lemmas

/-! # The ark-mc construction as a vector commitment

The public instance is a configuration and a message length. The contract asks
for completeness on the empty batch too, which ark-mc's verifier rejects; the
adapter accepts the empty batch (with no values) since it claims nothing.
-/
namespace ArkMc

open VCContract VectorCommitment

variable {α : Type} [DecidableEq α]

/-- Public parameters: the configuration and the message length `n`. -/
abbrev Key (α : Type) := Config α × Nat

def checkBatch (k : Key α) (cap : List α) (qs : List Nat) (vs : List α) (pf : List (List α)) : Bool :=
  if qs.isEmpty then vs.isEmpty else verify k.1 cap k.2 qs vs pf

inductive Scheme (α : Type) [DecidableEq α] where | mk

def emptyConfig : Config α := ⟨Vector.replicate 32 0, Vector.replicate 32 0, [], 1, fun _ => []⟩

instance : VectorCommitment (Scheme α) where
  Alphabet := α
  Index := Nat
  UniversalParams := Key α
  CommitterKey := Key α
  VerifierKey := Key α
  Commitment := List α
  CommitmentState := List (List α)
  Proof := List (List α)
  setup _ _ _ := (emptyConfig, 0)
  trim pp _ _ := (pp, pp)
  commit k msg := commit k.1 msg
  «open» k msg _ qs _ _ := openProof k.1 msg qs
  check := checkBatch

def instanceFor (c : Config α) (n : Nat) : Instance (Scheme α) where
  ck := (c, n)
  vk := (c, n)
  length := n
  index := Fin.val
  index_injective := Fin.val_injective

omit [DecidableEq α] in
theorem values_map {n : Nat} (msg : Vector α n) (qs : List (Fin n)) :
    qs.map msg.get = ArkMc.values msg.toList (qs.map Fin.val) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq : msg.toList[q.val]? = some (msg.get q) := by
      simp [Vector.get]
    simp only [List.map_cons, ArkMc.values, List.filterMap_cons, hq] at ih ⊢
    rw [ih]

omit [DecidableEq α] in
theorem mem_zip_val {n : Nat} {qs : List (Fin n)} {as : List α} {i : Fin n} {x : α}
    (h : (i, x) ∈ qs.zip as) : (i.val, x) ∈ (qs.map Fin.val).zip as := by
  rw [List.zip_map_left, List.mem_map]
  exact ⟨(i, x), h, rfl⟩

/-- **Completeness** in the contract's sense, for every valid shape. -/
theorem contract_complete (c : Config α) (n : Nat) (hv : c.valid n = true) :
    Complete (instanceFor c n) := by
  intro msg qs
  change checkBatch (c, n) (ArkMc.commit c msg.toList).1 (qs.val.map Fin.val) (qs.val.map msg.get)
    (openProof c msg.toList (qs.val.map Fin.val)) = true
  have hlen : msg.toList.length = n := Vector.length_toList
  unfold checkBatch
  split_ifs with he
  · simp only [List.isEmpty_iff, List.map_eq_nil_iff] at he
    simp [he]
  · rw [values_map]
    have hne : qs.val.map Fin.val ≠ [] := by simpa using he
    have hs : (qs.val.map Fin.val).Pairwise (· < ·) := by
      rw [List.pairwise_map]; exact qs.property.imp fun h => h
    have hr : ∀ q ∈ qs.val.map Fin.val, q < msg.toList.length := by
      intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      rw [hlen]; exact i.isLt
    have h := ArkMc.complete c msg.toList (qs.val.map Fin.val) (by rw [hlen]; exact hv) hne hs hr
    rw [hlen] at h
    exact h

/-- With collision-free level hashers there is no accepted conflicting pair. -/
theorem no_break (c : Config α) (n : Nat) (hcf : ∀ L ∈ c.levels, ¬ Collides c n L)
    (b : Break (instanceFor c n)) : ¬ b.AcceptedAt (instanceFor c n).vk := by
  rintro ⟨h₁, h₂, i, x, y, hx, hy, hxy⟩
  change checkBatch (c, n) b.cm (b.first.qs.val.map Fin.val) b.first.answers.toList b.first.proof = true at h₁
  change checkBatch (c, n) b.cm (b.second.qs.val.map Fin.val) b.second.answers.toList b.second.proof = true at h₂
  have hx' := mem_zip_val hx
  have hy' := mem_zip_val hy
  have ne₁ : (b.first.qs.val.map Fin.val).isEmpty = false := by
    cases h : b.first.qs.val.map Fin.val with
    | nil => rw [h] at hx'; simp at hx'
    | cons _ _ => rfl
  have ne₂ : (b.second.qs.val.map Fin.val).isEmpty = false := by
    cases h : b.second.qs.val.map Fin.val with
    | nil => rw [h] at hy'; simp at hy'
    | cons _ _ => rfl
  simp only [checkBatch, ne₁, ne₂, Bool.false_eq_true, ite_false] at h₁ h₂
  exact hxy (no_conflict c b.cm n hcf h₁ h₂ hx' hy')

/-- Completeness and position binding, with binding error `0` against any oracle
attacker, when the level hashers are collision-free for this instance's
separators. For a real hash function the hypothesis fails; its binding error
is bounded through `colliding_paths` (see `Security.lean`). -/
theorem complete_and_binding_of_collisionFree (c : Config α) (n : Nat) (hv : c.valid n = true)
    (hcf : ∀ L ∈ c.levels, ¬ Collides c n L) (σ : OracleSpec) (q : Nat) :
    Complete (instanceFor c n) ∧ PositionBinding (pureVerifierModel (instanceFor c n) σ) q 0 :=
  ⟨contract_complete c n hv, positionBinding_zero_of_no_break _ σ (no_break c n hcf) q⟩

end ArkMc
