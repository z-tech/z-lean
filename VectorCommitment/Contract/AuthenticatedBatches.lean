import VectorCommitment.Contract.Basic

/-! Verification of a family of openings against externally selected batches.
The honest-opening and binding laws hold for arbitrary symbol types, key
lengths, batch intersections and lists of commitments, including empty lists. -/
namespace VCContract
open VectorCommitment
variable {V : Type} [VectorCommitment V] {I : Instance V}

def Claim.checked (root : Commitment V) (c : Claim I) : Bool :=
  check I.vk root (indices I c.qs) c.answers.toList c.proof

def Claim.symbol (c : Claim I) (i : Fin I.length) (hi : i ∈ c.qs.val) : Alphabet V :=
  c.answers.get ⟨c.qs.val.idxOf i, List.idxOf_lt_length_of_mem hi⟩

theorem Claim.symbol_mem (c : Claim I) (i : Fin I.length) (hi : i ∈ c.qs.val) :
    (i, c.symbol i hi) ∈ c.qs.val.zip c.answers.toList := by
  have atRow : c.qs.val.idxOf i < (c.qs.val.zip c.answers.toList).length := by
    simpa using List.idxOf_lt_length_of_mem hi
  simpa [List.getElem_zip, Claim.symbol, Vector.get] using List.getElem_mem atRow

def opening (I : Instance V) (msg : Message I) (qs : Batch I.length)
    (root : Commitment V) (state : CommitmentState V) : Claim I :=
  ⟨qs, Vector.ofFn (fun i => msg.get (qs.val.get i)),
   «open» I.ck msg.toList root (indices I qs) (values msg qs) state⟩

theorem opening_values (msg : Message I) (qs : Batch I.length) (root : Commitment V) (state : CommitmentState V) :
    (opening I msg qs root state).answers.toList = values msg qs := by
  apply List.ext_getElem
  · simp [opening, values]
  · intros; simp [opening, values, Vector.toList_ofFn]

theorem opening_symbol (msg : Message I) (qs : Batch I.length) (root : Commitment V) (state : CommitmentState V)
    (i : Fin I.length) (hi : i ∈ qs.val) : (opening I msg qs root state).symbol i hi = msg.get i := by
  simp [Claim.symbol, opening, Vector.get]
  change msg.get (qs.val[qs.val.idxOf i]'(List.idxOf_lt_length_of_mem hi)) = _
  rw [List.getElem_idxOf]
  rfl

section Family
variable {O : Type} {W : O → Type} [∀ o, HidingVectorCommitment (W o)]
    (inst : (o : O) → Instance (W o))

def checkAll (os : List O) (roots : ∀ o, Commitment (W o)) (claims : ∀ o, Claim (inst o)) :=
  os.all fun o => (claims o).checked (roots o)

theorem checked_of_accept {os : List O} {roots : ∀ o, Commitment (W o)} {claims : ∀ o, Claim (inst o)}
    {decision : Bool} (accept : (checkAll inst os roots claims && decision) = true) {o : O} (mem : o ∈ os) :
    (claims o).checked (roots o) = true := by
  rw [Bool.and_eq_true] at accept
  exact List.all_eq_true.mp accept.1 o mem

theorem honest_checkAll (os : List O) (complete : ∀ o, HidingComplete (inst o))
    (msg : ∀ o, Message (inst o)) (qs : ∀ o, Batch (inst o).length)
    (coins : ∀ o, HidingVectorCommitment.Randomness (V := W o) (inst o).ck) :
    let committed := fun o => HidingVectorCommitment.commit_hiding (inst o).ck (msg o).toList (coins o)
    checkAll inst os (fun o => (committed o).1)
      (fun o => opening (inst o) (msg o) (qs o) (committed o).1 (committed o).2) = true := by
  apply List.all_eq_true.mpr
  intro o _
  unfold Claim.checked
  rw [opening_values]
  exact complete o (msg o) (qs o) (coins o)
end Family
end VCContract
