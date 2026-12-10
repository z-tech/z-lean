import VectorCommitment.Examples.DraftDirect
import VectorCommitment.Contract.Lemmas

/-! A transparent one-byte direct commitment that achieves zero position-binding
error. The root deliberately reveals the byte at the unique position. -/
namespace DraftDirect.Transparent

open VCContract

/-- The one real child follows the 75-byte separator. The digest repeats that
byte so it is injective on the set of legal messages for this public instance. -/
def profile : Profile :=
  { constantProfile with hash := fun input => Vector.replicate 32 (input[75]?.getD 0) }

abbrev I := instanceFor profile

private theorem accept_implies_byte (cm : Root) (c : Claim I)
    (i : Fin I.length) (x : UInt8)
    (hi : (i, x) ∈ c.qs.val.zip c.answers.toList)
    (h : VectorCommitment.check I.vk cm (indices I c.qs) c.answers.toList c.proof = true) :
    cm[0] = x := by
  obtain ⟨⟨qs, sorted⟩, answers, aux⟩ := c
  cases qs with
  | nil => simp at hi
  | cons j rest =>
    have stop : rest = [] := by
      cases rest with
      | nil => rfl
      | cons k ks =>
        have lt := (List.pairwise_cons.mp sorted).1 k (by simp)
        have heq := @Subsingleton.elim (Fin 1) _ j k
        exact False.elim ((lt_irrefl k) (heq ▸ lt))
    subst rest
    have z : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    have ans : answers.toList = [answers[0]] := by apply List.ext_getElem <;> simp_all
    change (i, x) ∈ [j].zip answers.toList at hi
    rw [ans] at hi
    simp at hi
    change verify profile cm [j.val] answers.toList aux = true at h
    rw [z, ans] at h
    cases aux with
    | cons a more =>
      change false = true at h
      contradiction
    | nil =>
      change @BEq.beq Root _ (Vector.replicate 32 (answers[0] : UInt8)) cm = true at h
      have eq := eq_of_beq h
      rw [← eq]
      simpa using hi.2.symm

private theorem no_break (b : Break I) : ¬ b.AcceptedAt I.vk := by
  rintro ⟨ha, hb, i, x, y, hx, hy, ne⟩
  exact ne ((accept_implies_byte b.cm b.first i x hx ha).symm.trans
    (accept_implies_byte b.cm b.second i y hy hb))

/-- Even an adversary with an oracle cannot produce a conflicting accepted pair
for this transparent commitment. The query bound can be chosen freely. -/
theorem complete_and_binding (σ : OracleSpec) (q : Nat) :
    Complete I ∧ PositionBinding (pureVerifierModel I σ) q 0 :=
  ⟨DraftDirect.complete profile, positionBinding_zero_of_no_break I σ no_break q⟩

end DraftDirect.Transparent
