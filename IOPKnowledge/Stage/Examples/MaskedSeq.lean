import IOPKnowledge.Stage.HVZK
import IOPKnowledge.Stage.AnswerSplit
import IOPKnowledge.Stage.AnswerLocal
import IOPKnowledge.Stage.SeqCursor

/-! # Example: HVZK of a composite block

`seq (atom row) (atom row)`: each phase opens `w_k + c_k` with its own coins `c_k`. HVZK with error 0
through `Authoring.hvzk`, the answer law composed from the two per-phase one-time-pad laws by
`AnswerSplit.prob_table_law`, the factorization from `AnswerLocal`. -/
open IOPContract IOPKnowledge StageProgram IOPKnowledge.ObservedVerifier

namespace StageExamples.MaskedSeq
variable (F : Type) [Field F] [Fintype F] (N : ℕ)

def claimT : Claim where
  State := Unit
  valid _ := true

def row : Reduction claimT claimT where
  Msg := Fin N → F
  Rand := Unit
  finite := inferInstance
  advance _ _ _ := ()
  error := 0
  nonneg := le_rfl
  sound _ _ h := by simp [claimT] at h

abbrev proto : Block claimT claimT := .seq (.atom (row F N)) (.atom (row F N))

abbrev len : ℕ → ℕ
  | 1 => N
  | 2 => N
  | _ => 0

def layout : (proto F N).Layout (ProofString (fun _ => F) (len N)) (fun _ => Unit) where
  message
    | 0 => fun m => m
    | 1 => fun m => m
    | j+2 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  challenge
    | 0 => fun r => r
    | 1 => fun r => r
    | j+2 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  uniform j hj := by
    simp only [Block.length] at hj
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | 1, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

abbrev W := (Fin N → F) × (Fin N → F)

def finalRead : Expr (Cells (len N) 2) F Bool :=
  ((Expr.gather fun i : Fin N => Expr.read (⟨0, i⟩ : Cells (len N) 2)).pair
    (Expr.gather fun i : Fin N => Expr.read (⟨1, i⟩ : Cells (len N) 2))).map fun _ => true

def author : (proto F N).Authoring (Stmt := Unit) (Wit := W F N) (Coins := W F N)
    (F := F) (len := len N) (Rand := fun _ => Unit) where
  start _ := ()
  layout := layout F N
  prover _ w c i _ := match i with
    | 0 => w.1 + c.1
    | 1 => w.2 + c.2
    | _+2 => fun k => k.elim0
  finalRead _ _ := finalRead F N

/-- the proof strings carrying the two opened words -/
def pf (v : W F N) : WordSeq F (len N) 2 := fun j => match j with
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2

/-- the answers as a function of the two opened words -/
def answers (ρ : Seq (fun _ => Unit) 2) (v : W F N) : QueryAnswers (fun _ => F) (len N) (1 + 1) :=
  (((author F N).toIOP.verifier () ρ).run (pf F N v)).2

omit [Fintype F] in
theorem indep₁ (ρ) (a b b' : Fin N → F) :
    (AnswerSplit.split 1 1 (answers F N ρ (a, b))).1 =
      (AnswerSplit.split 1 1 (answers F N ρ (a, b'))).1 :=
  AnswerLocal.split_fst_local (m := 1) (n := 1) _ _ _ fun i => match i with | ⟨0, _⟩ => rfl

omit [Fintype F] in
theorem indep₂ (ρ) (a a' b : Fin N → F) :
    (AnswerSplit.split 1 1 (answers F N ρ (a, b))).2 =
      (AnswerSplit.split 1 1 (answers F N ρ (a', b))).2 :=
  AnswerLocal.split_snd_local (m := 1) (n := 1) _ _ _ fun i => match i with | ⟨0, _⟩ => rfl

omit [Fintype F] in
theorem decompose (ρ) (a b : Fin N → F) :
    answers F N ρ (a, b) = AnswerSplit.join 1 1 ((AnswerSplit.split 1 1 (answers F N ρ (a, 0))).1,
      (AnswerSplit.split 1 1 (answers F N ρ (0, b))).2) := by
  rw [← indep₁ F N ρ a b 0, ← indep₂ F N ρ a 0 b]
  exact (AnswerSplit.join_split 1 1 _).symm

/-- **HVZK of the composite block** from the two per-phase laws. -/
theorem zk : (author F N).toIOP.ZeroKnowledge (fun _ _ => True) (fun _ => 0) :=
  (author F N).hvzk (Y := W F N) _ (fun _ ρ y => answers F N ρ y)
    (fun x w _ ρ ev => by
      have h := AnswerSplit.prob_table_law
        (fun c₁ => (AnswerSplit.split 1 1 (answers F N ρ (w.1 + c₁, 0))).1)
        (fun y₁ => (AnswerSplit.split 1 1 (answers F N ρ (y₁, 0))).1)
        (fun c₂ => (AnswerSplit.split 1 1 (answers F N ρ (0, w.2 + c₂))).2)
        (fun y₂ => (AnswerSplit.split 1 1 (answers F N ρ (0, y₂))).2)
        (fun ev => Conditioning.prob_comp_equiv (Equiv.addLeft w.1)
          (fun y₁ => ev (AnswerSplit.split 1 1 (answers F N ρ (y₁, 0))).1))
        (fun ev => Conditioning.prob_comp_equiv (Equiv.addLeft w.2)
          (fun y₂ => ev (AnswerSplit.split 1 1 (answers F N ρ (0, y₂))).2)) ev
      refine Eq.trans ?_ (h.trans ?_)
      · congr 1; funext c
        have e : (((author F N).toIOP.verifier x ρ).run ((author F N).toIOP.honest x w c ρ)).2 =
            answers F N ρ (w.1 + c.1, w.2 + c.2) := by
          unfold answers; congr 2; funext j
          match j with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        exact congrArg ev (e.trans (decompose F N ρ _ _))
      · congr 1; funext y; exact congrArg ev (decompose F N ρ y.1 y.2).symm)

end StageExamples.MaskedSeq
