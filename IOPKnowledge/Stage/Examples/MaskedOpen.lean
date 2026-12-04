import IOPKnowledge.Stage.HVZK
import IOPKnowledge.Stage.Honest
import IOPKnowledge.Stage.RepCursor

/-! # Example: HVZK of a one-time pad

One round: the prover sends `w + c` with uniform coins `c`; the verifier reads every cell. HVZK with
error 0 through `Authoring.hvzk`: the answers are uniform. -/
open IOPContract IOPKnowledge StageProgram IOPKnowledge.ObservedVerifier

namespace StageExamples.MaskedOpen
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

def proto : Block claimT claimT := .atom (row F N)

omit [Field F] [Fintype F] in
theorem cursor_past (j : ℕ) : (proto F N).cursor (j+1) = ⟨_, .done claimT⟩ := by
  rw [Block.cursor, Cursor.drop_add]
  show (Cursor.mk claimT (.done claimT)).drop j = _
  induction j with
  | zero => rfl
  | succ j ih => simp only [Cursor.drop, ih]; rfl

omit [Field F] [Fintype F] in
theorem msg_past (j : ℕ) : ((proto F N).cursor (j+1)).head.Msg = Unit := by rw [cursor_past]; rfl
omit [Field F] [Fintype F] in
theorem rand_past (j : ℕ) : ((proto F N).cursor (j+1)).head.Rand = Unit := by rw [cursor_past]; rfl

def len : ℕ → ℕ
  | 1 => N
  | _ => 0

def layout : (proto F N).Layout (ProofString (fun _ => F) (len N)) (fun _ => Unit) where
  message
    | 0 => fun m => m
    | j+1 => fun _ => cast (msg_past F N j).symm ()
  challenge
    | 0 => fun r => r
    | j+1 => fun _ => cast (rand_past F N j).symm ()
  uniform j hj := by
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

def author : (proto F N).Authoring (Stmt := Unit) (Wit := Fin N → F) (Coins := Fin N → F)
    (F := F) (len := len N) (Rand := fun _ => Unit) where
  start _ := ()
  layout := layout F N
  prover _ w c i _ := match i with
    | 0 => w + c
    | _+1 => fun k => k.elim0
  finalRead _ _ := (Expr.gather fun i : Fin N => Expr.read (⟨0, i⟩ : Cells (len N) 1)).map fun _ => true

/-- the answers as a function of the opened word -/
def answers (ρ : Seq (fun _ => Unit) 1) (v : Fin N → F) : QueryAnswers (fun _ => F) (len N) 1 :=
  (((author F N).toIOP.verifier () ρ).run (fun j => match j with | ⟨0, _⟩ => v)).2

theorem zk : (author F N).toIOP.ZeroKnowledge (fun _ _ => True) (fun _ => 0) :=
  (author F N).hvzk (Y := Fin N → F) _ (fun _ ρ y => answers F N ρ y)
    (fun x w _ ρ ev => by
      have e := Conditioning.prob_comp_equiv (Equiv.addLeft w) (fun y => ev (answers F N ρ y))
      refine Eq.trans ?_ e
      congr 1; funext c
      congr 1; unfold answers; congr 2; funext j
      match j with | ⟨0, _⟩ => rfl)

end StageExamples.MaskedOpen
