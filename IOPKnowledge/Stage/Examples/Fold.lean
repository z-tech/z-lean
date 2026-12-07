import IOPKnowledge.Stage.Honest
import IOPKnowledge.Stage.Examples.FoldClient

/-! # Example: the fold test as an IOP

Round 1 sends the oracle `f`; then two fold rounds. Relation `R x w := w = x`. Knowledge soundness
with the named first-message extractor. -/

open IOPContract IOPKnowledge StageProgram IOPKnowledge.ObservedVerifier

namespace StageExamples.Fold
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (N : ℕ)

-- ### client: claims, first row, block
def claim0 : Claim where
  State := Fin N → F
  valid _ := true

def row0 : Reduction (claim0 F N) (FoldClient.claim F N) where
  Msg := Fin N → F
  Rand := F
  finite := inferInstance
  advance g f r := (FoldClient.fold F N f r, FoldClient.fold F N g r)
  error := 1 / Fintype.card F
  nonneg := by positivity
  sound s _ h := by simp [claim0] at h

def proto : Block (claim0 F N) (FoldClient.claim F N) :=
  .seq (.atom (row0 F N)) ((Block.atom (FoldClient.round F N)).repeatBlock 2)

theorem proto_length : (proto F N).length = 3 := rfl

-- ### client: physical layout
def len : ℕ → ℕ
  | 1 => N
  | _ => 0

abbrev Rnd : ℕ → Type := fun _ => F

-- ### glue that a library should supply: cursors past the end
theorem drop_done {B : Claim} (j : ℕ) : (Cursor.mk B (.done B)).drop j = ⟨B, .done B⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Cursor.drop, ih]; rfl

theorem drop_add {B : Claim} (c : Cursor B) (j k : ℕ) : c.drop (j + k) = (c.drop k).drop j := by
  induction j with
  | zero => simp [Cursor.drop]
  | succ j ih => rw [Nat.succ_add, Cursor.drop, ih]; rfl

theorem cursor_past (j : ℕ) : (proto F N).cursor (j+3) = ⟨_, .done (FoldClient.claim F N)⟩ := by
  rw [Block.cursor, drop_add]; exact drop_done j

theorem msg_past (j : ℕ) : ((proto F N).cursor (j+3)).head.Msg = Unit := by
  rw [cursor_past]; rfl

theorem rand_past (j : ℕ) : ((proto F N).cursor (j+3)).head.Rand = Unit := by
  rw [cursor_past]; rfl

-- ### client: the layout record
def layout : (proto F N).Layout (ProofString (fun _ => F) (len N)) (Rnd F) where
  message
    | 0 => fun m => m
    | 1 => fun _ => ()
    | 2 => fun _ => ()
    | j+3 => fun _ => cast (msg_past F N j).symm ()
  challenge
    | 0 => fun r => r
    | 1 => fun r => r
    | 2 => fun r => r
    | j+3 => fun _ => cast (rand_past F N j).symm ()
  uniform j hj := by
    rw [proto_length] at hj
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | 1, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | 2, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

-- ### client: the final read expression (reads all of `f`, folds three times)
def fold3 (v : Fin N → F) (ρ : Seq (Rnd F) 3) : Fin N → F :=
  FoldClient.fold F N (FoldClient.fold F N (FoldClient.fold F N v (ρ 0)) (ρ 1)) (ρ 2)

def finalRead (x : Fin N → F) (ρ : Seq (Rnd F) (proto F N).length) :
    Expr (Cells (len N) (proto F N).length) F Bool :=
  (Expr.gather fun i : Fin N => Expr.read (⟨0, i⟩ : Cells (len N) 3)).map
    fun f => decide (fold3 F N f ρ = fold3 F N x ρ)

-- ### client: honest prover and completeness
def honest : Block.LocalProver (Fin N → F) (Fin N → F) Unit F (len N) (Rnd F) where
  Memory _ := Fin N → F
  initial _ w _ := w
  prepare j m := (match j with
    | 0 => m
    | _+1 => fun k => k.elim0, fun _ => m)

/-- the IOP: the honest local prover authored with the layout and the final read -/
noncomputable abbrev author := (honest F N).author (fun x => x) (layout F N) (finalRead F N)

theorem finalLaw : (author F N).FinalLaw := by
  intro x pf ρ
  rfl

theorem queries : (author F N).toIOP.QueryComplexity (fun k _ => len N k) :=
  (author F N).queries _ fun _ _ _ => (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)

def Inv (x w : Fin N → F) : (j : ℕ) → ((proto F N).cursor j).input.State → (Fin N → F) → Prop
  | 0, s, m => (s : Fin N → F) = x ∧ m = w ∧ w = x
  | j+1, s, m => ((proto F N).cursor (j+1)).input.valid s = true ∧ m = w

theorem complete : (author F N).toIOP.Complete (fun x w => w = x) := by
  refine (honest F N).complete (start := fun x => x) (wire := layout F N) (finalRead := finalRead F N)
    (R := fun x w => w = x) (law := ?law) (Inv := Inv F N) ?_ ?_ ?_
  case law => exact finalLaw F N
  · intro x w c h; exact ⟨rfl, rfl, h⟩
  · intro x w j hj s m r hi
    rw [proto_length] at hj
    match j, hj, s, hi with
    | 0, _, s, ⟨hs, hm, hw⟩ =>
      refine ⟨?_, hm⟩
      subst hs hm hw
      exact decide_eq_true rfl
    | 1, _, s, ⟨hv, hm⟩ =>
      refine ⟨?_, hm⟩
      have : s.1 = s.2 := of_decide_eq_true hv
      exact decide_eq_true (show FoldClient.fold F N s.1 r = FoldClient.fold F N s.2 r by rw [this])
    | 2, _, s, ⟨hv, hm⟩ =>
      refine ⟨?_, hm⟩
      have : s.1 = s.2 := of_decide_eq_true hv
      exact decide_eq_true (show FoldClient.fold F N s.1 r = FoldClient.fold F N s.2 r by rw [this])
  · intro x w s m hi; exact hi.1

-- ### the public theorem
noncomputable def knowledge :=
  (author F N).knowledge (fun x w => w = x) (fun _ m => m) (by rw [proto_length]; omega)
    (finalLaw F N) (fun x m h => FoldClient.round_sound F N (m, x) h)

end StageExamples.Fold
