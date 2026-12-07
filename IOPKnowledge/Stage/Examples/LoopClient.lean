import IOPKnowledge.Stage.ForEach
import IOPKnowledge.Stage.Examples.HalvingFold

/-! # Example: completeness through `steps_loop`

A loop of halving folds whose claim changes every row (`claim (2^(n0-i))`). Completeness of the
composed protocol from one row invariant, one row step and two link facts; no cursor casts in the
client. -/
open IOPContract StageProgram IOPKnowledge.ObservedVerifier

namespace StageExamples.LoopClient
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (n0 : ℕ)

abbrev claims (i : ℕ) : Claim := HalvingFold.claim F (2^(n0 - i))

theorem halves (i : ℕ) : 2^(n0 - i) ≤ 2 * 2^(n0 - (i+1)) := by
  rcases Nat.lt_or_ge i n0 with h | h
  · rw [show n0 - i = (n0 - (i+1)) + 1 by omega, pow_succ]; omega
  · rw [show n0 - i = 0 by omega, show n0 - (i+1) = 0 by omega]; omega

abbrev row (i : ℕ) : Block (claims F n0 i) (claims F n0 (i+1)) := .atom (HalvingFold.round F (halves n0 i))

abbrev len : ℕ → ℕ := fun _ => 0
abbrev Rnd : ℕ → Type := fun _ => F

def wrow (i o : ℕ) : (row F n0 i).Layout (ProofString (fun _ => F) (fun j => len (o + j))) (fun j => Rnd F (o + j)) where
  message
    | 0 => fun _ => ()
    | j+1 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  challenge
    | 0 => fun r => r
    | j+1 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  uniform j hj := by
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

def honest : Block.LocalProver (Fin (2^n0) → F) Unit Unit F len (Rnd F) where
  Memory _ := Unit
  initial _ _ _ := ()
  prepare _ _ := (fun k => k.elim0, fun _ => ())

abbrev proto := loop (claims F n0) (row F n0) (n0 + 1)
abbrev layout := loopLayout _ _ (claims F n0) (row F n0) (wrow F n0) (n0 + 1)

def Irow (i o : ℕ) (j : ℕ) (s : ((row F n0 i).cursor j).input.State) (_ : ((honest F n0).prep.shift o).Memory j) : Prop :=
  ((row F n0 i).cursor j).input.valid s = true

theorem rowSteps (i o : ℕ) : Steps ((honest F n0).prep.shift o) (row F n0 i) (wrow F n0 i o) (Irow F n0 i o) := by
  intro j hj s m r hv
  match j, hj, s, hv with
  | 0, _, s, hv =>
    have : s.1 = s.2 := of_decide_eq_true hv
    exact decide_eq_true (show HalvingFold.fold F s.1 r = HalvingFold.fold F s.2 r by rw [this])

/-- **Completeness of the loop**, given the final-read law of the chosen final read. -/
theorem complete (fin : (Fin (2^n0) → F) → Seq (Rnd F) (proto F n0).length →
      Expr (Cells len (proto F n0).length) F Bool)
    (law : ((honest F n0).author (fun x => (x, x)) (layout F n0) fin).FinalLaw) :
    ((honest F n0).author (fun x => (x, x)) (layout F n0) fin).toIOP.Complete (fun _ _ => True) :=
  complete_of_steps (honest F n0) (proto F n0) (layout F n0) _ fin _ law
    (fun _ _ => loopI (claims F n0) (row F n0) (honest F n0).prep (fun s _ => s.1 = s.2) (Irow F n0) (n0 + 1))
    (fun x w c _ => atStart_loop _ _ _ _ _ _ _ _ rfl)
    (fun x w => steps_loop _ _ (wrow F n0) _ _ _ (fun s m h => ⟨s, HEq.rfl, decide_eq_true h⟩)
      (fun i o s m ⟨s', hs, hv⟩ => ⟨s, HEq.rfl, by obtain rfl := eq_of_heq hs; exact hv⟩) (rowSteps F n0) _)
    (fun x w s m he => by
      obtain ⟨s', hs, hv⟩ := atEnd_loop _ _ _ _ _ (fun s m h => ⟨s, HEq.rfl, decide_eq_true h⟩)
        (fun i o s m ⟨s', hs, hv⟩ => ⟨s, HEq.rfl, by obtain rfl := eq_of_heq hs; exact hv⟩) n0 s m he
      obtain rfl := eq_of_heq hs; exact hv)

end StageExamples.LoopClient
