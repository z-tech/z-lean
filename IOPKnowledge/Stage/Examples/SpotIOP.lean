import IOPKnowledge.Stage.SeqSteps
import IOPKnowledge.Stage.ReadAll

/-! # Example: a one-query verifier

The prover sends `f : Fin N → F`; the verifier reads one cell at a random position and compares it
with the statement. `FinalLaw` by `rfl`, one query, completeness through `Steps`, round-by-round
knowledge soundness with extractor `f` at error `1 - 1/N`. -/
open IOPContract IOPKnowledge StageProgram IOPKnowledge.ObservedVerifier

namespace StageExamples.SpotIOP
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (N : ℕ) [NeZero N]

def claim0 : Claim where
  State := Fin N → F
  valid _ := true

def claim1 : Claim where
  State := (Fin N → F) × (Fin N → F)
  valid s := decide (s.1 = s.2)

def claimB : Claim where
  State := Bool
  valid b := b

/-- the prover's oracle, paired with the statement -/
def row0 : Reduction (claim0 F N) (claim1 F N) where
  Msg := Fin N → F
  Rand := Unit
  finite := inferInstance
  advance x f _ := (f, x)
  error := 0
  nonneg := le_rfl
  sound s _ h := by simp [claim0] at h

omit [Field F] [Fintype F] in
theorem spot_sound (s : (Fin N → F) × (Fin N → F)) (h : s.1 ≠ s.2) :
    prob (fun i : Fin N => decide (s.1 i = s.2 i)) ≤ 1 - 1 / (N : ℚ) := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp h
  rw [IOPKnowledge.Conditioning.prob_fiber_eq]
  have hsub : (Finset.univ.filter fun i : Fin N => decide (s.1 i = s.2 i) = true) ⊆ Finset.univ.erase i0 := by
    intro i hi; simp only [Finset.mem_filter, decide_eq_true_eq] at hi
    exact Finset.mem_erase.mpr ⟨fun e => hi0 (e ▸ hi.2), Finset.mem_univ _⟩
  have hc := (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
  have hN : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [Fintype.card_fin, div_le_iff₀ hN]
  have : ((Finset.univ.filter fun i : Fin N => decide (s.1 i = s.2 i) = true).card : ℚ) ≤ (N - 1 : ℕ) := by exact_mod_cast hc
  have h1 : ((N - 1 : ℕ) : ℚ) = N - 1 := by rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))]; simp
  rw [h1] at this
  calc _ ≤ (N : ℚ) - 1 := this
    _ = (1 - 1 / (N : ℚ)) * N := by field_simp

/-- the spot check: one random coordinate -/
def spot : Reduction (claim1 F N) (claimB) where
  Msg := Unit
  Rand := Fin N
  finite := inferInstance
  advance s _ i := decide (s.1 i = s.2 i)
  error := 1 - 1 / (N : ℚ)
  nonneg := by
    have : (1 : ℚ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  sound s _ h := spot_sound F N s (by simpa [claim1] using h)

abbrev proto := Block.seq (.atom (row0 F N)) (.atom (spot F N))

abbrev len : ℕ → ℕ
  | 1 => N
  | _ => 0
abbrev Rnd : ℕ → Type
  | 2 => Fin N
  | _ => Unit

instance instRndFintype : (j : ℕ) → Fintype (Rnd N j)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype Unit)
  | 2 => inferInstanceAs (Fintype (Fin N))
  | _+3 => inferInstanceAs (Fintype Unit)

instance instRndNonempty : (j : ℕ) → Nonempty (Rnd N j)
  | 0 => ⟨()⟩
  | 1 => ⟨()⟩
  | 2 => ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  | _+3 => ⟨()⟩

def layout : (proto F N).Layout (ProofString (fun _ => F) (len N)) (Rnd N) where
  message
    | 0 => fun f => f
    | 1 => fun _ => ()
    | j+2 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  challenge
    | 0 => fun _ => ()
    | 1 => fun i => i
    | j+2 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  uniform j hj := by
    simp only [Block.length] at hj
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩
    | 1, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

/-- **The sublinear final read**: one cell, chosen by the second challenge. -/
def finalRead (x : Fin N → F) (ρ : Seq (Rnd N) (proto F N).length) :
    Expr (Cells (len N) (proto F N).length) F Bool :=
  (Expr.read (⟨0, ρ ⟨1, by simp [Block.length]⟩⟩ : Cells (len N) 2)).map
    fun a => decide (a = x (ρ ⟨1, by simp [Block.length]⟩))

def honest : Block.LocalProver (Fin N → F) (Fin N → F) Unit F (len N) (Rnd N) where
  Memory _ := Fin N → F
  initial _ w _ := w
  prepare j m := (match j with
    | 0 => m
    | _+1 => fun k => k.elim0, fun _ => m)

noncomputable abbrev author := (honest F N).author (fun x => x) (layout F N) (finalRead F N)

omit [Field F] [Fintype F] in
theorem finalLaw : (author F N).FinalLaw := fun _ _ _ => rfl

omit [Fintype F] in
/-- at most one query per round (one in total: round 2 reads nothing) -/
theorem queries : (author F N).toIOP.QueryComplexity (fun _ _ => 1) :=
  (author F N).queries _ fun _x _ρ j =>
    (Finset.card_le_card_of_injOn (fun p => (⟨j, p⟩ : Cells (len N) (proto F N).length))
      (fun _p hp => (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
      (fun _a _ _b _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)).trans_eq (Finset.card_singleton _)

omit [Fintype F] in
theorem complete : (author F N).toIOP.Complete (fun x w => w = x) := by
  refine complete_of_steps (honest F N) (proto F N) (layout F N) _ (finalRead F N) _ (finalLaw F N)
    (fun x w j s m => m = w ∧ w = x ∧ (j = 0 → HEq s x) ∧ (j = 1 → HEq s (x, x)) ∧ (j = 2 → HEq s true))
    (fun x w c h => ⟨x, HEq.rfl, rfl, h, fun _ => HEq.rfl, nofun, nofun⟩) (fun x w => ?_) ?_
  · intro j hj s m r ⟨hm, hw, h0, h1, _⟩
    simp only [Block.length] at hj
    match j, hj, s with
    | 0, _, s => obtain rfl := eq_of_heq (h0 rfl); subst hm hw; exact ⟨rfl, rfl, nofun, fun _ => HEq.rfl, nofun⟩
    | 1, _, s => obtain rfl := eq_of_heq (h1 rfl); subst hm hw; exact ⟨rfl, rfl, nofun, nofun, fun _ => heq_of_eq (decide_eq_true rfl)⟩
  · intro x w s m ⟨s', hs, _, _, _, _, h2⟩
    obtain rfl := eq_of_heq hs; obtain rfl := eq_of_heq (h2 rfl); rfl

noncomputable def knowledge :=
  (author F N).knowledge (fun x w => w = x) (fun _ m => m) (by simp [Block.length]) (finalLaw F N)
    (fun x m h => by
      have : (claim1 F N).valid ((row0 F N).advance x m ()) = false := by simp [claim1, row0, h]
      exact IOPKnowledge.Conditioning.prob_le_of_false (fun _ => this) le_rfl)
end StageExamples.SpotIOP
