import IOPKnowledge.Stage.ForEach
import IOPKnowledge.Stage.ReadAll
import IOPKnowledge.Stage.Examples.HalvingFold

/-! # Example: nested level loop

`foreach level i, seq (μ+1 same-size fold rounds) (one halving round)`, with the claim size
`2^(n0-i)` changing per level: nested offsets, composite rows and varying claims. Completeness
with the read-all verifier. This is the shape of Zook's back half, with toy rows. -/
open IOPContract StageProgram IOPKnowledge.ObservedVerifier

namespace StageExamples.LevelLoop
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (n0 μ : ℕ)

abbrev claims (i : ℕ) : Claim := HalvingFold.claim F (2^(n0 - i))

theorem halves (i : ℕ) : 2^(n0 - i) ≤ 2 * 2^(n0 - (i+1)) := by
  rcases Nat.lt_or_ge i n0 with h | h
  · rw [show n0 - i = (n0 - (i+1)) + 1 by omega, pow_succ]; omega
  · rw [show n0 - i = 0 by omega, show n0 - (i+1) = 0 by omega]; omega

/-- same-size fold round of level `i` (Zook's `fold s j`) -/
abbrev foldRow (i : ℕ) : Block (claims F n0 i) (claims F n0 i) := .atom (HalvingFold.round F (by omega))
/-- the switch to the next level (Zook's `switch s`) -/
abbrev switchRow (i : ℕ) : Block (claims F n0 i) (claims F n0 (i+1)) := .atom (HalvingFold.round F (halves n0 i))
abbrev folds (i : ℕ) := loop (fun _ => claims F n0 i) (fun _ => foldRow F n0 i) (μ+1)
/-- one level: μ+1 folds, then the switch -/
abbrev level (i : ℕ) : Block (claims F n0 i) (claims F n0 (i+1)) := .seq (folds F n0 μ i) (switchRow F n0 i)
abbrev proto := loop (claims F n0) (level F n0 μ) (n0+1)

abbrev len : ℕ → ℕ := fun _ => 0
abbrev Rnd : ℕ → Type := fun _ => F

/-- the layout of any one-round fold row, for any (constant) families -/
def atomLayout {M M' : ℕ} (hM : M ≤ 2 * M') :
    (Block.atom (HalvingFold.round F hM)).Layout (ProofString (fun _ => F) (fun _ => 0)) (fun _ => F) where
  message
    | 0 => fun _ => ()
    | j+1 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  challenge
    | 0 => fun r => r
    | j+1 => fun _ => cast (by rw [Block.cursor_ge_length _ (by simp [Block.length])]; rfl) ()
  uniform j hj := by
    match j, hj with
    | 0, _ => exact ⟨Equiv.refl _, fun _ => rfl⟩

abbrev foldsLayout (i : ℕ) := loopLayout (len := len) (Rnd := Rnd F) (fun _ => claims F n0 i)
  (fun _ => foldRow F n0 i) (fun _ _ => atomLayout F (by omega)) (μ+1)

def levelLayout (i : ℕ) : (level F n0 μ i).Layout (ProofString (fun _ => F) len) (Rnd F) :=
  Block.Layout.seq _ _ (foldsLayout F n0 μ i) (atomLayout F (halves n0 i))

def honest : Block.LocalProver (Fin (2^n0) → F) Unit Unit F len (Rnd F) where
  Memory _ := Unit
  initial _ _ _ := ()
  prepare _ _ := (fun k => k.elim0, fun _ => ())

abbrev layout := loopLayout (len := len) (Rnd := Rnd F) (claims F n0) (level F n0 μ)
  (fun i _ => levelLayout F n0 μ i) (n0+1)

-- ### invariants: "the current claim is valid", on every row's own cursors
def V {A B : Claim} (p : Block A B) (G : Prep F len (Rnd F)) (j : ℕ) (s : (p.cursor j).input.State)
    (_ : G.Memory j) : Prop := (p.cursor j).input.valid s = true

theorem atomSteps {M M' : ℕ} (hM : M ≤ 2 * M') (G : Prep F len (Rnd F)) :
    Steps G (Block.atom (HalvingFold.round F hM)) (atomLayout F hM) (V F _ G) := by
  intro j hj s m r hv
  match j, hj, s, m, hv with
  | 0, _, s, m, hv =>
    have : s.1 = s.2 := of_decide_eq_true hv
    exact decide_eq_true (show HalvingFold.fold F s.1 r = HalvingFold.fold F s.2 r by rw [this])

abbrev foldsI (i : ℕ) (G : Prep F len (Rnd F)) :=
  loopI (len := len) (Rnd := Rnd F) (fun _ => claims F n0 i) (fun _ => foldRow F n0 i) G
    (fun s _ => (claims F n0 i).valid s = true) (fun _ o => V F _ (G.shift o)) (μ+1)

abbrev levelI (i : ℕ) (G : Prep F len (Rnd F)) :=
  SeqI G (folds F n0 μ i) (switchRow F n0 i) (foldsI F n0 μ i G) (V F _ (G.shift (folds F n0 μ i).length))

theorem foldsLink0 (i : ℕ) (G : Prep F len (Rnd F)) : ∀ s m, (claims F n0 i).valid s = true →
    AtStart (G.shift 0) (foldRow F n0 i) (V F _ ((G.shift 0))) s m := fun s _m h => ⟨s, HEq.rfl, h⟩

theorem foldsLink (i : ℕ) (G : Prep F len (Rnd F)) : ∀ (_k o : ℕ) s m,
    AtEnd (G.shift o) (foldRow F n0 i) (V F _ (G.shift o)) s m →
    AtStart (G.shift (o + (foldRow F n0 i).length)) (foldRow F n0 i)
      (V F _ (G.shift (o + (foldRow F n0 i).length))) s m :=
  fun _ _ s m ⟨s', hs, hv⟩ => ⟨s, HEq.rfl, by obtain rfl := eq_of_heq hs; exact hv⟩

theorem foldsGlue (i : ℕ) (G : Prep F len (Rnd F)) : ∀ s m, AtEnd G (folds F n0 μ i) (foldsI F n0 μ i G) s m →
    AtStart (G.shift (folds F n0 μ i).length) (switchRow F n0 i)
      (V F _ (G.shift (folds F n0 μ i).length)) s m := fun s m he => by
  obtain ⟨s', hs, hv⟩ := atEnd_loop (len := len) (Rnd := Rnd F) (fun _ => claims F n0 i) (fun _ => foldRow F n0 i) G
    _ (fun _ o => V F _ (G.shift o)) (foldsLink0 F n0 i G) (fun k o => foldsLink F n0 i G k o) μ s m he
  obtain rfl := eq_of_heq hs; exact ⟨s', HEq.rfl, hv⟩

theorem levelSteps (i : ℕ) (G : Prep F len (Rnd F)) :
    Steps G (level F n0 μ i) (levelLayout F n0 μ i) (levelI F n0 μ i G) :=
  steps_seq G _ _ _ _ _ _
    (steps_loop (len := len) (Rnd := Rnd F) (fun _ => claims F n0 i) (fun _ => foldRow F n0 i)
      (fun _ _ => atomLayout F (by omega)) G _ (fun _ o => V F _ (G.shift o)) (foldsLink0 F n0 i G)
      (fun k o => foldsLink F n0 i G k o) (fun _ o => atomSteps F _ (G.shift o)) (μ+1))
    (atomSteps F _ _) (foldsGlue F n0 μ i G)

theorem levelEnd (i : ℕ) (G : Prep F len (Rnd F)) (s m)
    (he : AtEnd G (level F n0 μ i) (levelI F n0 μ i G) s m) : (claims F n0 (i+1)).valid s = true := by
  obtain ⟨s', hs, hv⟩ := atEnd_seq G _ _ _ _ (foldsGlue F n0 μ i G) s m he
  obtain rfl := eq_of_heq hs; exact hv

theorem levelStart (i : ℕ) (G : Prep F len (Rnd F)) (s m) (hv : (claims F n0 i).valid s = true) :
    AtStart G (level F n0 μ i) (levelI F n0 μ i G) s m :=
  atStart_seq G _ _ _ _ s m (atStart_loop (len := len) (Rnd := Rnd F) (fun _ => claims F n0 i)
    (fun _ => foldRow F n0 i) G _ _ (μ+1) s m hv)

abbrev topI := loopI (len := len) (Rnd := Rnd F) (claims F n0) (level F n0 μ) (honest F n0).prep
  (fun s _ => s.1 = s.2) (fun i o => levelI F n0 μ i ((honest F n0).prep.shift o)) (n0+1)

theorem topLink0 : ∀ (s : (claims F n0 0).State) m, s.1 = s.2 →
    AtStart ((honest F n0).prep.shift 0) (level F n0 μ 0) (levelI F n0 μ 0 ((honest F n0).prep.shift 0)) s m :=
  fun s m h => levelStart F n0 μ 0 _ s m (decide_eq_true h)

theorem topLink : ∀ i o s m, AtEnd ((honest F n0).prep.shift o) (level F n0 μ i)
      (levelI F n0 μ i ((honest F n0).prep.shift o)) s m →
    AtStart ((honest F n0).prep.shift (o + (level F n0 μ i).length)) (level F n0 μ (i+1))
      (levelI F n0 μ (i+1) ((honest F n0).prep.shift (o + (level F n0 μ i).length))) s m :=
  fun i o s m he => levelStart F n0 μ (i+1) ((honest F n0).prep.shift (o + (level F n0 μ i).length)) s m
    (levelEnd F n0 μ i _ s m he)

/-- **Completeness of the Zook-shaped toy** (read-all verifier). -/
theorem complete :
    ((honest F n0).author (fun x => (x, x)) (layout F n0 μ)
      (readAll (proto F n0 μ) (fun x => (x, x)) (layout F n0 μ))).toIOP.Complete (fun _ _ => True) :=
  complete_of_steps (honest F n0) (proto F n0 μ) (layout F n0 μ) _ _ _ (readAll_finalLaw _ _ _ _)
    (fun _ _ => topI F n0 μ)
    (fun _x _w _c _ => atStart_loop (len := len) (Rnd := Rnd F) _ _ _ _ _ _ _ _ rfl)
    (fun _x _w => steps_loop (len := len) (Rnd := Rnd F) _ _ _ _ _ _ (topLink0 F n0 μ) (topLink F n0 μ)
      (fun i _o => levelSteps F n0 μ i _) _)
    (fun _x _w s m he => levelEnd F n0 μ n0 _ s _
      (atEnd_loop (len := len) (Rnd := Rnd F) _ _ _ _ _ (topLink0 F n0 μ) (topLink F n0 μ) n0 s m he))

end StageExamples.LevelLoop
