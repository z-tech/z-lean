import IOPKnowledge.Stage.HeadRepeat
import IOPKnowledge.Stage.Examples.FoldClient

/-! # Example: the variable-`n` fold IOP on `HeadRepeat`, with no casts in the client -/
open IOPContract IOPKnowledge StageProgram IOPKnowledge.ObservedVerifier

namespace StageExamples.FoldVariable
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (N n : ℕ)

-- ### client: claims, head row, block, layout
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

def len : ℕ → ℕ
  | 1 => N
  | _ => 0

abbrev Rnd : ℕ → Type := fun _ => F

abbrev proto := HeadRepeat.block (row0 F N) (FoldClient.round F N) n

abbrev layout : (proto F N n).Layout (ProofString (fun _ => F) (len N)) (Rnd F) :=
  HeadRepeat.layout _ _ n id (fun _ _ => ()) (Equiv.refl F) (fun _ => Equiv.refl F)

-- ### client: the iterated fold equals the generic run
def acc {k : ℕ} (ρ : Seq (Rnd F) k) (i : ℕ) : F := if h : i < k then ρ ⟨i, h⟩ else 0

def iter (v : Fin N → F) (ρ : ℕ → F) : ℕ → (Fin N → F)
  | 0 => v
  | k+1 => FoldClient.fold F N (iter v ρ k) (ρ k)

omit [Fintype F] [DecidableEq F] in
theorem iter_congr (v : Fin N → F) {ρ σ : ℕ → F} (m : ℕ) (h : ∀ k < m, ρ k = σ k) :
    iter F N v ρ m = iter F N v σ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [iter]; rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem run_eq (x : Fin N → F) : ∀ j (pf : Seq (ProofString (fun _ => F) (len N)) (j+1)) (ρ : Seq (Rnd F) (j+1)),
    HeadRepeat.run (row0 F N) (FoldClient.round F N) (Msg := ProofString (fun _ => F) (len N)) id
      (fun _ _ => ()) (Equiv.refl F) (fun _ => Equiv.refl F) (fun x : Fin N → F => x) x j pf ρ =
      (iter F N (pf 0) (acc F ρ) (j+1), iter F N x (acc F ρ) (j+1))
  | 0, pf, ρ => by simp [HeadRepeat.run, row0, iter, acc]; rfl
  | j+1, pf, ρ => by
      have hacc : ∀ i < j+1, acc F (ρ.take (j+1) (Nat.le_succ _)) i = acc F ρ i := by
        intro i hi; simp only [acc, dite_eq_left_of_eq_true (eq_true hi),
          dite_eq_left_of_eq_true (eq_true (show i < j+2 by omega))]; rfl
      have hlast : acc F ρ (j+1) = ρ (Fin.last (j+1)) := by simp [acc]; rfl
      simp only [HeadRepeat.run]
      rw [run_eq x j]
      have e1 := iter_congr F N (pf.take (j+1) (Nat.le_succ _) 0) (j+1) hacc
      have e2 := iter_congr F N x (j+1) hacc
      simp only [e1, e2]
      conv_rhs => simp only [iter, hlast]
      rfl

-- ### client: final read, honest prover, IOP
theorem length_pos : 0 < (proto F N n).length := by rw [HeadRepeat.length]; omega

def first : Fin (proto F N n).length := ⟨0, length_pos F N n⟩

def finalRead (x : Fin N → F) (ρ : Seq (Rnd F) (proto F N n).length) :
    Expr (Cells (len N) (proto F N n).length) F Bool :=
  (Expr.gather fun i : Fin N =>
      Expr.read (⟨first F N n, i⟩ : Cells (len N) (proto F N n).length)).map
    fun f => decide (iter F N f (acc F ρ) (proto F N n).length = iter F N x (acc F ρ) (proto F N n).length)

def honest : Block.LocalProver (Fin N → F) (Fin N → F) Unit F (len N) (Rnd F) where
  Memory _ := Fin N → F
  initial _ w _ := w
  prepare j m := (match j with
    | 0 => m
    | _+1 => fun k => k.elim0, fun _ => m)

noncomputable abbrev author := (honest F N).author (fun x => x) (layout F N n) (finalRead F N n)

theorem chain_eq (x : Fin N → F) : ∀ (L : ℕ), L = n + 1 → ∀ (pf : WordSeq F (len N) L)
    (ρ : Seq (Rnd F) L) (h0 : 0 < L),
    CausalRounds.chain ((proto F N n).compile (Stmt := Fin N → F) (fun x => x) (layout F N n)) L x pf ρ =
      decide (iter F N (pf ⟨0, h0⟩) (acc F ρ) L = iter F N x (acc F ρ) L) := by
  intro L hL; subst hL; intro pf ρ _
  refine (HeadRepeat.valid_run (row0 F N) (FoldClient.round F N) n id (fun _ _ => ()) (Equiv.refl F)
    (fun _ => Equiv.refl F) (fun x : Fin N → F => x) x pf ρ).trans ?_
  rw [run_eq]; rfl

theorem finalLaw : (author F N n).FinalLaw := fun x pf ρ =>
  chain_eq F N n x _ ((HeadRepeat.length _ _ n).trans (by omega)) pf ρ (length_pos F N n)

theorem queries : (author F N n).toIOP.QueryComplexity (fun k _ => len N k) :=
  (author F N n).queries _ fun _ _ _ => (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)

-- ### completeness (on the generic `HeadRepeat.complete`)
theorem complete : (author F N n).toIOP.Complete (fun x w => w = x) :=
  HeadRepeat.complete (row0 F N) (FoldClient.round F N) n (fun x => x) (honest F N) id (fun _ _ => ())
    (Equiv.refl F) (fun _ => Equiv.refl F) (finalRead F N n) _
    (fun x w s m => s = x ∧ m = w ∧ w = x) (fun _ w _ s m => s.1 = s.2 ∧ m = w) (finalLaw F N n)
    (fun x w c h => ⟨rfl, rfl, h⟩)
    (fun x w s m r ⟨hs, hm, hw⟩ => by subst hs hm hw; exact ⟨rfl, rfl⟩)
    (fun x w k _ s m r ⟨he, hm⟩ => ⟨by show FoldClient.fold F N s.1 r = FoldClient.fold F N s.2 r; rw [he], hm⟩)
    (fun x w s m h => decide_eq_true h.1)

noncomputable def knowledge :=
  (author F N n).knowledge (fun x w => w = x) (fun _ m => m) (length_pos F N n)
    (finalLaw F N n) (fun x m h => FoldClient.round_sound F N (m, x) h)

end StageExamples.FoldVariable
