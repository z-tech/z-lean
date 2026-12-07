import IOPKnowledge.Stage.HeadRepeat
import Mathlib.Tactic.LinearCombination

/-! # Example: sumcheck

The sumcheck protocol as a public-coin IOP on `HeadRepeat`, against an abstract round-polynomial
interface whose only probabilistic fact is a roots bound. `m + 1` rounds, degree bound `d`. -/
open IOPContract IOPKnowledge StageProgram IOPKnowledge.ObservedVerifier Polynomial

namespace StageExamples.Sumcheck
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}

-- ### client: the abstract polynomial (honest round polynomials given the challenges so far)
structure Oracle (F : Type) [Field F] (m d : ℕ) where
  round : ℕ → (Fin (m+1) → F) → F[X]
  final : (Fin (m+1) → F) → F
  total : F
  deg : ∀ k r, (round k r).natDegree ≤ d
  loc : ∀ k r r', (∀ i : Fin (m+1), i.val < k → r i = r' i) → round k r = round k r'
  start : ∀ r, (round 0 r).eval 0 + (round 0 r).eval 1 = total
  step : ∀ k r (h : k < m), (round (k+1) r).eval 0 + (round (k+1) r).eval 1 = (round k r).eval (r ⟨k, by omega⟩)
  last : ∀ r, (round m r).eval (r (Fin.last m)) = final r

variable (O : Oracle F m d)

-- ### client: claim and the round reduction
def upd (r : Fin (m+1) → F) (k : ℕ) (x : F) : Fin (m+1) → F := fun i => if i.val = k then x else r i

def claim : Claim where
  State := Option (ℕ × (Fin (m+1) → F) × F)
  valid
    | none => false
    | some (k, r, v) => if k ≤ m then decide ((O.round k r).eval 0 + (O.round k r).eval 1 = v)
        else decide (O.final r = v)

def advance (s : Option (ℕ × (Fin (m+1) → F) × F)) (g : F[X]) (x : F) : Option (ℕ × (Fin (m+1) → F) × F) :=
  match s with
  | none => none
  | some (k, r, v) =>
    if k ≤ m ∧ g.natDegree ≤ d ∧ g.eval 0 + g.eval 1 = v then some (k+1, upd r k x, g.eval x) else none

-- ### math: an accepted next claim pins the challenge to a root of (true − sent)
omit [Fintype F] in
theorem next_valid {k : ℕ} (hk : k ≤ m) (r : Fin (m+1) → F) (g : F[X]) (x : F)
    (h : (claim O).valid (some (k+1, upd r k x, g.eval x)) = true) : (O.round k r).eval x = g.eval x := by
  have hloc : O.round k (upd r k x) = O.round k r :=
    O.loc k _ _ fun i hi => by simp [upd, Nat.ne_of_lt hi]
  by_cases hk' : k + 1 ≤ m
  · simp only [claim, hk', ite_true, decide_eq_true_eq] at h
    rw [O.step k _ (by omega), hloc] at h
    simpa [upd] using h
  · have hkm : k = m := by omega
    subst hkm
    simp only [claim, hk', ite_false, decide_eq_true_eq] at h
    rw [← O.last, hloc] at h
    simpa [upd] using h

theorem round_sound (s : Option (ℕ × (Fin (m+1) → F) × F)) (g : F[X]) (hs : (claim O).valid s = false) :
    prob (fun x => (claim O).valid (advance (d := d) s g x)) ≤ d / Fintype.card F := by
  rw [IOPKnowledge.Conditioning.prob_fiber_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases s with _ | ⟨k, r, v⟩
  · simp [advance, claim]
  by_cases hc : k ≤ m ∧ g.natDegree ≤ d ∧ g.eval 0 + g.eval 1 = v
  · have hsum : (O.round k r).eval 0 + (O.round k r).eval 1 ≠ v := by
      simpa [claim, hc.1] using hs
    have hne : O.round k r - g ≠ 0 := by
      intro h0; rw [sub_eq_zero] at h0; exact hsum (h0 ▸ hc.2.2)
    have hdeg : (O.round k r - g).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le (O.deg k r) hc.2.1)
    have := IOPKnowledge.Conditioning.FiberConditioning.card_fiber_le_natDegree id Function.injective_id
      (O.round k r - g) hne (fun x => (claim O).valid (advance (d := d) (some (k, r, v)) g x) = true)
      (fun x hx => by
        simp only [advance, ite_eq_left hc] at hx
        simpa [sub_eq_zero] using next_valid O hc.1 r g x hx)
    exact_mod_cast this.trans hdeg
  · have : (Finset.univ.filter fun x => (claim O).valid (advance (d := d) (some (k, r, v)) g x) = true) = ∅ := by
      ext x; simp [advance, ite_eq_right hc, claim]
    rw [this]; simp

def row : Reduction (claim O) (claim O) where
  Msg := F[X]
  Rand := F
  finite := inferInstance
  advance := advance (d := d)
  error := d / Fintype.card F
  nonneg := by positivity
  sound s g h := round_sound O s g h

-- ### client: the IOP (statement = claimed sum; messages = d+1 coefficients per round)
def dec (c : Fin (d+1) → F) : F[X] := ∑ i, C (c i) * X ^ (i : ℕ)

abbrev len (d : ℕ) : ℕ → ℕ := fun _ => d+1
abbrev Rnd (F : Type) : ℕ → Type := fun _ => F

abbrev proto := HeadRepeat.block (row O) (row O) m

abbrev layout : (proto O).Layout (ProofString (fun _ => F) (len d)) (Rnd F) :=
  HeadRepeat.layout _ _ m dec (fun _ => dec) (Equiv.refl F) (fun _ => Equiv.refl F)

def start (v : F) : (claim O).State := some (0, fun _ => 0, v)

/-- the decision on any number `L` of rounds (only `L = m+1` is used) -/
def decide' (v : F) : (L : ℕ) → Seq (ProofString (fun _ => F) (len d)) L → Seq (Rnd F) L → Bool
  | 0, _, _ => false
  | j+1, pf, ρ => (claim O).valid (HeadRepeat.run (row O) (row O) (Msg := ProofString (fun _ => F) (len d))
      dec (fun _ => dec) (Equiv.refl F) (fun _ => Equiv.refl F) (start O) v j pf ρ)

def finalRead (v : F) (ρ : Seq (Rnd F) (proto O).length) :
    Expr (Cells (len d) (proto O).length) F Bool :=
  (Expr.gather fun q : Cells (len d) (proto O).length => Expr.read q).map
    fun ans => decide' O v _ (fun j i => ans ⟨j, i⟩) ρ

theorem length_pos : 0 < (proto O).length := by rw [HeadRepeat.length]; omega

theorem chain_eq (v : F) : ∀ (L : ℕ), L = m + 1 → ∀ (pf : WordSeq F (len d) L) (ρ : Seq (Rnd F) L),
    CausalRounds.chain ((proto O).compile (Stmt := F) (start O) (layout O)) L v pf ρ = decide' O v L pf ρ := by
  intro L hL; subst hL; intro pf ρ
  exact HeadRepeat.valid_run (row O) (row O) m dec (fun _ => dec) (Equiv.refl F) (fun _ => Equiv.refl F)
    (start O) v pf ρ

-- ### client: honest prover (sends the true round polynomial's coefficients)
def coeffs (p : F[X]) : Fin (d+1) → F := fun i => p.coeff i

omit [Fintype F] [DecidableEq F] in
theorem dec_coeffs {p : F[X]} (hp : p.natDegree ≤ d) : dec (coeffs (d := d) p) = p := by
  conv_rhs => rw [p.as_sum_range' (d+1) (by omega)]
  simp only [dec, coeffs, Polynomial.C_mul_X_pow_eq_monomial]
  exact (Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i)) (d+1))

def honest : Block.LocalProver F Unit Unit F (len d) (Rnd F) where
  Memory _ := Fin (m+1) → F
  initial _ _ _ := fun _ => 0
  prepare k r := (coeffs (O.round k r), fun x => upd r k x)

noncomputable abbrev author := (honest O).author (start O) (layout O) (finalRead O)

theorem finalLaw : (author O).FinalLaw := fun v pf ρ =>
  chain_eq O v _ ((HeadRepeat.length _ _ m).trans (by omega)) pf ρ

theorem queries : (author O).toIOP.QueryComplexity (fun _ _ => d+1) :=
  (author O).queries _ fun _ _ _ => (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)

theorem first_bound (v : F) (c : Fin (d+1) → F) (h : ¬ v = O.total) :
    prob (fun r => (claim O).valid (advance (d := d) (start O v) (dec c) r)) ≤ d / Fintype.card F :=
  round_sound O _ _ (by
    simp only [start, claim, Nat.zero_le, ite_true, decide_eq_false_iff_not, O.start]
    exact fun e => h e.symm)

def knowledge :=
  (author O).knowledge (fun v _ => v = O.total) (fun _ _ => ()) (length_pos O) (finalLaw O)
    (fun v c h => first_bound O v c h)

-- ### completeness
omit [Fintype F] in
theorem honest_valid {k : ℕ} (hk : k ≤ m) (r : Fin (m+1) → F) (x : F) :
    (claim O).valid (some (k+1, upd r k x, (O.round k r).eval x)) = true := by
  have hloc : O.round k (upd r k x) = O.round k r :=
    O.loc k _ _ fun i hi => by simp [upd, Nat.ne_of_lt hi]
  by_cases hk' : k + 1 ≤ m
  · simp only [claim, hk', ite_true, decide_eq_true_eq]
    rw [O.step k _ (by omega), hloc]; simp [upd]
  · have hkm : k = m := by omega
    subst hkm
    simp only [claim, hk', ite_false, decide_eq_true_eq]
    rw [← O.last, hloc]; simp [upd]

def P (k : ℕ) (s : (claim O).State) (mem : Fin (m+1) → F) : Prop :=
  ∃ r v, s = some (k, r, v) ∧ (∀ i : Fin (m+1), i.val < k → r i = mem i) ∧ (claim O).valid (some (k, r, v)) = true

omit [Fintype F] in
theorem pstep {j : ℕ} (hjm : j ≤ m) (s : (claim O).State) (mem : Fin (m+1) → F) (x : F) (hp : P O j s mem) :
    P O (j+1) (advance (d := d) s (dec (coeffs (d := d) (O.round j mem))) x) (upd mem j x) := by
  obtain ⟨rr, v, rfl, hagree, hv⟩ := hp
  have hround : O.round j mem = O.round j rr := O.loc j _ _ fun i hi => (hagree i hi).symm
  have hsum : (O.round j rr).eval 0 + (O.round j rr).eval 1 = v := by simpa [claim, hjm] using hv
  refine ⟨upd rr j x, (O.round j rr).eval x, ?_, fun i hi => ?_, honest_valid O hjm rr x⟩
  · rw [dec_coeffs (O.deg j mem), hround]; simp [advance, hjm, O.deg j rr, hsum]; rfl
  · show upd rr j x i = upd mem j x i
    by_cases hij : i.val = j
    · simp [upd, hij]
    · simp [upd, hij, hagree i (by omega)]

theorem complete : (author O).toIOP.Complete (fun v _ => v = O.total) :=
  HeadRepeat.complete (row O) (row O) m (start O) (honest O) dec (fun _ => dec) (Equiv.refl F)
    (fun _ => Equiv.refl F) (finalRead O) _ (fun _ _ => P O 0) (fun _ _ k => P O (k+1)) (finalLaw O)
    (fun x w c hx => ⟨fun _ => 0, x, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by simp [claim, hx, O.start]⟩)
    (fun x w s mm r h => pstep O (Nat.zero_le _) s mm r h)
    (fun x w k hk s mm r h => pstep O (by omega) s mm r h)
    (fun x w s mm ⟨_, _, hs, _, hv⟩ => hs ▸ hv)

end
end StageExamples.Sumcheck
