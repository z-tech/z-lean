import IOPKnowledge.ClaimChain
import IOPKnowledge.ProbBridge

/-! # Causal round programs

A round program whose stage `j` ends right after challenge `j`: the claim chain, its local error
certificates lifted to prefix probabilities (`chain_step`), the honest run (`honest_run`), and
knowledge soundness and completeness of the resulting public-coin IOP. -/

open IOPContract

namespace IOPKnowledge.CausalRounds

/-- Stage `j` ends immediately after challenge `j`. The next message is fixed
before `advance` receives the fresh challenge. -/
structure Program (Stmt : Type) (Msg Rand : ℕ → Type) where
  State : ℕ → Type
  start : Stmt → State 0
  advance : (j : ℕ) → Stmt → State j → Msg (j+1) → Rand (j+1) → State (j+1)
  valid : (j : ℕ) → Stmt → State j → Bool

variable {Stmt : Type} {Msg Rand : ℕ → Type} (P : Program Stmt Msg Rand)

def eval (x : Stmt) : (j : ℕ) → Seq Msg j → Seq Rand j → P.State j
  | 0, _, _ => P.start x
  | j+1, pf, ρ =>
    P.advance j x (eval x j (pf.take j (Nat.le_succ _)) (ρ.take j (Nat.le_succ _)))
      (pf (Fin.last j)) (ρ (Fin.last j))

def chain (j : ℕ) (x : Stmt) (pf : Seq Msg j) (ρ : Seq Rand j) : Bool :=
  P.valid j x (eval P x j pf ρ)

theorem eval_step (j : ℕ) (x : Stmt) (pf : Seq Msg (j+1)) (ρ : Seq Rand j)
    (r : Rand (j+1)) :
    eval P x (j+1) pf (ρ.snoc r) =
      P.advance j x (eval P x j (pf.take j (Nat.le_succ _)) ρ) (pf (Fin.last j)) r := by
  simp only [eval]
  rw [IOPKnowledge.take_snoc_of_le ρ r (Nat.le_refl j), IOPKnowledge.ClaimChain.take_self]
  rw [Seq.snoc, Fin.snoc_last]

/-- Compile a local, pre-challenge error certificate into the exact prefix
inequality used by z-lean's claim-chain theorem. The proof strings are arbitrary. -/
theorem chain_step [∀ j, Fintype (Rand j)] (κ : ℕ → Stmt → ℚ) (j : ℕ)
    (localBound : ∀ x s m, P.valid j x s = false →
      prob (fun r => P.valid (j+1) x (P.advance j x s m r)) ≤ κ (j+1) x)
    (x : Stmt) (pf : Seq Msg (j+1)) (ρ : Seq Rand j)
    (hprev : chain P j x (pf.take j (Nat.le_succ _)) ρ = false) :
    prob (fun r => chain P (j+1) x pf (ρ.snoc r)) ≤ κ (j+1) x := by
  simpa only [chain, eval_step] using localBound x _ (pf (Fin.last j)) hprev

/-- Running the local honest invariant only requires induction on the stage;
the honest prover may depend on all previous challenges. -/
theorem honest_run {Wit Coins : Type}
    (prover : Stmt → Wit → Coins → (j : ℕ) → Seq Rand j → Msg (j+1))
    (x : Stmt) (w : Wit) (c : Coins)
    (rounds : ℕ) (Inv : (j : ℕ) → P.State j → Seq Rand j → Prop)
    (initial : ∀ ρ, Inv 0 (P.start x) ρ)
    (step : ∀ j, j < rounds → ∀ s (ρ : Seq Rand j) (r : Rand (j+1)), Inv j s ρ →
      Inv (j+1) (P.advance j x s (prover x w c j ρ) r) (ρ.snoc r)) :
    ∀ j, j ≤ rounds → ∀ ρ : Seq Rand j, Inv j (eval P x j (fun i =>
      prover x w c i.val (ρ.take i.val i.isLt.le)) ρ) ρ := by
  intro j
  induction j with
  | zero => exact fun _ => initial
  | succ j ih =>
    intro hj ρ
    let prev := ρ.take j (Nat.le_succ _)
    have append : prev.snoc (ρ (Fin.last j)) = ρ := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Seq.snoc, Fin.snoc_last]
      · rw [Seq.snoc, Fin.snoc_castSucc]
        rfl
    have hlocal := step j hj _ prev (ρ (Fin.last j)) (ih (Nat.le_of_succ_le hj) prev)
    rw [append] at hlocal
    exact hlocal


section Contract
open IOPKnowledge IOPKnowledge.ClaimChain
variable {Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ}
  (S : Program Stmt (ProofString Sym len) Rand)
  (π : IOP Stmt Wit Sym len Rand Coins)
  (R : Stmt → Wit → Prop)

/-- First-round knowledge is a separate obligation about the witness in the first
message. Every subsequent local bound is on a single message fixed before the
fresh challenge. The terminal law may be the client's existing named witness. -/
theorem knowledgeSound [∀ j, Fintype (Rand j)] [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (κ : ℕ → Stmt → ℚ)
    (terminal : TerminalLaw π R D (chainBad (chain S)) hk)
    (nonneg : ∀ x n, n < π.rounds → 0 ≤ κ (n+1) x)
    (first : ∀ x m, ¬ R x (D x m) →
      prob (fun r => S.valid 1 x (S.advance 0 x (S.start x) m r)) ≤ κ 1 x)
    (later : ∀ j, 0 < j → j < π.rounds → ∀ x s m, S.valid j x s = false →
      prob (fun r => S.valid (j+1) x (S.advance j x s m r)) ≤ κ (j+1) x) :
    KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk)
      (nativeState π R D (chainBad (chain S)) hk terminal) := by
  apply knowledgeSoundWith_of_claimChain_of_terminal π R D hk _ κ terminal nonneg
  · intro x pf ρ hf
    have h := first x _ hf
    convert h using 1
    apply congrArg prob
    funext r
    simp only [chain, eval, Seq.snoc, Fin.snoc_last]
    rfl
  · intro x n hn pf ρ hp
    exact chain_step S κ (n+1) (later (n+1) (Nat.succ_pos _) hn) x pf ρ hp

/-- A verifier equality and a stage invariant suffice for the actual probabilistic
perfect-completeness predicate of the public-coin IOP. -/
theorem complete [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)]
    [∀ j, Nonempty (Rand j)]
    (terminal : ∀ x pf ρ, chain S π.rounds x pf ρ = π.decision x pf ρ)
    (Inv : Stmt → Wit → Coins → (j : ℕ) → S.State j → Seq Rand j → Prop)
    (initial : ∀ x w c, R x w → ∀ ρ, Inv x w c 0 (S.start x) ρ)
    (step : ∀ x w c, R x w → ∀ j, j < π.rounds → ∀ s (ρ : Seq Rand j) r,
      Inv x w c j s ρ → Inv x w c (j+1) (S.advance j x s (π.prover x w c j ρ) r) (ρ.snoc r))
    (finish : ∀ x w c s ρ, Inv x w c π.rounds s ρ → S.valid π.rounds x s = true) :
    π.Complete R := by
  intro x w h
  apply ProbBridge.prob_eq_one_iff _ |>.2
  rintro ⟨c, ρ⟩
  rw [← terminal]
  exact finish x w c _ ρ (honest_run S π.prover x w c π.rounds _ (initial x w c h)
    (step x w c h) π.rounds (Nat.le_refl _) ρ)

end Contract


end IOPKnowledge.CausalRounds
