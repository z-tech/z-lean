import IOPKnowledge.Security
import IOPKnowledge.Conditioning

/-!
# Round-by-round knowledge soundness from a claim chain

The generic lift: a first-message decoder `D`, a claim-chain bad-event family `chainBad C`, a
nonnegative error ledger `κ`, a first-round extraction bound and the later local transition bounds
together give the NAMED round-by-round knowledge-soundness target `KnowledgeSoundWith` for the
first-message extractor (coins `Unit`) and the native chain state function.

Scope (do not over-read): this is NOT a universal extraction theorem. The extractor decodes the
witness from the FIRST prover message only (`firstMessageExtractor`); the argument reduces, at each
round and for every malicious prefix `P₁` and challenge-dependent continuation `P₂`, to the fresh
local bound the caller supplies. The quantifier order is the contract's: every instance `x`, every
round `n+1 ≤ k`, every malicious `(T, Aux, P₁, P₂)` with `T` finite nonempty. The terminal law — a
property of the protocol's decision bit — is an input (`terminalLaw_of_chain` discharges it when
the last claim is the decision bit). No efficiency, composition, or Fiat–Shamir claim is made.

This module imports only `IOPKnowledge.Security` and `IOPKnowledge.Conditioning` (hence only
Mathlib). An implementation instantiates it at its concrete schedule, prover, verifier and decoder.
-/

set_option linter.unusedSectionVars false

open IOPContract IOPKnowledge IOPKnowledge.Conditioning

namespace IOPKnowledge.ClaimChain

/-! ## 1. First-message law in every state function -/

section FirstMessage
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- every one-element sequence is the `snoc` of the empty sequence -/
theorem seq_one_eq_snoc {α : ℕ → Type} (s : Seq α 1) :
    s = Seq.snoc (fun j => Fin.elim0 j) (s ⟨0, Nat.zero_lt_one⟩) := by
  funext j
  fin_cases j
  simp [Seq.snoc, Fin.snoc]

/-- **First-message law**: in EVERY state function of EVERY IOP with at least one round, the state
right after the first prover message is `false`. Forced by the structural fields `empty` and
`proverMoves` alone. -/
theorem afterProver_zero_eq_false (π : IOP Stmt Wit Sym len Rand Coins) (S : π.StateFunction)
    (hk : 0 < π.rounds) (x : Stmt) (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) :
    S.afterProver x 0 pf ρ = false := by
  rw [seq_one_eq_snoc pf]
  exact S.proverMoves x 0 _ ρ hk (S.empty x _ ρ) _

end FirstMessage

/-! ## Sequence prefix helpers -/

section SeqHelp
variable {α : ℕ → Type}

theorem take_self {n : ℕ} (s : Seq α n) (h : n ≤ n) : s.take n h = s := rfl

theorem take_take {n m i : ℕ} (s : Seq α n) (hm : m ≤ n) (hi : i ≤ m) :
    (s.take m hm).take i hi = s.take i (hi.trans hm) := rfl

end SeqHelp

/-! ## 2. Generic laws of the native state -/

section Native
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
  (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
  (D : Stmt → ProofString Sym len 1 → Wit)
  (bad : (j : ℕ) → Stmt → Seq (ProofString Sym len) (j + 1) → Seq Rand (j + 1) → Bool)
  (hk : 0 < π.rounds) (hterm : TerminalLaw π R D bad hk)

/-- `afterVerifier` of the native state, unfolded (definitional) -/
theorem native_afterVerifier_apply (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) i)
    (ρ : Seq Rand i) :
    (nativeState π R D bad hk hterm).afterVerifier x i pf ρ =
      if h : 0 < i then firstValid R D x pf h || badBefore bad x i pf ρ le_rfl le_rfl
      else false := rfl

/-- `afterProver` of the native state, unfolded (definitional) -/
theorem native_afterProver_apply (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) (i + 1))
    (ρ : Seq Rand i) :
    (nativeState π R D bad hk hterm).afterProver x i pf ρ =
      if _h : 0 < i then
        firstValid R D x pf (Nat.succ_pos i) || badBefore bad x i pf ρ (Nat.le_succ i) le_rfl
      else false := rfl

/-- the state after the verifier's `i`-th challenge is true iff `i > 0` and the decoded first
message is a valid witness or some bad event `j < i` occurred on the prefix -/
theorem native_afterVerifier_eq_true_iff (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) i)
    (ρ : Seq Rand i) :
    (nativeState π R D bad hk hterm).afterVerifier x i pf ρ = true ↔
      ∃ h : 0 < i, R x (D x (pf ⟨0, h⟩)) ∨
        ∃ j : Fin i, bad j.val x (pf.take (j.val + 1) j.isLt) (ρ.take (j.val + 1) j.isLt) = true := by
  rw [native_afterVerifier_apply]
  by_cases h : 0 < i
  · simp only [h, dite_true, Bool.or_eq_true, firstValid, badBefore, decide_eq_true_eq,
      exists_true_left]
  · simp [h]

/-- the state after the prover's `(i+1)`-st message is true iff `i > 0` and the decoded first
message is valid or some bad event `j < i` occurred (the new string is never looked at) -/
theorem native_afterProver_eq_true_iff (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) (i + 1))
    (ρ : Seq Rand i) :
    (nativeState π R D bad hk hterm).afterProver x i pf ρ = true ↔
      ∃ _ : 0 < i, R x (D x (pf ⟨0, Nat.succ_pos i⟩)) ∨
        ∃ j : Fin i, bad j.val x (pf.take (j.val + 1) (Nat.le_succ_of_le j.isLt))
          (ρ.take (j.val + 1) j.isLt) = true := by
  rw [native_afterProver_apply]
  by_cases h : 0 < i
  · simp only [h, dite_true, Bool.or_eq_true, firstValid, badBefore, decide_eq_true_eq,
      exists_true_left]
  · simp [h]

/-- index zero: the state after the first prover message is `false` (definitional) -/
theorem native_afterProver_zero (x : Stmt) (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0) :
    (nativeState π R D bad hk hterm).afterProver x 0 pf ρ = false := rfl

/-- index zero: the empty-transcript state is `false` (the `empty` field) -/
theorem native_afterVerifier_zero (x : Stmt) (pf : Seq (ProofString Sym len) 0) (ρ : Seq Rand 0) :
    (nativeState π R D bad hk hterm).afterVerifier x 0 pf ρ = false :=
  (nativeState π R D bad hk hterm).empty x pf ρ

/-- **Causality of prover moves**: appending ANY (malformed) string leaves the state EXACTLY as it
was, at EVERY index `i` (no `i < rounds` premise, both truth values). -/
theorem native_afterProver_snoc (x : Stmt) (i : ℕ) (pf : Seq (ProofString Sym len) i)
    (ρ : Seq Rand i) (s : ProofString Sym len (i + 1)) :
    (nativeState π R D bad hk hterm).afterProver x i (pf.snoc s) ρ =
      (nativeState π R D bad hk hterm).afterVerifier x i pf ρ := by
  rw [native_afterProver_apply, native_afterVerifier_apply]
  by_cases h0 : 0 < i
  · have hfirst : firstValid R D x (pf.snoc s) (Nat.succ_pos i) = firstValid R D x pf h0 := by
      simp only [firstValid, snoc_apply_lt pf s ⟨0, Nat.succ_pos i⟩ h0]
    have hbad : badBefore bad x i (pf.snoc s) ρ (Nat.le_succ i) le_rfl =
        badBefore bad x i pf ρ le_rfl le_rfl := by
      unfold badBefore
      congr 1
      apply propext
      refine exists_congr fun j => ?_
      rw [take_snoc_of_le pf s (Nat.lt_of_lt_of_le j.isLt le_rfl)]
    simp only [h0, dite_true]
    rw [hfirst, hbad]
  · simp [h0]

/-- **Challenge transition law**: after the verifier's `(n+1)`-st challenge `r`, the state is
"decoded first message valid" OR the previous state OR the fresh bad event `bad n` on the full
`(n+1)`-prefix. Holds for every `n` (index zero included). -/
theorem native_afterVerifier_snoc (x : Stmt) (n : ℕ) (pf : Seq (ProofString Sym len) (n + 1))
    (ρ : Seq Rand n) (r : Rand (n + 1)) :
    (nativeState π R D bad hk hterm).afterVerifier x (n + 1) pf (ρ.snoc r) =
      ((decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) ||
          (nativeState π R D bad hk hterm).afterProver x n pf ρ) ||
        bad n x pf (ρ.snoc r)) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, native_afterVerifier_eq_true_iff,
    native_afterProver_eq_true_iff]
  constructor
  · rintro ⟨_, hR | ⟨j, hj⟩⟩
    · exact Or.inl (Or.inl hR)
    · induction j using Fin.lastCases with
      | last => exact Or.inr hj
      | cast j =>
        refine Or.inl (Or.inr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt, Or.inr ⟨j, ?_⟩⟩)
        have hρ : (ρ.snoc r).take (j.val + 1) (Fin.castSucc j).isLt = ρ.take (j.val + 1) j.isLt :=
          take_snoc_of_le ρ r j.isLt
        simpa [hρ] using hj
  · rintro ((hR | ⟨_, hR | ⟨j, hj⟩⟩) | hb)
    · exact ⟨Nat.succ_pos n, Or.inl hR⟩
    · exact ⟨Nat.succ_pos n, Or.inl hR⟩
    · refine ⟨Nat.succ_pos n, Or.inr ⟨Fin.castSucc j, ?_⟩⟩
      have hρ : (ρ.snoc r).take (j.val + 1) (Fin.castSucc j).isLt = ρ.take (j.val + 1) j.isLt :=
        take_snoc_of_le ρ r j.isLt
      simpa [hρ] using hj
    · exact ⟨Nat.succ_pos n, Or.inr ⟨Fin.last n, hb⟩⟩

end Native

/-! ## 3. Terminal law of a claim chain -/

section Chain
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

open Classical in
/-- **Terminal law of a claim chain** (no protocol input): if the last claim is the decision bit,
acceptance forces a chain bad event (at the first index whose claim is true). -/
theorem terminalLaw_of_chain (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ) :
    TerminalLaw π R D (chainBad C) hk := by
  intro x pf ρ hacc
  right
  let P : ℕ → Prop := fun i => ∃ h : i ≤ π.rounds, 1 ≤ i ∧ C i x (pf.take i h) (ρ.take i h) = true
  have hP : ∃ i, P i := ⟨π.rounds, le_rfl, hk, by rw [take_self, take_self, hlast]; exact hacc⟩
  obtain ⟨i, hPi, hmin⟩ : ∃ i, P i ∧ ∀ i' < i, ¬ P i' :=
    ⟨Nat.find hP, Nat.find_spec hP, fun i' h => Nat.find_min hP h⟩
  obtain ⟨hle, h1, hC⟩ := hPi
  rcases i with _ | _ | j
  · omega
  · exact ⟨⟨0, hk⟩, hC⟩
  · have hjk : j + 1 < π.rounds := by omega
    refine ⟨⟨j + 1, hjk⟩, ?_⟩
    have hprev : C (j + 1) x (pf.take (j + 1) (by omega)) (ρ.take (j + 1) (by omega)) = false := by
      have := hmin (j + 1) (by omega)
      simp only [P, not_exists, not_and] at this
      simpa using this (by omega) (by omega)
    simp only [chainBad, take_take, hprev, Bool.not_false, Bool.true_and]
    exact hC

end Chain

/-! ## 4. The generic claim-chain knowledge-soundness lift -/

section Lift
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- `Pr` over `A × Unit` of an event of the first coordinate is `Pr` over `A` -/
theorem prob_prod_unit {A : Type} [Fintype A] (e : A → Bool) :
    prob (fun rc : A × Unit => e rc.1) = prob e :=
  prob_comp_equiv (Equiv.prodPUnit A) e

/-- the first-message extractor applied to ANY glued continuation reads the prefix's first string -/
theorem firstMessageExtractor_glue (π : IOP Stmt Wit Sym len Rand Coins)
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds) (x : Stmt) {n : ℕ}
    (pf : Seq (ProofString Sym len) (n + 1))
    (rest : (j : Fin π.rounds) → n + 1 ≤ j.val → ProofString Sym len (j.val + 1)) (c : Unit) :
    firstMessageExtractor π D hk x (pf.glue rest) c = D x (pf ⟨0, Nat.succ_pos n⟩) := by
  show D x ((pf.glue rest) ⟨0, hk⟩) = _
  rw [glue_apply_lt pf rest ⟨0, hk⟩ (Nat.succ_pos n)]

/-- **Fixed-prefix fiber bound.** Fix the prefix `(pf, ρ)` with native state `false`, and ANY
adaptive continuation `rest`. Then the `KnowledgeSound` integrand has probability `≤ κ (n+1) x`
over the fresh challenge and the (`Unit`) extractor coins. -/
theorem fiber_bound [∀ j, Fintype (Rand j)] (π : IOP Stmt Wit Sym len Rand Coins)
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)] (D : Stmt → ProofString Sym len 1 → Wit)
    (hk : 0 < π.rounds) (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool)
    (κ : ℕ → Stmt → ℚ) (hterm : TerminalLaw π R D (chainBad C) hk)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x)
    (x : Stmt) (n : ℕ) (hn : n < π.rounds) (pf : Seq (ProofString Sym len) (n + 1)) (ρ : Seq Rand n)
    (rest : Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val → ProofString Sym len (j.val + 1))
    (ht : (nativeState π R D (chainBad C) hk hterm).afterProver x n pf ρ = false) :
    prob (fun rc : Rand (n + 1) × Unit =>
      !decide (R x (firstMessageExtractor π D hk x (pf.glue (rest rc.1)) rc.2)) &&
        (nativeState π R D (chainBad C) hk hterm).afterVerifier x (n + 1) pf (ρ.snoc rc.1)) ≤
      κ (n + 1) x := by
  have hev : ∀ rc : Rand (n + 1) × Unit,
      (!decide (R x (firstMessageExtractor π D hk x (pf.glue (rest rc.1)) rc.2)) &&
        (nativeState π R D (chainBad C) hk hterm).afterVerifier x (n + 1) pf (ρ.snoc rc.1)) =
      (!decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) && chainBad C n x pf (ρ.snoc rc.1)) := by
    intro rc
    rw [firstMessageExtractor_glue,
      native_afterVerifier_snoc π R D (chainBad C) hk hterm x n pf ρ rc.1, ht]
    cases decide (R x (D x (pf ⟨0, Nat.succ_pos n⟩))) <;> simp
  by_cases hR : R x (D x (pf ⟨0, Nat.succ_pos n⟩))
  · exact prob_le_of_false (fun rc => by rw [hev rc, decide_eq_true hR]; rfl) (hκ x n hn)
  · refine le_trans (prob_mono (E' := fun rc : Rand (n + 1) × Unit => chainBad C n x pf (ρ.snoc rc.1))
      fun rc hrc => ?_) ?_
    · rw [hev rc, decide_eq_false hR] at hrc
      simpa using hrc
    rw [prob_prod_unit (fun r : Rand (n + 1) => chainBad C n x pf (ρ.snoc r))]
    rcases n with _ | m
    · exact h1 x pf ρ hR
    · have hρ : ∀ r : Rand (m + 2), (ρ.snoc r).take (m + 1) (Nat.le_succ _) = ρ := fun r =>
        take_snoc_of_le ρ r le_rfl
      by_cases hc : C (m + 1) x (pf.take (m + 1) (Nat.le_succ _)) ρ = true
      · refine prob_le_of_false (fun r => ?_) (hκ x (m + 1) hn)
        simp only [chainBad, hρ r, hc, Bool.not_true, Bool.false_and]
      · have hc' : C (m + 1) x (pf.take (m + 1) (Nat.le_succ _)) ρ = false := by simpa using hc
        refine le_trans (prob_mono (E' := fun r : Rand (m + 2) => C (m + 2) x pf (ρ.snoc r))
          fun r hr => ?_) (hstep x m hn pf ρ hc')
        simp only [chainBad, hρ r, Bool.and_eq_true] at hr
        exact hr.2

/-- **The generic lift, for EVERY terminal-law witness.** Ledger nonnegativity, the round-1
extraction bound and the local step bounds give `KnowledgeSoundWith` for the first-message
extractor (coins `Unit`) and the native chain state. -/
theorem knowledgeSoundWith_of_claimChain_of_terminal [∀ j, Fintype (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ)
    (hterm : TerminalLaw π R D (chainBad C) hk)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk)
      (nativeState π R D (chainBad C) hk hterm) := by
  intro x n hn T _ _ Aux P₁ P₂
  exact rbr_round_condProb_le_of_fiber π R (firstMessageExtractor π D hk)
    (nativeState π R D (chainBad C) hk hterm) x n P₁ P₂ (hκ x n hn) fun t ht =>
      fiber_bound π R D hk C κ hterm hκ h1 hstep x n hn (P₁ t).1 (P₁ t).2.1 (P₂ (P₁ t).2.2) ht

/-- **The generic lift** at the canonical terminal-law witness of a claim chain whose last claim is
the decision bit. -/
theorem knowledgeSoundWith_of_claimChain [∀ j, Fintype (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    KnowledgeSoundWith π R κ Unit (firstMessageExtractor π D hk)
      (nativeState π R D (chainBad C) hk (terminalLaw_of_chain π R D hk C hlast)) :=
  knowledgeSoundWith_of_claimChain_of_terminal π R D hk C κ _ hκ h1 hstep

/-- the contract predicate `IOP.KnowledgeSound` from the same premises; the extractor coins are
`Unit` (finite, nonempty) -/
theorem knowledgeSound_of_claimChain [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit) (hk : 0 < π.rounds)
    (C : (j : ℕ) → Stmt → Seq (ProofString Sym len) j → Seq Rand j → Bool) (κ : ℕ → Stmt → ℚ)
    (hlast : ∀ x pf ρ, C π.rounds x pf ρ = π.decision x pf ρ)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h1 : ∀ x (pf : Seq (ProofString Sym len) 1) (ρ : Seq Rand 0),
      ¬ R x (D x (pf ⟨0, Nat.succ_pos 0⟩)) → prob (fun r : Rand 1 => C 1 x pf (ρ.snoc r)) ≤ κ 1 x)
    (hstep : ∀ x n, n + 1 < π.rounds → ∀ (pf : Seq (ProofString Sym len) (n + 2)) (ρ : Seq Rand (n + 1)),
      C (n + 1) x (pf.take (n + 1) (Nat.le_succ _)) ρ = false →
        prob (fun r : Rand (n + 2) => C (n + 2) x pf (ρ.snoc r)) ≤ κ (n + 2) x) :
    π.KnowledgeSound R κ :=
  ⟨Unit, inferInstance, inferInstance, firstMessageExtractor π D hk, _,
    knowledgeSoundWith_of_claimChain π R D hk C κ hlast hκ h1 hstep⟩

end Lift

end IOPKnowledge.ClaimChain
