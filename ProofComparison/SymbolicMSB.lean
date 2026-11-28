import SumcheckProtocol.Properties.MultilinearProverBridge
import SumcheckProtocol.Properties.EvalRef.Basic

/-!
# MSB-native symbolic correctness of LinearTimeSC (comparison only)

A direct symbolic proof of `MultilinearProver.multi_round_correctness` that does
not go through the evaluation-form reference `refEval`. It follows the original
proof (round-0 message, `fold_correctness`, induction with
`honestProver_substRound0_bridge`), but works natively in MSB order: the
high/low halves of a table are `consIdx 0` / `consIdx 1`
(`boolPoint_msb_consIdx`), and the `[0,1]` sum is an MSB `Fin (2^m)` sum
(`sumOverDomainRecursive_bool_msb`), so no LSB↔MSB bit reversal is needed.
Shared index lemmas come from `Properties/EvalRef/Basic.lean`.
-/

namespace ProofComparison

open SumcheckProtocol SumcheckProtocol.MultilinearProver SumcheckProtocol.EvalRef

variable {𝔽 : Type} [Field 𝔽]

theorem boolPoint_msb_low {n : ℕ} (k : Fin (2 ^ n)) (h : k.val < 2 ^ (n + 1)) :
    boolPoint_msb (𝔽 := 𝔽) (⟨k.val, h⟩ : Fin (2 ^ (n + 1))) = Fin.cons 0 (boolPoint_msb k) := by
  rw [show (0 : 𝔽) = bitVal 0 from rfl, ← boolPoint_msb_consIdx]
  exact congrArg _ (Fin.ext (by simp [consIdx, catIdx]))

theorem boolPoint_msb_high {n : ℕ} (k : Fin (2 ^ n)) (h : 2 ^ n + k.val < 2 ^ (n + 1)) :
    boolPoint_msb (𝔽 := 𝔽) (⟨2 ^ n + k.val, h⟩ : Fin (2 ^ (n + 1)))
      = Fin.cons 1 (boolPoint_msb k) := by
  rw [show (1 : 𝔽) = bitVal 1 from rfl, ← boolPoint_msb_consIdx]
  exact congrArg _ (Fin.ext (by simp [consIdx, catIdx]))

theorem honest_round0 [DecidableEq 𝔽] {n : ℕ} (p : CPoly.CMvPolynomial (n + 1) 𝔽) (c : 𝔽)
    (r : Fin 0 → 𝔽) :
    honestProverMessageEvalsAt [(0 : 𝔽), 1] p 0 r c
      = ∑ k : Fin (2 ^ n), p.eval (Fin.cons c (boolPoint_msb k)) := by
  unfold honestProverMessageEvalsAt residualSumWithOpenVars
  rw [sumOverDomainRecursive_bool_msb]
  refine Finset.sum_congr rfl fun k _ => congrArg (CPoly.CMvPolynomial.eval · p) ?_
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  convert Fin.addCases_right (motive := fun _ => 𝔽) (left := Fin.snoc r c)
    (right := boolPoint_msb k) (i : Fin (numOpenVars (0 : Fin (n + 1)))) using 2
  · unfold addCasesFun
    congr 1
    exact Fin.ext (show i.val + 1 = 0 + 1 + i.val by omega)
  · rfl

theorem compute_correctness_msb [DecidableEq 𝔽] {n : ℕ} (p : CPoly.CMvPolynomial (n + 1) 𝔽) (r : Fin 0 → 𝔽) :
    computeS0S1_msb (toEvalTable p)
      = (honestProverMessageEvalsAt [(0 : 𝔽), 1] p 0 r 0,
         honestProverMessageEvalsAt [(0 : 𝔽), 1] p 0 r 1) := by
  rw [computeS0S1_msb_succ_def, honest_round0, honest_round0]
  simp only [getElem_toEvalTable, boolPoint_msb_low, boolPoint_msb_high]

theorem fold_correctness_msb [BEq 𝔽] [LawfulBEq 𝔽] {n : ℕ} (w : 𝔽) (p : CPoly.CMvPolynomial (n + 1) 𝔽)
    (hp : CPoly.CMvPolynomial.degreeOf 0 p ≤ 1) :
    toEvalTable (CPoly.substRound0 w p) = fold_msb_succ w (toEvalTable p) := by
  have key : ∀ k : Fin (2 ^ n),
      (toEvalTable (CPoly.substRound0 w p))[k] = (fold_msb_succ w (toEvalTable p))[k] := fun k => by
    rw [getElem_toEvalTable, CPoly.eval_substRound0_multilinear _ _ _ hp, getElem_fold_msb_succ]
    simp only [getElem_toEvalTable, boolPoint_msb_low, boolPoint_msb_high]
    ring
  exact Vector.ext fun k hk => key ⟨k, hk⟩

/-- Transcript form, by induction on `n`. -/
theorem multilinearProverEvalForm_toEvalTable [DecidableEq 𝔽] [BEq 𝔽] [LawfulBEq 𝔽] :
    ∀ {n : ℕ} (ch : Fin n → 𝔽) (p : CPoly.CMvPolynomial n 𝔽)
      (_hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1),
      multilinearProverEvalForm ch (toEvalTable p)
        = List.ofFn fun i => (honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 0,
            honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf ch i) 1)
  | 0, _, _, _ => rfl
  | n + 1, ch, p, hp => by
      rw [multilinearProverEvalForm, ← fold_correctness_msb _ p (hp 0),
        multilinearProverEvalForm_toEvalTable _ _ (substRound0_preserves_multilinear _ p hp),
        compute_correctness_msb p (prefixOf ch 0), List.ofFn_succ]
      congr 1
      refine congrArg List.ofFn (funext fun i => ?_)
      rw [prefixOf_succ, honestProver_substRound0_bridge, honestProver_substRound0_bridge]
      rfl

/-- `MultilinearProver.multi_round_correctness`, same statement, MSB-native proof. -/
theorem multi_round_correctness_msb [DecidableEq 𝔽] [BEq 𝔽] [LawfulBEq 𝔽] {n : ℕ}
    (challenges : Fin n → 𝔽)
    (p : CPoly.CMvPolynomial n 𝔽)
    (hp_ml : ∀ i : Fin n, CPoly.CMvPolynomial.degreeOf i p ≤ 1) :
    ∀ (i : Fin n) (hi : i.val < (multilinearProverEvalForm challenges
        (toEvalTable (𝔽 := 𝔽) p)).length),
      (multilinearProverEvalForm challenges (toEvalTable (𝔽 := 𝔽) p))[i.val]'hi
        = ( honestProverMessageEvalsAt [(0 : 𝔽), 1] p i
              (fun j : Fin i.val =>
                challenges ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt)⟩) 0,
            honestProverMessageEvalsAt [(0 : 𝔽), 1] p i
              (fun j : Fin i.val =>
                challenges ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt i.isLt)⟩) 1 ) := by
  intro i hi
  simp only [multilinearProverEvalForm_toEvalTable challenges p hp_ml, List.getElem_ofFn]
  rfl

end ProofComparison
