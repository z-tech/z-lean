import IOPKnowledge.StepRule

/-!
# A chain of steps with different rules

`IOPKnowledge.PartialReduction.adaptive_soundness` bounds a run of identical rounds: every message
is a polynomial of degree `≤ d`, every check is `g 0 + g 1`, every challenge is a field element.
This module proves the same bound for a run whose steps differ: each step has its own object type,
its own challenge type, its own check and its own rule for the outgoing claim
(`IOPKnowledge.StepRule.Separates`). A univariate skip followed by Boolean rounds, or a code step
followed by polynomial rounds, is such a run.

**Scope.** The full run of all `n` steps only (no stopping after `k < n` steps). Claim reduction
only: no knowledge soundness, no zero knowledge, no acceptance of a later transcript.

* `Step Val`: one step, with claims in `Val`.
* `target`: the claim entering step `j`, as the verifier computes it.
* `Causal`: the object of step `j` depends on the challenges of earlier steps only.
* `sequence_soundness`: if the initial claim is false, then for every causal prover the fraction
  of challenge vectors on which every check passes and the final claim equals the true final
  value is at most `∑ j, err j / |Chal j|`.
* `sequence_soundness_prob`: the same, written with `IOPContract.prob`.

The proof is the first-index argument of `PartialReduction`. If the claim is false at the start and
true at the end, some step `j` has a false claim entering and a true claim leaving. With the other
challenges fixed, the true object and the prover's object of step `j` are fixed, valid and
distinct, so at most `err j` values of challenge `j` qualify. A count along coordinate `j` of the
product of challenge types and a union bound over `j` finish.
-/

namespace IOPKnowledge.StepSequence

open Finset IOPContract IOPKnowledge.StepRule

universe u v

/-- One step of a claim reduction with claims in `Val`. The prover sends an object; the verifier
accepts it if it is `valid` and its `sum` equals the claim entering the step, draws a uniform
challenge, and takes `next` of the object and the challenge as the claim leaving the step. `sep`
says the rule separates valid objects with error count `err`. -/
structure Step (Val : Type u) [DecidableEq Val] where
  /-- The objects the prover may send. -/
  Obj : Type v
  /-- The verifier's challenges. -/
  Chal : Type
  /-- There are finitely many challenges. -/
  [fintype : Fintype Chal]
  /-- There is at least one challenge. -/
  [nonempty : Nonempty Chal]
  /-- The objects the verifier accepts. -/
  valid : Obj → Prop
  /-- The quantity the verifier compares with the claim entering the step. -/
  sum : Obj → Val
  /-- The claim leaving the step. -/
  next : Obj → Chal → Val
  /-- The number of challenges on which two distinct valid objects may agree. -/
  err : ℕ
  /-- Two distinct valid objects give the same outgoing claim on at most `err` challenges. -/
  sep : Separates next valid err

attribute [instance] Step.fintype Step.nonempty

/-! ## Counting along one coordinate of a product -/

open Classical in
/-- **Counting along one coordinate.** `T` is a set of tuples in a product of finite types. If
every line along coordinate `j` meets `T` in at most `d` points, then
`|T| * |α j| ≤ d * |∏ i, α i|`. -/
theorem card_mul_le_of_lines {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)]
    (T : Finset (∀ i, α i)) (j : ι) (d : ℕ)
    (h : ∀ r : ∀ i, α i, (univ.filter fun a => Function.update r j a ∈ T).card ≤ d) :
    T.card * Fintype.card (α j) ≤ d * Fintype.card (∀ i, α i) := by
  -- swap the `j`-th coordinate of the tuple with the extra point
  let e : (∀ i, α i) × α j ≃ (∀ i, α i) × α j :=
    { toFun := fun z => (Function.update z.1 j z.2, z.1 j)
      invFun := fun z => (Function.update z.1 j z.2, z.1 j)
      left_inv := fun z => by
        simp only [Function.update_idem, Function.update_eq_self, Function.update_self]
      right_inv := fun z => by
        simp only [Function.update_idem, Function.update_eq_self, Function.update_self] }
  have h1 : (univ.filter fun z : (∀ i, α i) × α j => Function.update z.1 j z.2 ∈ T).card =
      T.card * Fintype.card (α j) := by
    rw [← card_univ (α := α j), ← card_product]
    refine card_equiv e fun z => ?_
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true, e, Equiv.coe_fn_mk]
  have h2 : (univ.filter fun z : (∀ i, α i) × α j => Function.update z.1 j z.2 ∈ T).card =
      ∑ r : ∀ i, α i, (univ.filter fun a => Function.update r j a ∈ T).card :=
    IOPKnowledge.Conditioning.FiberConditioning.card_filter_prod_eq_sum
      (fun r a => Function.update r j a ∈ T)
  rw [← h1, h2]
  calc ∑ r : ∀ i, α i, (univ.filter fun a => Function.update r j a ∈ T).card
      ≤ ∑ _r : ∀ i, α i, d := sum_le_sum fun r _ => h r
    _ = d * Fintype.card (∀ i, α i) := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-! ## The run -/

variable {Val : Type u} [DecidableEq Val] {n : ℕ} (steps : Fin n → Step.{u, v} Val)

/-- The challenge vectors of a run: one challenge for each step. -/
abbrev Coins : Type := ∀ j, (steps j).Chal

/-- The object of step `j` depends on the challenges of steps `i < j` only. -/
def Causal (f : ∀ j, Coins steps → (steps j).Obj) : Prop :=
  ∀ (j : Fin n) (r r' : Coins steps), (∀ i, i < j → r i = r' i) → f j r = f j r'

/-- The claim entering step `j`, as the verifier computes it: `claim` at `j = 0`, otherwise the
previous step's rule applied to the previous object and challenge. `target … n` is the claim
leaving the last step. For `j > n` the value is `claim`; it is never used. -/
def target (claim : Val) (f : ∀ j, Coins steps → (steps j).Obj) (r : Coins steps) : ℕ → Val
  | 0 => claim
  | j + 1 => if h : j < n then (steps ⟨j, h⟩).next (f ⟨j, h⟩ r) (r ⟨j, h⟩) else claim

/-- The claim entering the first step is the initial claim. -/
theorem target_zero (claim : Val) (f : ∀ j, Coins steps → (steps j).Obj) (r : Coins steps) :
    target steps claim f r 0 = claim := rfl

/-- The claim leaving step `j` is the step's rule applied to its object and its challenge. -/
theorem target_succ (claim : Val) (f : ∀ j, Coins steps → (steps j).Obj) (r : Coins steps)
    (j : Fin n) : target steps claim f r (j.val + 1) = (steps j).next (f j r) (r j) :=
  dif_pos j.isLt

/-- The verifier's checks of all steps: each object is valid and its checked quantity equals the
claim entering its step. -/
def Checks (claim : Val) (ms : ∀ j, Coins steps → (steps j).Obj) (r : Coins steps) : Prop :=
  ∀ j : Fin n, (steps j).valid (ms j r) ∧ (steps j).sum (ms j r) = target steps claim ms r j

/-- For a causal family, the claim entering step `j' ≤ j` does not depend on challenge `j`. -/
theorem target_update {claim : Val} {f : ∀ j, Coins steps → (steps j).Obj} (hc : Causal steps f)
    (r : Coins steps) (j : Fin n) (a : (steps j).Chal) {j' : ℕ} (hj' : j' ≤ j.val) :
    target steps claim f (Function.update r j a) j' = target steps claim f r j' := by
  rcases j' with _ | i
  · rfl
  · have hin : i < n := by omega
    have hne : (⟨i, hin⟩ : Fin n) ≠ j := fun h => by
      have := congrArg Fin.val h; simp only at this; omega
    rw [target_succ steps claim f _ ⟨i, hin⟩, target_succ steps claim f _ ⟨i, hin⟩,
      Function.update_of_ne hne]
    rw [hc ⟨i, hin⟩ (Function.update r j a) r fun i' hi' =>
      Function.update_of_ne (fun h => by rw [h] at hi'; exact absurd hi' (by
        simp only [Fin.lt_def, not_lt]; omega)) _ _]

open Classical in
/-- The event of step `j`: its check passes, the claim entering it is false and the claim leaving
it is true. -/
noncomputable def badSet (claim trueClaim : Val) (ms tr : ∀ j, Coins steps → (steps j).Obj)
    (j : Fin n) : Finset (Coins steps) :=
  univ.filter fun r => ((steps j).valid (ms j r) ∧
      (steps j).sum (ms j r) = target steps claim ms r j) ∧
    target steps claim ms r j ≠ target steps trueClaim tr r j ∧
    target steps claim ms r (j.val + 1) = target steps trueClaim tr r (j.val + 1)

/-- **Error of one step.** On every line along challenge `j`, the event of step `j` holds for at
most `err j` challenges, so it has probability at most `err j / |Chal j|`. -/
theorem card_badSet_mul_le {claim trueClaim : Val} {ms tr : ∀ j, Coins steps → (steps j).Obj}
    (hms : Causal steps ms) (htr : Causal steps tr)
    (hvalid : ∀ j r, (steps j).valid (tr j r))
    (hsum : ∀ (j : Fin n) r, (steps j).sum (tr j r) = target steps trueClaim tr r j) (j : Fin n) :
    (badSet steps claim trueClaim ms tr j).card * Fintype.card (steps j).Chal ≤
      (steps j).err * Fintype.card (Coins steps) := by
  classical
  refine card_mul_le_of_lines (α := fun i => (steps i).Chal) _ j _ fun r => ?_
  -- the objects of step `j` and the claim entering it do not depend on challenge `j`
  have hcm : ∀ a, ms j (Function.update r j a) = ms j r := fun a =>
    hms j _ _ fun i hi => Function.update_of_ne (ne_of_lt hi) _ _
  have hct : ∀ a, tr j (Function.update r j a) = tr j r := fun a =>
    htr j _ _ fun i hi => Function.update_of_ne (ne_of_lt hi) _ _
  by_cases hex : ∃ a, Function.update r j a ∈ badSet steps claim trueClaim ms tr j
  · obtain ⟨a0, ha0⟩ := hex
    simp only [badSet, mem_filter, mem_univ, true_and] at ha0
    obtain ⟨⟨hv, hs⟩, hne, -⟩ := ha0
    rw [hcm] at hv hs
    rw [target_update steps hms r j a0 le_rfl] at hs hne
    rw [target_update steps htr r j a0 le_rfl, ← hsum j r, ← hs] at hne
    refine le_trans (card_le_card fun a ha => ?_)
      ((steps j).sep (ms j r) (tr j r) hv (hvalid j r) fun h => hne (congrArg _ h))
    simp only [badSet, mem_filter, mem_univ, true_and] at ha ⊢
    obtain ⟨-, -, hleave⟩ := ha
    rw [target_succ, target_succ, hcm, hct, Function.update_self] at hleave
    exact hleave
  · have hex := not_exists.1 hex
    have : (univ.filter fun a => Function.update r j a ∈
        badSet steps claim trueClaim ms tr j) = ∅ := by
      ext a; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; exact hex a
    rw [this]; exact Nat.zero_le _

open Classical in
/-- **Soundness of a chain of different steps.** The initial claim is false (`claim ≠ trueClaim`).
The true objects `tr` are causal, valid, and form a chain: the checked quantity of `tr j` is the
true claim entering step `j`. The prover's objects `ms` are causal and otherwise arbitrary. Then
the fraction of challenge vectors on which every check passes **and** the claim leaving the last
step equals its true value is at most `∑ j, err j / |Chal j|`. Full run of all `n` steps. -/
theorem sequence_soundness {claim trueClaim : Val} (hne : claim ≠ trueClaim)
    {ms tr : ∀ j, Coins steps → (steps j).Obj} (hms : Causal steps ms) (htr : Causal steps tr)
    (hvalid : ∀ j r, (steps j).valid (tr j r))
    (hsum : ∀ (j : Fin n) r, (steps j).sum (tr j r) = target steps trueClaim tr r j) :
    ((univ.filter fun r : Coins steps => Checks steps claim ms r ∧
        target steps claim ms r n = target steps trueClaim tr r n).card : ℚ) /
        Fintype.card (Coins steps) ≤
      ∑ j, ((steps j).err : ℚ) / Fintype.card (steps j).Chal := by
  -- the event is covered by the events of the single steps
  have hcover : (univ.filter fun r : Coins steps => Checks steps claim ms r ∧
        target steps claim ms r n = target steps trueClaim tr r n) ⊆
      univ.biUnion fun j => badSet steps claim trueClaim ms tr j := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨hchk, hlast⟩ := hr
    have hex : ∃ i, target steps claim ms r i = target steps trueClaim tr r i := ⟨n, hlast⟩
    have hspec := Nat.find_spec hex
    have hne0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hspec
      exact hne hspec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have hjn : j < n := by
      have : Nat.find hex ≤ n := Nat.find_min' hex hlast
      omega
    have hmin : ¬ target steps claim ms r j = target steps trueClaim tr r j :=
      Nat.find_min hex (by omega)
    simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨⟨j, hjn⟩, ?_⟩
    simp only [badSet, mem_filter, mem_univ, true_and]
    exact ⟨hchk ⟨j, hjn⟩, hmin, by rw [hj] at hspec; exact hspec⟩
  have hN : (0 : ℚ) < Fintype.card (Coins steps) := by exact_mod_cast Fintype.card_pos
  have hstep : ∀ j : Fin n, ((badSet steps claim trueClaim ms tr j).card : ℚ) /
      Fintype.card (Coins steps) ≤ ((steps j).err : ℚ) / Fintype.card (steps j).Chal := by
    intro j
    have hC : (0 : ℚ) < Fintype.card (steps j).Chal := by exact_mod_cast Fintype.card_pos
    rw [div_le_div_iff₀ hN hC]
    exact_mod_cast card_badSet_mul_le steps hms htr hvalid hsum j
  have hcard : ((univ.filter fun r : Coins steps => Checks steps claim ms r ∧
        target steps claim ms r n = target steps trueClaim tr r n).card : ℚ) ≤
      ∑ j, ((badSet steps claim trueClaim ms tr j).card : ℚ) := by
    exact_mod_cast (card_le_card hcover).trans card_biUnion_le
  calc _ ≤ (∑ j, ((badSet steps claim trueClaim ms tr j).card : ℚ)) /
        Fintype.card (Coins steps) := div_le_div_of_nonneg_right hcard hN.le
    _ = ∑ j, ((badSet steps claim trueClaim ms tr j).card : ℚ) / Fintype.card (Coins steps) :=
        by simp only [div_eq_mul_inv, sum_mul]
    _ ≤ _ := sum_le_sum fun j _ => hstep j

open Classical in
/-- **Soundness of a chain of different steps, with `prob`.** The statement of
`sequence_soundness` as a probability over a uniform challenge vector. -/
theorem sequence_soundness_prob {claim trueClaim : Val} (hne : claim ≠ trueClaim)
    {ms tr : ∀ j, Coins steps → (steps j).Obj} (hms : Causal steps ms) (htr : Causal steps tr)
    (hvalid : ∀ j r, (steps j).valid (tr j r))
    (hsum : ∀ (j : Fin n) r, (steps j).sum (tr j r) = target steps trueClaim tr r j) :
    prob (fun r : Coins steps => decide (Checks steps claim ms r ∧
        target steps claim ms r n = target steps trueClaim tr r n)) ≤
      ∑ j, ((steps j).err : ℚ) / Fintype.card (steps j).Chal := by
  have h := sequence_soundness steps hne hms htr hvalid hsum
  rw [IOPKnowledge.Conditioning.prob_fiber_eq]
  simp only [decide_eq_true_eq]
  exact h

end IOPKnowledge.StepSequence
