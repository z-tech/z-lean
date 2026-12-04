import IOPKnowledge.RoundReduction

/-!
# Generic partial claim reduction for sumcheck-style residual claims

**Claim reduction only.** This module contains no knowledge-soundness and no zero-knowledge
statement, and it has no "acceptance of the remaining transcript" premise. It certifies the
first `k ≤ n` rounds of an `n`-challenge sumcheck-style interaction on their own:

* `honest_preservation` (S04 / S06a): with the honest round functions as messages, every round
  check of the first `k` rounds passes and the residual (running) claim entering round `k` is the
  true residual.
* `adaptive_soundness` (S06b): for a **false** initial claim and **arbitrary, adaptive, causal**
  prover messages `ms` (the degree-`≤ d` check is part of the event), the fraction of challenge
  vectors `r : Fin n → F` for which all `k` round checks pass *and* the residual claim is true is
  at most `k * d / |F|` -- the sum of the local per-round errors.

Round `j` is a function of the challenge vector `r` that may depend only on `r i` for `i < j`
(`Causal`). `chal r j` is the `j`-th challenge, with the junk value `0` when `j ≥ n`; every use
below has `j < n`, so the junk value is never observed. The proof is the first-index argument:
if the claim is false at round `0` and true at round `k`, some `j < k` has a false claim entering
round `j` and a true claim leaving it; for each fixed other coordinates this forces the true round
function and the decoded message to agree at the `j`-th challenge while their endpoint sums differ,
so by `card_agree_le_of_endpoints` at most `d` values of that coordinate qualify. A fiber count and
a union bound over `j < k` finish.
-/

namespace IOPKnowledge.PartialReduction

open Polynomial Finset IOPKnowledge.RoundReduction

variable {F : Type*} [Field F] {n : ℕ}

/-- The `j`-th challenge of `r : Fin n → F`, with junk value `0` when `j ≥ n`. -/
def chal (r : Fin n → F) (j : ℕ) : F := if h : j < n then r ⟨j, h⟩ else 0

theorem chal_of_lt (r : Fin n → F) {j : ℕ} (h : j < n) : chal r j = r ⟨j, h⟩ := by
  simp only [chal, h, ↓reduceDIte]

/-- Round function `f j r` depends on the challenges `r i` with `i < j` only. -/
def Causal (f : ℕ → (Fin n → F) → F → F) : Prop :=
  ∀ (j : ℕ) (r r' : Fin n → F), (∀ i : Fin n, i.val < j → r i = r' i) → f j r = f j r'

/-- The claim entering round `j`, as computed by the verifier: `claim` at `j = 0`, otherwise the
previous message evaluated at the previous challenge. -/
def target (claim : F) (ms : ℕ → (Fin n → F) → F → F) (r : Fin n → F) (j : ℕ) : F :=
  if j = 0 then claim else ms (j - 1) r (chal r (j - 1))

/-- The true value entering round `j`: same shape as `target`, for the true round functions `tr`. -/
abbrev truth (trueClaim : F) (tr : ℕ → (Fin n → F) → F → F) (r : Fin n → F) (j : ℕ) : F :=
  target trueClaim tr r j

theorem target_zero (claim : F) (ms : ℕ → (Fin n → F) → F → F) (r : Fin n → F) :
    target claim ms r 0 = claim := by simp only [target, ↓reduceIte]

theorem target_succ (claim : F) (ms : ℕ → (Fin n → F) → F → F) (r : Fin n → F) (j : ℕ) :
    target claim ms r (j + 1) = ms j r (chal r j) := by
  simp only [target, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]

theorem truth_succ (trueClaim : F) (tr : ℕ → (Fin n → F) → F → F) (r : Fin n → F) (j : ℕ) :
    truth trueClaim tr r (j + 1) = tr j r (chal r j) := target_succ trueClaim tr r j

/-- The verifier check of round `j`: the message is a polynomial of degree `≤ d` and its endpoint
sum equals the claim entering round `j`. -/
def RoundCheck (d : ℕ) (claim : F) (ms : ℕ → (Fin n → F) → F → F) (r : Fin n → F) (j : ℕ) : Prop :=
  (∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, ms j r Y = p.eval Y) ∧
    ms j r 0 + ms j r 1 = target claim ms r j

/-- All verifier checks of rounds `j < k`. -/
def Checks (k d : ℕ) (claim : F) (ms : ℕ → (Fin n → F) → F → F) (r : Fin n → F) : Prop :=
  ∀ j < k, RoundCheck d claim ms r j

/-! ## S04 / S06a: honest preservation -/

/-- **Honest preservation (S04 / S06a).** If the true round functions `tr` have degree `≤ d` and
satisfy the endpoint identity `tr j r 0 + tr j r 1 = truth trueClaim tr r j` for rounds `j < k`,
then sending `ms = tr` passes all checks of rounds `< k` and the residual claim is the true
residual, for every challenge vector. (No causality is needed.) -/
theorem honest_preservation (k d : ℕ) (trueClaim : F) (tr : ℕ → (Fin n → F) → F → F)
    (hdeg : ∀ j < k, ∀ r : Fin n → F, ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, tr j r Y = p.eval Y)
    (hsum : ∀ j < k, ∀ r : Fin n → F, tr j r 0 + tr j r 1 = truth trueClaim tr r j)
    (r : Fin n → F) :
    Checks k d trueClaim tr r ∧ target trueClaim tr r k = truth trueClaim tr r k :=
  ⟨fun j hj => ⟨hdeg j hj r, hsum j hj r⟩, rfl⟩

/-- **Honest running claim (S04), canonical telescoping form.** Under the same endpoint hypotheses
the true running claim entering round `j + 1` (`j < k`) is the previous true round function at the
previous challenge, and it is the endpoint sum of the next one:
`tr (j+1) r 0 + tr (j+1) r 1 = tr j r (r j)`. -/
theorem honest_telescope (k : ℕ) (trueClaim : F) (tr : ℕ → (Fin n → F) → F → F)
    (hsum : ∀ j < k, ∀ r : Fin n → F, tr j r 0 + tr j r 1 = truth trueClaim tr r j)
    (r : Fin n → F) {j : ℕ} (hj : j + 1 < k) :
    tr (j + 1) r 0 + tr (j + 1) r 1 = tr j r (chal r j) := by
  rw [hsum (j + 1) hj r, truth_succ]

/-- **Residual after `k + 1` rounds (S04).** The honest residual claim is the last true round
function at the last challenge: `residual = tr k r (r k)`. -/
theorem honest_residual_succ (k d : ℕ) (trueClaim : F) (tr : ℕ → (Fin n → F) → F → F)
    (hdeg : ∀ j < k + 1, ∀ r : Fin n → F, ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, tr j r Y = p.eval Y)
    (hsum : ∀ j < k + 1, ∀ r : Fin n → F, tr j r 0 + tr j r 1 = truth trueClaim tr r j)
    (r : Fin n → F) :
    Checks (k + 1) d trueClaim tr r ∧ target trueClaim tr r (k + 1) = tr k r (chal r k) :=
  ⟨(honest_preservation (k + 1) d trueClaim tr hdeg hsum r).1, target_succ _ _ _ _⟩

/-! ## S06b: adaptive sum-of-local-errors bound -/

section Counting

variable [Fintype F] [DecidableEq F]

omit [Field F] in
/-- **Fiber counting.** If every line along coordinate `j` meets `T` in at most `d` points, then
`|T| ≤ d * |F| ^ m` (for `T ⊆ F^(m+1)`). -/
theorem card_le_of_fibers {m : ℕ} (T : Finset (Fin (m + 1) → F)) (j : Fin (m + 1)) (d : ℕ)
    (h : ∀ t : Fin m → F, (univ.filter fun a => Fin.insertNth j a t ∈ T).card ≤ d) :
    T.card ≤ d * Fintype.card F ^ m := by
  have hfib : ∀ t : Fin m → F, (T.filter fun r => Fin.removeNth j r = t).card ≤ d := by
    intro t
    refine le_trans (Finset.card_le_card_of_injOn (fun r => r j) ?_ ?_) (h t)
    · intro r hr
      simp only [coe_filter, Set.mem_ofPred_eq] at hr ⊢
      refine ⟨mem_univ _, ?_⟩
      have : Fin.insertNth j (r j) t = r := by
        rw [← hr.2]; exact Fin.insertNth_self_removeNth j r
      rw [this]; exact hr.1
    · intro r hr r' hr' hrr
      simp only [coe_filter] at hr hr'
      have e1 : Fin.insertNth j (r j) t = r := by
        rw [← hr.2]; exact Fin.insertNth_self_removeNth j r
      have e2 : Fin.insertNth j (r' j) t = r' := by
        rw [← hr'.2]; exact Fin.insertNth_self_removeNth j r'
      rw [← e1, ← e2]
      simp only [] at hrr
      rw [hrr]
  calc T.card
      = ∑ t : Fin m → F, (T.filter fun r => Fin.removeNth j r = t).card :=
        Finset.card_eq_sum_card_fiberwise (f := Fin.removeNth j) (fun _ _ => mem_univ _)
    _ ≤ ∑ _t : Fin m → F, d := Finset.sum_le_sum fun t _ => hfib t
    _ = d * Fintype.card F ^ m := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
        ring

/-- The same, for a coordinate `j : Fin n` of an arbitrary `n`-tuple (`n = m + 1`), with the line
through `r` written with `Function.update`. -/
theorem card_le_of_lines {n : ℕ} (T : Finset (Fin n → F)) (j : Fin n) (d : ℕ)
    (h : ∀ r : Fin n → F, (univ.filter fun a => Function.update r j a ∈ T).card ≤ d) :
    T.card ≤ d * Fintype.card F ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
  simp only [Nat.add_sub_cancel]
  refine card_le_of_fibers T j d fun t => ?_
  have := h (Fin.insertNth j 0 t)
  simpa only [Fin.update_insertNth] using this

end Counting

/-- Updating a coordinate `j ≥ j'` does not change `target`/`truth` at index `j' ≤ j` (for a causal
message family). -/
theorem target_update {claim : F} {ms : ℕ → (Fin n → F) → F → F} (hc : Causal ms)
    (r : Fin n → F) (j : Fin n) (a : F) {j' : ℕ} (hj' : j' ≤ j.val) :
    target claim ms (Function.update r j a) j' = target claim ms r j' := by
  rcases j' with _ | i
  · simp only [target_zero]
  · rw [target_succ, target_succ]
    have hi : i < j.val := by omega
    have hin : i < n := lt_trans hi j.isLt
    have hne : (⟨i, hin⟩ : Fin n) ≠ j := fun h => by
      have := congrArg Fin.val h; simp only at this; omega
    rw [chal_of_lt _ hin, chal_of_lt _ hin, Function.update_of_ne hne]
    refine congrFun (hc i _ r fun i' hi' => ?_) _
    exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega) _ _

open Classical in
/-- The one-round event `E_j`: round `j` passes its check, the claim entering round `j` is false
and the claim leaving it is true. -/
noncomputable def badSet (n j d : ℕ) (claim trueClaim : F) (ms tr : ℕ → (Fin n → F) → F → F)
    [Fintype F] : Finset (Fin n → F) :=
  univ.filter fun r => RoundCheck d claim ms r j ∧
    target claim ms r j ≠ truth trueClaim tr r j ∧
    target claim ms r (j + 1) = truth trueClaim tr r (j + 1)

/-- **Local round error.** For one round `j < n`, the event `E_j` has at most
`d * |F| ^ (n-1)` challenge vectors (probability `≤ d / |F|`). -/
theorem card_badSet_le [Fintype F] [DecidableEq F] {d : ℕ} {claim trueClaim : F}
    {ms tr : ℕ → (Fin n → F) → F → F} (hms : Causal ms) (htr : Causal tr)
    {j : ℕ} (hjn : j < n)
    (hdeg : ∀ r : Fin n → F, ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, tr j r Y = p.eval Y)
    (hsum : ∀ r : Fin n → F, tr j r 0 + tr j r 1 = truth trueClaim tr r j) :
    (badSet n j d claim trueClaim ms tr).card ≤ d * Fintype.card F ^ (n - 1) := by
  classical
  refine card_le_of_lines _ ⟨j, hjn⟩ d fun r => ?_
  by_cases hex : ∃ a, Function.update r ⟨j, hjn⟩ a ∈ badSet n j d claim trueClaim ms tr
  · obtain ⟨a0, ha0⟩ := hex
    set r0 := Function.update r ⟨j, hjn⟩ a0 with hr0
    have hline : ∀ a, Function.update r ⟨j, hjn⟩ a = Function.update r0 ⟨j, hjn⟩ a := by
      intro a; rw [hr0, Function.update_idem]
    simp only [hline]
    simp only [badSet, mem_filter, mem_univ, true_and] at ha0
    obtain ⟨⟨⟨p, hpd, hp⟩, hends⟩, hne, -⟩ := ha0
    -- the round-`j` functions do not depend on the `j`-th challenge
    have hcm : ∀ a, ms j (Function.update r0 ⟨j, hjn⟩ a) = ms j r0 := fun a =>
      hms j _ _ fun i hi => Function.update_of_ne
        (fun h => by have := congrArg Fin.val h; simp only at this; omega) _ _
    have hct : ∀ a, tr j (Function.update r0 ⟨j, hjn⟩ a) = tr j r0 := fun a =>
      htr j _ _ fun i hi => Function.update_of_ne
        (fun h => by have := congrArg Fin.val h; simp only at this; omega) _ _
    refine card_agree_le_of_endpoints (tr j r0) (ms j r0) d (hdeg r0) ⟨p, hpd, hp⟩ ?_
      (fun a => Function.update r0 ⟨j, hjn⟩ a ∈ badSet n j d claim trueClaim ms tr) ?_
    · rw [hsum r0, hends]; exact fun h => hne h.symm
    · intro a ha
      simp only [badSet, mem_filter, mem_univ, true_and] at ha
      obtain ⟨-, -, hleave⟩ := ha
      rw [target_succ claim ms, truth_succ trueClaim tr, hcm, hct, chal_of_lt _ hjn,
        Function.update_self] at hleave
      exact hleave.symm
  · have hex := not_exists.1 hex
    have : (univ.filter fun a => Function.update r ⟨j, hjn⟩ a ∈
        badSet n j d claim trueClaim ms tr) = ∅ := by
      ext a; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; exact hex a
    rw [this]; exact Nat.zero_le _

open Classical in
/-- **Adaptive soundness (S06b).** If the initial claim is false, then for *every* causal family
of decoded prover messages `ms` -- arbitrary and adaptive -- the fraction of challenge vectors
`r : Fin n → F` for which the degree-`≤ d` checks and endpoint checks of rounds `< k` all pass
**and** the residual claim entering round `k` equals the true residual is at most `k * d / |F|`.
The sum of the local per-round errors; no acceptance-of-rest premise, no knowledge-soundness or
zero-knowledge claim. -/
theorem adaptive_soundness [Fintype F] [DecidableEq F] (k d : ℕ) (hk : k ≤ n)
    {claim trueClaim : F} (hne : claim ≠ trueClaim)
    {ms tr : ℕ → (Fin n → F) → F → F} (hms : Causal ms) (htr : Causal tr)
    (hdeg : ∀ j < k, ∀ r : Fin n → F, ∃ p : F[X], p.natDegree ≤ d ∧ ∀ Y, tr j r Y = p.eval Y)
    (hsum : ∀ j < k, ∀ r : Fin n → F, tr j r 0 + tr j r 1 = truth trueClaim tr r j) :
    ((univ.filter fun r : Fin n → F =>
        Checks k d claim ms r ∧ target claim ms r k = truth trueClaim tr r k).card : ℚ) /
        (Fintype.card F : ℚ) ^ n ≤ (k : ℚ) * d / Fintype.card F := by
  classical
  -- the event is covered by the one-round events `E_j`, `j < k`
  have hcover : (univ.filter fun r : Fin n → F =>
        Checks k d claim ms r ∧ target claim ms r k = truth trueClaim tr r k) ⊆
      (range k).biUnion fun j => badSet n j d claim trueClaim ms tr := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨hchk, hlast⟩ := hr
    have hex : ∃ i, target claim ms r i = truth trueClaim tr r i := ⟨k, hlast⟩
    have hspec := Nat.find_spec hex
    have hne0 : Nat.find hex ≠ 0 := by
      intro h0
      have hspec' : target claim ms r 0 = target trueClaim tr r 0 := h0 ▸ hspec
      rw [target_zero, target_zero] at hspec'
      exact hne hspec'
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have hjk : j < k := by
      have : Nat.find hex ≤ k := Nat.find_min' hex hlast
      omega
    have hmin : ¬ target claim ms r j = truth trueClaim tr r j :=
      Nat.find_min hex (by omega)
    simp only [mem_biUnion, mem_range]
    refine ⟨j, hjk, ?_⟩
    simp only [badSet, mem_filter, mem_univ, true_and]
    exact ⟨hchk j hjk, hmin, by rw [hj] at hspec; exact hspec⟩
  have hcard : (univ.filter fun r : Fin n → F =>
        Checks k d claim ms r ∧ target claim ms r k = truth trueClaim tr r k).card ≤
      k * (d * Fintype.card F ^ (n - 1)) := by
    refine (card_le_card hcover).trans ((card_biUnion_le).trans ?_)
    calc ∑ j ∈ range k, (badSet n j d claim trueClaim ms tr).card
        ≤ ∑ _j ∈ range k, d * Fintype.card F ^ (n - 1) :=
          Finset.sum_le_sum fun j hj =>
            card_badSet_le hms htr (lt_of_lt_of_le (mem_range.1 hj) hk)
              (hdeg j (mem_range.1 hj)) (hsum j (mem_range.1 hj))
      _ = k * (d * Fintype.card F ^ (n - 1)) := by simp only [sum_const, card_range, smul_eq_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have : (univ.filter fun r : Fin n → F =>
        Checks 0 d claim ms r ∧ target claim ms r 0 = truth trueClaim tr r 0).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun r _ hr => hne ?_)
      simpa only [target_zero] using hr.2
    simp only [this, Nat.cast_zero, zero_div, Nat.cast_zero, zero_mul, le_refl]
  · have hn : 0 < n := lt_of_lt_of_le hkpos hk
    have hF : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have hpow : (Fintype.card F : ℚ) ^ n = Fintype.card F * (Fintype.card F : ℚ) ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [div_le_div_iff₀ (by positivity) hF, hpow]
    have hq : ((univ.filter fun r : Fin n → F =>
        Checks k d claim ms r ∧ target claim ms r k = truth trueClaim tr r k).card : ℚ) ≤
        k * (d * (Fintype.card F : ℚ) ^ (n - 1)) := by exact_mod_cast hcard
    calc _ ≤ (k * (d * (Fintype.card F : ℚ) ^ (n - 1))) * Fintype.card F :=
          mul_le_mul_of_nonneg_right hq hF.le
      _ = _ := by ring

end IOPKnowledge.PartialReduction
