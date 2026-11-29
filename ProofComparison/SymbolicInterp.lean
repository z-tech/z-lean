import SumcheckProtocol.Properties.EvalRef.Interpolation
import SumcheckProtocol.Properties.MultilinearProver
import SumcheckProtocol.Properties.Lemmas.Hypercube
import SumcheckProtocol.Src.EvalForm

/-!
# S2: direct symbolic correctness of LinearTimeSC via interpolation (comparison only)

A proof of `MultilinearProver.multi_round_correctness` that uses neither
`substRound0` nor the evaluation-form reference `refTranscript`. The polynomial
`p` stays fixed; the prover state after the prefix `r` satisfies the invariant

    t[c] = p(r, c)      for every remaining Boolean assignment `c`.

One fold step preserves it because `p` is affine in each coordinate
(`eval_snoc_affine`), which follows from `eval_eq_sum_chi`: the weight
`χ_a(r, w, y)` contains the single factor `eq(w, a_j)`, and `eq(·, b)` is affine.
The round message is the `[0,1]`-sum of `p(r, b, ·)` by the invariant.
-/

namespace ProofComparison.Interp

open SumcheckProtocol SumcheckProtocol.MultilinearProver SumcheckProtocol.EvalRef

/-- The point `(r, y) ∈ 𝔽^n`. -/
abbrev pt {α : Type*} {j m n : ℕ} (h : j + m = n) (r : Fin j → α) (y : Fin m → α) : Fin n → α :=
  fun i => Fin.append r y (Fin.cast h.symm i)

theorem pt_snoc {α : Type*} {j m n : ℕ} (h : j + 1 + m = n) (h' : j + (m + 1) = n)
    (r : Fin j → α) (x : α) (y : Fin m → α) : pt h (Fin.snoc r x) y = pt h' r (Fin.cons x y) := by
  funext i
  simp only [pt, Fin.append_left_snoc]
  rfl

theorem eqf_affine {𝔽 : Type*} [CommRing 𝔽] (w x : 𝔽) :
    eqf w x = (1 - w) * eqf 0 x + w * eqf 1 x := by
  simp only [eqf]; ring

variable {𝔽 : Type} [Field 𝔽]

/-- `p` is affine in each coordinate: the folding identity, from `eval_eq_sum_chi`. -/
theorem eval_snoc_affine {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) {j m : ℕ} (h : j + 1 + m = n)
    (r : Fin j → 𝔽) (y : Fin m → 𝔽) (w : 𝔽) :
    p.eval (pt h (Fin.snoc r w) y)
      = (1 - w) * p.eval (pt h (Fin.snoc r 0) y) + w * p.eval (pt h (Fin.snoc r 1) y) := by
  rw [eval_eq_sum_chi p hp (pt h _ y), eval_eq_sum_chi p hp (pt h _ y),
    eval_eq_sum_chi p hp (pt h _ y)]
  simp only [sum_catIdx h, chi_catIdx, sum_snocIdx (fun A => ∑ C, chi (Fin.snoc r _) A * _ * _),
    chi_snocIdx, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [eqf_affine w]
  ring

variable [DecidableEq 𝔽]

theorem honest_congr {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽) {i i' : Fin n} (e : i = i')
    (ch : Fin i.val → 𝔽) (ch' : Fin i'.val → 𝔽)
    (hch : ∀ k : Fin i.val, ch k = ch' (Fin.cast (by rw [e]) k)) (c : 𝔽) :
    honestProverMessageEvalsAt [(0 : 𝔽), 1] p i ch c
      = honestProverMessageEvalsAt [(0 : 𝔽), 1] p i' ch' c := by
  subst e
  exact congrArg (honestProverMessageEvalsAt [(0 : 𝔽), 1] p i · c) (funext hch)

/-- The round message under the invariant `t[c] = p(r, c)`. -/
theorem computeS0S1_msb_invariant {n j m : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (h : j + (m + 1) = n) (hj : j < n) (r : Fin j → 𝔽) (t : EvalTable (m + 1) 𝔽)
    (ht : ∀ c, t[c] = p.eval (pt h r (boolPoint_msb c))) :
    computeS0S1_msb t
      = (honestProverMessageEvalsAt [(0 : 𝔽), 1] p ⟨j, hj⟩ r 0,
         honestProverMessageEvalsAt [(0 : 𝔽), 1] p ⟨j, hj⟩ r 1) := by
  have hm : numOpenVars (⟨j, hj⟩ : Fin n) = m := by simp [numOpenVars]; omega
  have key : ∀ b : Fin 2, honestProverMessageEvalsAt [(0 : 𝔽), 1] p ⟨j, hj⟩ r (bitVal b)
      = ∑ k : Fin (2 ^ m), t[consIdx b k] := fun b => by
    unfold honestProverMessageEvalsAt residualSumWithOpenVars
    rw [sum_over_domain_recursive_cast _ _ _ hm, sumOverDomainRecursive_bool_msb]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ht, boolPoint_msb_consIdx, ← pt_snoc (by omega) h]
    exact congrArg (CPoly.CMvPolynomial.eval · p) (funext fun i =>
      congrFun (Fin.append_cast_right (Fin.snoc r (bitVal b)) (boolPoint_msb k) _ hm) _)
  have k0 := key 0
  have k1 := key 1
  rw [bitVal_zero] at k0
  rw [bitVal_one] at k1
  rw [computeS0S1_msb_succ_def, k0, k1]
  congr 1; exact Finset.sum_congr rfl fun k _ => congrArg (fun c : Fin (2 ^ (m + 1)) => t[c])
    (Fin.ext (by simp [consIdx, catIdx]))

omit [DecidableEq 𝔽] in
/-- One fold with `w` turns the invariant at prefix `r` into the invariant at `r ++ [w]`. -/
theorem fold_invariant {n j m : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) (h : j + (m + 1) = n)
    (h' : j + 1 + m = n) (r : Fin j → 𝔽) (t : EvalTable (m + 1) 𝔽)
    (ht : ∀ c, t[c] = p.eval (pt h r (boolPoint_msb c))) (w : 𝔽) (c : Fin (2 ^ m)) :
    (fold_msb_succ w t)[c] = p.eval (pt h' (Fin.snoc r w) (boolPoint_msb c)) := by
  have hb0 : ∀ hc, boolPoint_msb (𝔽 := 𝔽) (⟨c.val, hc⟩ : Fin (2 ^ (m + 1)))
      = Fin.cons 0 (boolPoint_msb c) := fun hc => by
    rw [← bitVal_zero, ← boolPoint_msb_consIdx]
    exact congrArg _ (Fin.ext (by simp [consIdx, catIdx]))
  have hb1 : ∀ hc, boolPoint_msb (𝔽 := 𝔽) (⟨2 ^ m + c.val, hc⟩ : Fin (2 ^ (m + 1)))
      = Fin.cons 1 (boolPoint_msb c) := fun hc => by
    rw [show (1 : 𝔽) = bitVal 1 from rfl, ← boolPoint_msb_consIdx]
    exact congrArg _ (Fin.ext (by simp [consIdx, catIdx]))
  rw [getElem_fold_msb_succ]
  simp only [ht, hb0, hb1]
  rw [eval_snoc_affine p hp h', pt_snoc h' h, pt_snoc h' h]
  ring

theorem multilinearProverEvalForm_invariant {n : ℕ} (p : CPoly.CMvPolynomial n 𝔽)
    (hp : ∀ i, CPoly.CMvPolynomial.degreeOf i p ≤ 1) :
    ∀ {m : ℕ} (t : EvalTable m 𝔽) {j : ℕ} (h : j + m = n) (r : Fin j → 𝔽) (ch : Fin m → 𝔽),
      (∀ c, t[c] = p.eval (pt h r (boolPoint_msb c))) →
      multilinearProverEvalForm ch t = List.ofFn fun i : Fin m =>
        (honestProverMessageEvalsAt [(0 : 𝔽), 1] p ⟨j + i.val, by omega⟩
            (Fin.append r (prefixOf ch i)) 0,
         honestProverMessageEvalsAt [(0 : 𝔽), 1] p ⟨j + i.val, by omega⟩
            (Fin.append r (prefixOf ch i)) 1)
  | 0, _, _, _, _, _, _ => rfl
  | m + 1, t, j, h, r, ch, ht => by
      rw [multilinearProverEvalForm, List.ofFn_succ, multilinearProverEvalForm_invariant p hp
        (fold_msb_succ _ t) (by omega) (Fin.snoc r (ch ⟨0, Nat.succ_pos m⟩)) _
        (fold_invariant p hp h (by omega) r t ht _), computeS0S1_msb_invariant p h (by omega) r t ht]
      congr 1
      · refine Prod.ext ?_ ?_ <;>
        exact honest_congr p (Fin.ext rfl) _ _
          (fun k => by rw [Fin.append_right_nil r (prefixOf ch 0) rfl]; rfl) _
      · refine congrArg List.ofFn (funext fun i => Prod.ext ?_ ?_) <;>
        · refine honest_congr p (Fin.ext (by simp; omega)) _ _ (fun k => ?_) _
          rw [prefixOf_succ, Fin.append_left_snoc]
          rfl

/-- `MultilinearProver.multi_round_correctness`, same statement; no `substRound0`,
no `refTranscript`. -/
theorem multi_round_correctness_interp [BEq 𝔽] [LawfulBEq 𝔽] {n : ℕ}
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
  have hinv : ∀ c, (toEvalTable p)[c] = p.eval (pt (Nat.zero_add n) Fin.elim0 (boolPoint_msb c)) :=
    fun c => by
      rw [getElem_toEvalTable]
      exact congrArg (CPoly.CMvPolynomial.eval · p) (funext fun k =>
        (congrFun (Fin.elim0_append (boolPoint_msb (𝔽 := 𝔽) c)) (Fin.cast (by omega) k)).symm)
  have hL := multilinearProverEvalForm_invariant p hp_ml (toEvalTable p) (Nat.zero_add n)
    Fin.elim0 challenges hinv
  simp only [hL, List.getElem_ofFn]
  have hch : ∀ c : 𝔽, honestProverMessageEvalsAt [(0 : 𝔽), 1] p ⟨0 + i.val, by omega⟩
      (Fin.append Fin.elim0 (prefixOf challenges ⟨i.val, by omega⟩)) c
      = honestProverMessageEvalsAt [(0 : 𝔽), 1] p i (prefixOf challenges i) c := fun c =>
    honest_congr p (Fin.ext (Nat.zero_add _)) _ _ (fun k => by
      rw [Fin.elim0_append]
      rfl) c
  exact Prod.ext (hch 0) (hch 1)

end ProofComparison.Interp
