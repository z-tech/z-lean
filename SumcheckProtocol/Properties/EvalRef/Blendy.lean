import SumcheckProtocol.Properties.EvalRef.Streaming
import SumcheckProtocol.Properties.EvalRef.PartialEval
import SumcheckProtocol.Src.BlendyProver

/-!
# BlendySC against the evaluation-form reference

1. Sequential Lagrange weights (§4.1): `lagSum_spec` (shared with LogSpaceSC).
2. AUX (§4.2): `AUX = Σ_{b3} B_{r1}(f)(·, b3)` (`blendyAux_getElem`), the partial
   evaluation at the previous stages' challenges, marginalized over later stages.
3. Prefix sums (§4.2): `PS[lo + B] - PS[lo] = Σ_{e<B} x[lo+e]` (`prefixSums_block`).
4. Lagrange table update (§4.4 step 2(f)): `lagUpdate_chi`.
5. Round message (§4.3 eq. (1)): a block of `AUX` is a marginal of `B_{r1} f`, and
   `B_{r2}(B_{r1} f) = B_{r1 ++ r2} f` (`partialEval_partialEval`), so the message
   is the reference message for all previous challenges (`blendyMessage_eq`);
   rounds within a stage (`blendyStage_eq`) and stages (`blendyRounds_eq`) compose
   by induction.

Main result: `blendyProver_eq_refTranscript` for every partition `stages.sum = n`.
-/

namespace SumcheckProtocol.EvalRef

open SumcheckProtocol.MultilinearProver

variable {𝔽 : Type*} [CommRing 𝔽]

/-! ### 2. AUX table -/

theorem blendyAux_getElem {P L Q n : ℕ} (f : Fin (2 ^ n) → 𝔽) (h : P + (L + Q) = n)
    (r1 : Fin P → 𝔽) (k : ℕ) (hk : k < 2 ^ L) :
    (blendyAux f h r1)[k] = ∑ b3, partialEval h r1 f (catIdx rfl ⟨k, hk⟩ b3) := by
  rw [blendyAux, lagSum_spec (fun aux : Vector 𝔽 (2 ^ L) => aux[k]) r1 1 _
    (fun b1 => ∑ b3, f (auxIdx h b1 ⟨k, hk⟩ b3))
    (fun s a v => by simp only [Vector.getElem_ofFn, Fin.getElem_fin, loopSum_eq, smul_eq_mul])]
  simp only [Vector.getElem_replicate, zero_add, one_mul, smul_eq_mul, Finset.mul_sum,
    partialEval, auxIdx]
  exact Finset.sum_comm

/-! ### 3. Prefix sums -/

theorem prefixSums_getElem {N : ℕ} (x : Vector 𝔽 N) :
    ∀ (i : ℕ) (hi : i < N + 1),
      (prefixSums x)[i] = ∑ k ∈ Finset.range i, if hk : k < N then x[k] else 0
  | 0, _ => by rw [prefixSums, Vector.getElem_scanl_zero]; simp
  | i + 1, hi => by
      rw [prefixSums, Vector.getElem_succ_scanl, ← prefixSums, prefixSums_getElem x i (by omega),
        Finset.sum_range_succ]
      simp only [show i < N by omega, ↓reduceDIte]

/-- Range query: `PS[lo + B] - PS[lo] = Σ_{e < B} x[lo + e]`. -/
theorem prefixSums_block {N : ℕ} (x : Vector 𝔽 N) (lo B : ℕ) (h : lo + B ≤ N) :
    (prefixSums x)[lo + B]'(by omega) - (prefixSums x)[lo]'(by omega)
      = ∑ e : Fin B, x[lo + e.val]'(by omega) := by
  rw [prefixSums_getElem, prefixSums_getElem, Finset.sum_range_add, add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun e => if hk : lo + e < N then x[lo + e] else 0)]
  exact Finset.sum_congr rfl fun e _ => by simp only [show lo + e.val < N by omega, ↓reduceDIte]

/-! ### 4. Within-stage Lagrange update -/

theorem lagUpdate_chi {j : ℕ} (r : Fin j → 𝔽) (w : 𝔽) :
    lagUpdate (Vector.ofFn (chi r)) w = Vector.ofFn (chi (Fin.snoc r w)) := by
  ext i hi
  have hidx : (⟨i, hi⟩ : Fin (2 ^ (j + 1)))
      = snocIdx ⟨i / 2, half_lt_two_pow ⟨i, hi⟩⟩ ⟨i % 2, Nat.mod_lt _ (by norm_num)⟩ :=
    Fin.ext (by simp only [snocIdx, catIdx, pairIdx_val]; omega)
  simp only [lagUpdate, Vector.getElem_ofFn]
  rw [show chi (Fin.snoc r w) ⟨i, hi⟩ = chi (Fin.snoc r w) (snocIdx _ _) from congrArg _ hidx,
    chi_snocIdx]
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;>
  · simp only [h2, Fin.zero_eta, Fin.mk_one, eqf_bitVal_zero, eqf_bitVal_one]
    simp

/-! ### 5. Round messages and composition -/

/-- §4.3 eq. (1): a stage round message from `PS` and the Lagrange table is the
reference message for the challenges of previous stages and of this stage. -/
theorem blendyMessage_eq {P L Q n j E : ℕ} (f : Fin (2 ^ n) → 𝔽) (h : P + (L + Q) = n)
    (hL : j + 1 + E = L) (hg : P + j + 1 + (E + Q) = n) (r1 : Fin P → 𝔽) (r2 : Fin j → 𝔽) :
    blendyMessage (prefixSums (blendyAux f h r1)) hL (Vector.ofFn (chi r2))
      = (refEval f hg (Fin.append r1 r2) 0, refEval f hg (Fin.append r1 r2) 1) := by
  subst hL
  have hcomp := partialEval_partialEval h (show j + (E + Q + 1) = j + 1 + E + Q by omega) rfl
    (by omega) r1 r2 f
  simp only [Fin.cast_eq_self] at hcomp
  have key : ∀ b : Fin 2, (loopSum (2 ^ j) fun a => (Vector.ofFn (chi r2))[a] *
      ((prefixSums (blendyAux f h r1))[2 ^ E * (2 * a.val + b.val) + 2 ^ E]'(by
          have := block_le (E := E) rfl a b; omega)
        - (prefixSums (blendyAux f h r1))[2 ^ E * (2 * a.val + b.val)]'(by
          have := block_le (E := E) rfl a b; have := Nat.two_pow_pos E; omega)))
      = refEval f hg (Fin.append r1 r2) b := by
    intro b
    rw [refEval_eq_partialEval _ hg (by omega), ← hcomp]
    simp only [loopSum_eq, Vector.getElem_ofFn, Fin.getElem_fin, Fin.eta,
      prefixSums_block _ _ _ (block_le (E := E) rfl _ b), blendyAux_getElem, partialEval,
      sum_catIdx (M := 𝔽) (rfl : E + Q = E + Q), Finset.mul_sum]
    symm
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b3 _ =>
      Finset.sum_congr rfl fun b1 _ => ?_
    rw [show catIdx (p := j) (q := E + Q + 1) (by omega) a (consIdx b (catIdx rfl e b3))
        = catIdx rfl ⟨2 ^ E * (2 * a.val + b.val) + e.val, by
          have := block_le (E := E) rfl a b; omega⟩ b3 from
      Fin.ext (by simp only [catIdx, consIdx, pairIdx_val]; ring)]
  exact Prod.ext (key 0) (key 1)

/-- Reference message of global round `g`. -/
abbrev refAt {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) (g : ℕ) (hg : g < n) : 𝔽 × 𝔽 :=
  refMessage f ⟨g, hg⟩ (prefixOf ch ⟨g, hg⟩)

theorem refAt_congr {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) {g g' : ℕ} (hg : g < n)
    (hg' : g' < n) (e : g = g') : refAt f ch g hg = refAt f ch g' hg' := by
  subst e; rfl

/-- Composition of the rounds of one stage. -/
theorem blendyStage_eq {P L Q n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽)
    (h : P + (L + Q) = n) :
    ∀ (j e : ℕ) (hL : j + e = L) (hn : P + L ≤ n),
      blendyStage (prefixSums (blendyAux f h fun i : Fin P => ch ⟨i.val, by omega⟩)) ch P j e hL hn
          (Vector.ofFn (chi fun i : Fin j => ch ⟨P + i.val, by omega⟩))
        = List.ofFn fun k : Fin e => refAt f ch (P + j + k.val) (by omega)
  | _, 0, _, _ => rfl
  | j, e + 1, hL, hn => by
      have hsnoc : (Fin.snoc (fun i : Fin j => ch ⟨P + i.val, by omega⟩) (ch ⟨P + j, by omega⟩)
          : Fin (j + 1) → 𝔽) = fun i : Fin (j + 1) => ch ⟨P + i.val, by omega⟩ := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simp
      rw [blendyStage, lagUpdate_chi, hsnoc, blendyStage_eq f ch h (j + 1) e (by omega) hn,
        List.ofFn_succ, blendyMessage_eq f h _ (by omega)]
      congr 1
      · have hr : Fin.append (fun i : Fin P => ch ⟨i.val, by omega⟩)
            (fun i : Fin j => ch ⟨P + i.val, by omega⟩)
            = prefixOf ch ⟨P + j + 0, by omega⟩ := by
          funext i
          refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · simp [prefixOf]
          · simp [prefixOf]
        exact Prod.ext (refEval_congr _ _ _ hr _) (refEval_congr _ _ _ hr _)
      · exact congrArg List.ofFn (funext fun k => refAt_congr _ _ _ _ (by simp; omega))

/-- Composition of stages. -/
theorem blendyRounds_eq {n : ℕ} (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) :
    ∀ (stages : List ℕ) (P : ℕ) (hP : P + stages.sum = n),
      blendyRounds f ch stages P hP
        = List.ofFn fun k : Fin stages.sum => refAt f ch (P + k.val) (by omega)
  | [], _, _ => rfl
  | 0 :: Ls, P, hP => by
      rw [blendyRounds, blendyRounds_eq f ch Ls P]
      exact List.ofFn_congr (by simp) (fun k : Fin Ls.sum => refAt f ch (P + k.val)
        (by simp only [List.sum_cons, zero_add] at hP; omega))
  | (L + 1) :: Ls, P, hP => by
      have h : P + (L + 1 + Ls.sum) = n := by rw [List.sum_cons] at hP; omega
      have hinit : (Vector.replicate (2 ^ 0) (1 : 𝔽))
          = Vector.ofFn (chi fun i : Fin 0 => ch ⟨P + i.val, by omega⟩) := by
        ext i hi; simp [chi_zero]
      rw [blendyRounds, hinit, blendyStage_eq f ch h, blendyRounds_eq f ch Ls (P + (L + 1)),
        List.ofFn_congr (List.sum_cons (a := L + 1) (l := Ls))]
      conv_rhs => rw [List.ofFn_add]
      congr 1
      all_goals exact congrArg List.ofFn (funext fun k => refAt_congr _ _ _ _ (by (try simp); omega))

/-- **BlendySC is the reference prover** — every round, every stage partition. -/
theorem blendyProver_eq_refTranscript {n : ℕ} (stages : List ℕ) (hs : stages.sum = n)
    (f : Fin (2 ^ n) → 𝔽) (ch : Fin n → 𝔽) :
    blendyProver stages hs f ch = refTranscript f ch := by
  subst hs
  rw [blendyProver, blendyRounds_eq, refTranscript]
  exact congrArg List.ofFn (funext fun k => refAt_congr _ _ _ _ (by simp))

/-- BlendySC's round-`i` message uses only the challenges before `i`. -/
theorem blendyProver_causal {n : ℕ} (stages : List ℕ) (hs : stages.sum = n)
    (f : Fin (2 ^ n) → 𝔽) (ch ch' : Fin n → 𝔽) (i : Fin n)
    (hch : ∀ k : Fin n, k < i → ch k = ch' k) (hi : i.val < (blendyProver stages hs f ch).length)
    (hi' : i.val < (blendyProver stages hs f ch').length) :
    (blendyProver stages hs f ch)[i.val] = (blendyProver stages hs f ch')[i.val] := by
  simp only [blendyProver_eq_refTranscript]
  exact refTranscript_causal _ ch ch' i hch _ _

end SumcheckProtocol.EvalRef
