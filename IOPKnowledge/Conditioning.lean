import IOPKnowledge.Contract
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-! # Fiber bounds lift to exact conditional probabilities

Two layers over the `IOPContract.prob`/`condProb` counting probabilities.

1. `IOPKnowledge.Conditioning.FiberConditioning`: the generic, Mathlib-only combinatorial core —
   counting a product event by its fibers, polynomial-root fiber bounds, and independent-query
   fiber bounds. Everything is stated with exact `ℚ` count ratios on a product `P × R` of finite
   types.

2. Contract adapters (`IOPKnowledge.Conditioning.*`) for `prob`/`condProb`, culminating in the
   exact per-round `KnowledgeSound` conditional expression on the coin space `T × Rand (n+1) × C`.

Coin spaces. Every theorem samples ONE product of finite types uniformly: prior coins `T`
(malicious prover coins), the fresh challenge `R`, and independent extractor coins `E`/`C`.
Independence of the fresh challenge from `T` and `E` is EXACTLY the product structure. The
conditioning event depends on `T` (and optionally on the extractor coins), never on the fresh
challenge; bad events may adapt to the challenge. Nonemptiness is NOT needed by any lift (an empty
fresh space gives `0/0 = 0`). Zero conditioning mass gives `condProb = 0`, so a target `ε` must
satisfy `0 ≤ ε`; `condProb_bound_needs_nonneg` shows this hypothesis cannot be dropped.
-/

namespace IOPKnowledge.Conditioning

open IOPContract Finset
open scoped BigOperators

/-! ## `prob` adapters (monotonicity, relabelling, impossible events) -/

/-- monotonicity of `prob` under event inclusion -/
theorem prob_mono {Ω : Type} [Fintype Ω] {E E' : Ω → Bool} (h : ∀ ω, E ω = true → E' ω = true) :
    prob E ≤ prob E' := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω

/-- `prob` is invariant under relabelling the uniform sample space by a bijection -/
theorem prob_comp_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Bool) :
    prob (fun ω => E (e ω)) = prob E := by
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

theorem prob_false {Ω : Type} [Fintype Ω] : prob (fun _ : Ω => false) = 0 := by
  simp [prob]

/-- an impossible event has probability `0`, hence is bounded by any nonnegative row -/
theorem prob_le_of_false {Ω : Type} [Fintype Ω] {E : Ω → Bool} (h : ∀ ω, E ω = false) {κ : ℚ}
    (hκ : 0 ≤ κ) : prob E ≤ κ := by
  calc prob E ≤ prob (fun _ : Ω => false) := prob_mono fun ω hω => by rw [h ω] at hω; exact hω
    _ = 0 := prob_false
    _ ≤ κ := hκ

/-! ## Generic combinatorial core -/

namespace FiberConditioning

section Product

variable {P R : Type*} [Fintype P] [Fintype R]

/-- Counting a product event by its fibers over the first coordinate. -/
theorem card_filter_prod_eq_sum (bad : P → R → Prop) [∀ p r, Decidable (bad p r)] :
    (univ.filter fun z : P × R => bad z.1 z.2).card =
      ∑ p, (univ.filter fun r => bad p r).card := by
  simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]

/-- A condition on the first coordinate keeps every fresh challenge: its count is
`#{p | cond p} * |R|`. -/
theorem card_filter_prod_fst (cond : P → Prop) [DecidablePred cond] :
    (univ.filter fun z : P × R => cond z.1).card =
      (univ.filter cond).card * Fintype.card R := by
  rw [card_filter_prod_eq_sum (fun p (_ : R) => cond p), ← sum_filter_add_sum_filter_not univ cond]
  have h1 : ∀ p ∈ univ.filter cond, (univ.filter fun _ : R => cond p).card = Fintype.card R := by
    intro p hp
    rw [filter_true_of_mem (fun _ _ => (mem_filter.mp hp).2), card_univ]
  have h2 : ∀ p ∈ univ.filter (fun p => ¬ cond p),
      (univ.filter fun _ : R => cond p).card = 0 := by
    intro p hp
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun _ _ => (mem_filter.mp hp).2
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const_zero, smul_eq_mul, add_zero]

/-- The joint count is the sum over SELECTED prefixes of their bad fibers. -/
theorem card_filter_prod_and_fst (cond : P → Prop) [DecidablePred cond] (bad : P → R → Prop)
    [∀ p r, Decidable (bad p r)] :
    (univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card =
      ∑ p ∈ univ.filter cond, (univ.filter fun r => bad p r).card := by
  rw [card_filter_prod_eq_sum (fun p r => bad p r ∧ cond p), sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : cond p
  · simp [hp]
  · simp [hp]

/-- **Fiber bounds lift to the exact conditional probability.** If at every selected prefix
`p` the fresh-challenge probability of `bad p` is at most `ε`, then
`Pr[bad | cond] ≤ ε` over the product of uniform finite coins. `0 ≤ ε` is needed for the
zero-mass case (where the hypothesis is vacuous and the ratio is `0`). -/
theorem condRatio_le_of_fiber (cond : P → Prop) [DecidablePred cond] (bad : P → R → Prop)
    [∀ p r, Decidable (bad p r)] {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ p, cond p → ((univ.filter fun r => bad p r).card : ℚ) / Fintype.card R ≤ ε) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card ≤ ε := by
  rw [card_filter_prod_and_fst, card_filter_prod_fst]
  -- each selected fiber has at most `ε * |R|` bad challenges (also when `R` is empty)
  have hfib : ∀ p ∈ univ.filter cond,
      ((univ.filter fun r => bad p r).card : ℚ) ≤ ε * Fintype.card R := by
    intro p hp
    rcases Nat.eq_zero_or_pos (Fintype.card R) with h0 | hpos
    · have : (univ.filter fun r => bad p r).card = 0 :=
        Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans (card_univ.trans h0).le)
      simp [this, h0]
    · have hR : (0 : ℚ) < Fintype.card R := by exact_mod_cast hpos
      exact (div_le_iff₀ hR).mp (h p (mem_filter.mp hp).2)
  have hnum : ((∑ p ∈ univ.filter cond, (univ.filter fun r => bad p r).card : ℕ) : ℚ) ≤
      ε * (((univ.filter cond).card * Fintype.card R : ℕ) : ℚ) := by
    push_cast
    calc (∑ p ∈ univ.filter cond, ((univ.filter fun r => bad p r).card : ℚ))
        ≤ ∑ _p ∈ univ.filter cond, ε * (Fintype.card R : ℚ) := sum_le_sum hfib
      _ = ε * ((univ.filter cond).card * Fintype.card R) := by
        rw [sum_const, nsmul_eq_mul]; ring
  rcases Nat.eq_zero_or_pos ((univ.filter cond).card * Fintype.card R) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]; exact hε
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    exact hnum

/-- Counting form: at most `d` bad fresh challenges at every selected prefix gives
`Pr[bad | cond] ≤ d/|R|`. -/
theorem condRatio_le_of_fiber_card (cond : P → Prop) [DecidablePred cond] (bad : P → R → Prop)
    [∀ p r, Decidable (bad p r)] (d : ℕ)
    (h : ∀ p, cond p → (univ.filter fun r => bad p r).card ≤ d) :
    ((univ.filter fun z : P × R => bad z.1 z.2 ∧ cond z.1).card : ℚ) /
      (univ.filter fun z : P × R => cond z.1).card ≤ (d : ℚ) / Fintype.card R :=
  condRatio_le_of_fiber cond bad (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    fun p hp => div_le_div_of_nonneg_right (by exact_mod_cast h p hp) (Nat.cast_nonneg _)

end Product

section Roots

variable {R F : Type*} [Fintype R] [CommRing F] [IsDomain F]

/-- A nonzero polynomial fixed before the challenge vanishes on at most `natDegree` challenges
of any injectively embedded challenge domain. Any event forcing a root has at most that many
challenges. -/
theorem card_fiber_le_natDegree (embed : R → F) (hinj : Function.Injective embed)
    (p : Polynomial F) (hp : p ≠ 0) (event : R → Prop) [DecidablePred event]
    (hroot : ∀ r, event r → p.eval (embed r) = 0) :
    (univ.filter event).card ≤ p.natDegree := by
  classical
  have hsub : (univ.filter event).image embed ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hroot r (mem_filter.mp hr).2
  calc (univ.filter event).card = ((univ.filter event).image embed).card :=
        (card_image_of_injective _ hinj).symm
    _ ≤ p.roots.toFinset.card := card_le_card hsub
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

end Roots

section Queries

variable {ι R₀ : Type*} [Fintype ι] [DecidableEq ι] [Fintype R₀]

/-- `|ι|` INDEPENDENT queries (product coins `ι → R₀`): if each query must land in a fixed set
of at most `b` points, at most `b ^ |ι|` query vectors qualify. -/
theorem card_queries_le (B : ι → Finset R₀) (b : ℕ) (hB : ∀ i, (B i).card ≤ b)
    (event : (ι → R₀) → Prop) [DecidablePred event] (hit : ∀ r, event r → ∀ i, r i ∈ B i) :
    (univ.filter event).card ≤ b ^ Fintype.card ι := by
  calc (univ.filter event).card ≤ (Fintype.piFinset B).card :=
        card_le_card fun r hr => Fintype.mem_piFinset.mpr (hit r (mem_filter.mp hr).2)
    _ = ∏ i, (B i).card := Fintype.card_piFinset B
    _ ≤ b ^ (univ : Finset ι).card := prod_le_pow_card _ _ _ fun i _ => hB i
    _ = b ^ Fintype.card ι := by rw [card_univ]

end Queries

end FiberConditioning

/-! ## Contract adapters -/

section Bridge

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-- `condProb` on a product with a first-coordinate condition is the core count ratio. -/
theorem condProb_prod_eq_condRatio {P R : Type} [Fintype P] [Fintype R]
    (cond : P → Bool) (event : P → R → Bool) :
    condProb (fun z : P × R => event z.1 z.2) (fun z => cond z.1) =
      ((univ.filter fun z : P × R => event z.1 z.2 = true ∧ cond z.1 = true).card : ℚ) /
        (univ.filter fun z : P × R => cond z.1 = true).card := by
  unfold condProb
  simp only [Bool.and_eq_true]

/-- `condProb` is invariant under relabelling the uniform sample space by a bijection. -/
theorem condProb_comp_equiv (σ : Ω' ≃ Ω) (e c : Ω → Bool) :
    condProb (fun ω => e (σ ω)) (fun ω => c (σ ω)) = condProb e c := by
  unfold condProb
  rw [card_equiv σ (t := univ.filter fun ω => e ω && c ω) (by simp),
    card_equiv σ (t := univ.filter fun ω => c ω) (by simp)]

/-- The fresh-challenge `prob` of a fiber is its count ratio. -/
theorem prob_fiber_eq {R : Type} [Fintype R] (event : R → Bool) :
    prob event = ((univ.filter fun r => event r = true).card : ℚ) / Fintype.card R := rfl

end Bridge

section Product

variable {P R : Type} [Fintype P] [Fintype R]

/-- **Main lift (pair form).** Prior coins `P` (any finite type; may include independent
extractor coins), fresh challenge `R`, uniform product. A fresh-challenge bound `ε` at every
selected prior prefix gives `Pr[event | cond] ≤ ε`. Zero mass is covered by `0 ≤ ε`. -/
theorem condProb_prod_le_of_fiber (cond : P → Bool) (event : P → R → Bool) {ε : ℚ}
    (hε : 0 ≤ ε) (h : ∀ p, cond p = true → prob (fun r => event p r) ≤ ε) :
    condProb (fun z : P × R => event z.1 z.2) (fun z => cond z.1) ≤ ε := by
  rw [condProb_prod_eq_condRatio]
  exact FiberConditioning.condRatio_le_of_fiber (fun p => cond p = true)
    (fun p r => event p r = true) hε h

/-- Zero mass cannot be bounded by a negative `ε` even though every fiber hypothesis is
vacuous: the `0 ≤ ε` hypothesis of the lifts is necessary. -/
theorem condProb_bound_needs_nonneg :
    condProb (Ω := Unit × Unit) (fun _ => true) (fun _ => false) = 0 ∧
      (∀ _p : Unit, (false : Bool) = true → prob (fun _ : Unit => true) ≤ (-1 : ℚ)) ∧
      ¬ condProb (Ω := Unit × Unit) (fun _ => true) (fun _ => false) ≤ (-1 : ℚ) := by
  refine ⟨by simp [condProb], fun _ h => absurd h Bool.false_ne_true, ?_⟩
  simp [condProb]

end Product

section Triple

variable {T R E : Type} [Fintype T] [Fintype R] [Fintype E]

/-- Reorder `T × R × E` (the contract's prior × fresh × extractor coins) as `(T × E) × R`. -/
def splitFresh : T × R × E ≃ (T × E) × R where
  toFun ω := ((ω.1, ω.2.2), ω.2.1)
  invFun z := (z.1.1, z.2, z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Main lift (contract coin space `T × R × E`).** The condition may depend on prior coins
`t` AND independent extractor coins `e`, not on the fresh `r`. A bound `ε` on the
fresh-challenge probability at every selected `(t, e)` gives `Pr[event | cond] ≤ ε`. -/
theorem condProb_triple_le_of_fiber (cond : T → E → Bool) (event : T → R → E → Bool) {ε : ℚ}
    (hε : 0 ≤ ε) (h : ∀ t e, cond t e = true → prob (fun r => event t r e) ≤ ε) :
    condProb (Ω := T × R × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤ ε := by
  have key := condProb_prod_le_of_fiber (P := T × E) (R := R) (fun p => cond p.1 p.2)
    (fun p r => event p.1 r p.2) hε fun p hp => h p.1 p.2 hp
  rw [← condProb_comp_equiv splitFresh] at key
  exact key

/-- Variant with the condition on prior coins only and the fresh-challenge bound averaged over
the extractor coins: `Pr_{(r,e)}[event t r e] ≤ ε` at every selected `t`. (Weaker hypothesis
than a per-`(t, e)` bound.) This is the exact shape of `KnowledgeSound`'s conditioning. -/
theorem condProb_triple_le_of_prefix_fiber (cond : T → Bool) (event : T → R → E → Bool)
    {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ t, cond t = true → prob (fun re : R × E => event t re.1 re.2) ≤ ε) :
    condProb (Ω := T × R × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1) ≤ ε :=
  condProb_prod_le_of_fiber (P := T) (R := R × E) cond (fun t re => event t re.1 re.2) hε h

/-- Fresh nonzero polynomial, contract coin space. `polynomial (history t) e` is fixed by the
prior coins and independent extractor coins, i.e. BEFORE the fresh challenge `r`; the event may
adapt to `r` but forces a root at `embed r`. Bound `d/|R|`. -/
theorem condProb_triple_fresh_polynomial_le {F Prefix : Type} [CommRing F] [IsDomain F]
    (embed : R → F) (hinj : Function.Injective embed) (history : T → Prefix)
    (polynomial : Prefix → E → Polynomial F) (cond : T → E → Bool) (event : T → R → E → Bool)
    (d : ℕ) (hne : ∀ t e, cond t e = true → polynomial (history t) e ≠ 0)
    (hdeg : ∀ t e, cond t e = true → (polynomial (history t) e).natDegree ≤ d)
    (hroot : ∀ t r e, cond t e = true → event t r e = true →
      (polynomial (history t) e).eval (embed r) = 0) :
    condProb (Ω := T × R × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      (d : ℚ) / Fintype.card R := by
  refine condProb_triple_le_of_fiber cond event
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun t e hc => ?_
  rw [prob_fiber_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (FiberConditioning.card_fiber_le_natDegree embed hinj _ (hne t e hc)
    (fun r => event t r e = true) fun r hr => hroot t r e hc hr).trans (hdeg t e hc)

/-- Full-field challenges (zero included): denominator `|F|`. -/
theorem condProb_triple_fresh_field_polynomial_le {F Prefix : Type} [Field F] [Fintype F]
    (history : T → Prefix) (polynomial : Prefix → E → Polynomial F) (cond : T → E → Bool)
    (event : T → F → E → Bool) (d : ℕ)
    (hne : ∀ t e, cond t e = true → polynomial (history t) e ≠ 0)
    (hdeg : ∀ t e, cond t e = true → (polynomial (history t) e).natDegree ≤ d)
    (hroot : ∀ t r e, cond t e = true → event t r e = true →
      (polynomial (history t) e).eval r = 0) :
    condProb (Ω := T × F × E) (fun ω => event ω.1 ω.2.1 ω.2.2) (fun ω => cond ω.1 ω.2.2) ≤
      (d : ℚ) / Fintype.card F :=
  condProb_triple_fresh_polynomial_le id Function.injective_id history polynomial cond event d
    hne hdeg hroot

/-- `|ι|` INDEPENDENT fresh queries (product coins `ι → R₀`) with bad sets `B (history t) e i`
of size `≤ b` fixed before the queries: `Pr[event | cond] ≤ (b/|R₀|)^|ι|`. -/
theorem condProb_triple_queries_le {ι R₀ Prefix : Type} [Fintype ι] [DecidableEq ι]
    [Fintype R₀] (history : T → Prefix) (B : Prefix → E → ι → Finset R₀) (b : ℕ)
    (cond : T → E → Bool) (event : T → (ι → R₀) → E → Bool)
    (hB : ∀ t e, cond t e = true → ∀ i, (B (history t) e i).card ≤ b)
    (hit : ∀ t r e, cond t e = true → event t r e = true → ∀ i, r i ∈ B (history t) e i) :
    condProb (Ω := T × (ι → R₀) × E) (fun ω => event ω.1 ω.2.1 ω.2.2)
      (fun ω => cond ω.1 ω.2.2) ≤ ((b : ℚ) / Fintype.card R₀) ^ Fintype.card ι := by
  refine condProb_triple_le_of_fiber cond event
    (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) fun t e hc => ?_
  rw [prob_fiber_eq, div_pow, Fintype.card_fun, Nat.cast_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast FiberConditioning.card_queries_le (B (history t) e) b (hB t e hc)
    (fun r => event t r e = true) fun r hr => hit t r e hc hr

end Triple

/-! ## The exact `KnowledgeSound` per-round expression -/

section RBR

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
  (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
  (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
  {C : Type} [Fintype C] (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit)
  (RBRState : IOP.StateFunction π) (x : Stmt) (n : ℕ)
  {T : Type} [Fintype T] {Aux : Type}
  (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
  (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
    ProofString Sym len (j.val + 1))

/-- **Per-round lift for `KnowledgeSound`.** The conclusion is the EXACT conditional
inequality of `IOP.KnowledgeSound` (coin space `T × Rand (n+1) × C`), with `ε` for
`κ (n+1) x`. Hypothesis: at every prior coin `t` whose prefix state is `0`, the probability
over the fresh challenge and independent extractor coins of the bad event is `≤ ε`. -/
theorem rbr_round_condProb_le_of_fiber {ε : ℚ} (hε : 0 ≤ ε)
    (h : ∀ t, RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
      prob (fun rc : Rand (n + 1) × C =>
        !decide (R x (E x ((P₁ t).1.glue (P₂ (P₁ t).2.2 rc.1)) rc.2)) &&
          RBRState.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc rc.1)) ≤ ε) :
    condProb (Ω := T × Rand (n + 1) × C)
      (fun ω =>
        !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
          RBRState.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
      (fun ω => !RBRState.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
      ≤ ε :=
  condProb_triple_le_of_prefix_fiber (fun t => !RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1)
    (fun t r c => !decide (R x (E x ((P₁ t).1.glue (P₂ (P₁ t).2.2 r)) c)) &&
      RBRState.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc r)) hε
    fun t ht => h t (by simpa using ht)

/-- **Per-round fresh-polynomial bound for `KnowledgeSound`.** `polynomial t` is fixed by the
prior coins, before `ρ_{n+1}`; at a state-`0` prefix it is nonzero of degree `≤ d`, and every
challenge that flips the state to `1` is a root at `embed ρ`. Bound `d/|Rand (n+1)|`. -/
theorem rbr_round_condProb_le_of_fresh_polynomial {F : Type} [CommRing F] [IsDomain F]
    (embed : Rand (n + 1) → F) (hinj : Function.Injective embed)
    (polynomial : T → Polynomial F) (d : ℕ)
    (hne : ∀ t, RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false → polynomial t ≠ 0)
    (hdeg : ∀ t, RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
      (polynomial t).natDegree ≤ d)
    (hroot : ∀ t r, RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
      RBRState.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc r) = true →
        (polynomial t).eval (embed r) = 0) :
    condProb (Ω := T × Rand (n + 1) × C)
      (fun ω =>
        !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
          RBRState.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
      (fun ω => !RBRState.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
      ≤ (d : ℚ) / Fintype.card (Rand (n + 1)) := by
  refine condProb_triple_fresh_polynomial_le (E := C) embed hinj id (fun t _ => polynomial t)
    (fun t _ => !RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1)
    (fun t r c => !decide (R x (E x ((P₁ t).1.glue (P₂ (P₁ t).2.2 r)) c)) &&
      RBRState.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc r)) d
    (fun t _ ht => hne t (by simpa using ht)) (fun t _ ht => hdeg t (by simpa using ht))
    fun t r _ ht hev => hroot t r (by simpa using ht) (by simp at hev; exact hev.2)

/-- **`KnowledgeSound` from fixed-prefix fiber bounds.** Given an extractor `E` with finite
nonempty coins `C` and a state function, `IOP.KnowledgeSound` follows from a per-round
fixed-prefix fiber bound plus `0 ≤ κ (n+1) x` (zero conditioning mass). -/
theorem knowledgeSound_of_fiber {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ}
    {Rand : ℕ → Type} (π : IOP Stmt Wit Sym len Rand Coins) [∀ j, Fintype (Rand j)]
    [∀ j, Nonempty (Rand j)] (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (κ : ℕ → Stmt → ℚ) (C : Type) [Fintype C] [Nonempty C]
    (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit) (RBRState : IOP.StateFunction π)
    (hκ : ∀ x n, n < π.rounds → 0 ≤ κ (n + 1) x)
    (h : ∀ (x : Stmt) (n : ℕ), n < π.rounds →
      ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
        (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
        (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
          ProofString Sym len (j.val + 1)) (t : T),
        RBRState.afterProver x n (P₁ t).1 (P₁ t).2.1 = false →
        prob (fun rc : Rand (n + 1) × C =>
          !decide (R x (E x ((P₁ t).1.glue (P₂ (P₁ t).2.2 rc.1)) rc.2)) &&
            RBRState.afterVerifier x (n + 1) (P₁ t).1 ((P₁ t).2.1.snoc rc.1)) ≤ κ (n + 1) x) :
    π.KnowledgeSound R κ :=
  ⟨C, inferInstance, inferInstance, E, RBRState, fun x n hn T _ _ Aux P₁ P₂ =>
    rbr_round_condProb_le_of_fiber π R E RBRState x n P₁ P₂ (hκ x n hn)
      fun t ht => h x n hn T Aux P₁ P₂ t ht⟩

end RBR

end IOPKnowledge.Conditioning
