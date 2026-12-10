import VectorCommitment.Properties.Probability.RandomOracle
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Data.Sym.Card

/-!
# RO probability lemmas: collision bound and fresh-query uniformity

This file proves two textbook probability facts about the lazy-sampling
random oracle:

* **`birthdayBound`** — the static birthday bound: among `n` independent
  uniform samples from a finite set `R`, the probability that two of the
  samples coincide is at most `n · (n - 1) / (2 · |R|)`. Specialised to
  `|R| = 2^κ` (`birthdayBound_kappa`) this is the classic
  `n(n-1) / 2^(κ+1)` form, `collisionBound κ n`.

* **`RO_fresh_uniform`** — in the lazy-sampling RO, the response to a
  query not yet in the cache is distributed uniformly on `spec.Range`.

## Status

Both lemmas are proved. The adaptive collision bound used by the
security contract is `coupling_trace_le_collisionBound` in
`AdaptiveCollision.lean`; the static bound here is the non-adaptive
counterpart.
-/

namespace VectorCommitment.Probability

open OracleComp

/-- The concrete collision error expression `q(q-1) / 2^(κ+1)`.
    `κ` is the digest bit-length; `q` is the adversary's RO query budget. -/
noncomputable def collisionBound (κ q : Nat) : ENNReal :=
  (q * (q - 1) : ENNReal) / 2 ^ (κ + 1)

/-- For `i ≠ j`, a uniform `f : Fin n → R` has `f i = f j` with
    probability exactly `1 / |R|`. -/
theorem uniform_pair_eq {n : Nat} {R : Type} [Fintype R] [Nonempty R]
    {i j : Fin n} (hij : i ≠ j) :
    (uniformAnswer (Fin n → R)).toOuterMeasure {f | f i = f j}
      = (Fintype.card R : ENNReal)⁻¹ := by
  classical
  -- `{f | f i = f j} × R ≃ (Fin n → R)` by overwriting coordinate `j`.
  let e : {f : Fin n → R // f i = f j} × R ≃ (Fin n → R) :=
    { toFun := fun p => Function.update p.1.1 j p.2
      invFun := fun g => (⟨Function.update g j (g i), by
          simp [Function.update_of_ne hij]⟩, g j)
      left_inv := by
        rintro ⟨⟨f, hf⟩, r⟩
        ext k
        · simp only [Function.update_idem, Function.update_of_ne hij]
          rw [hf, Function.update_eq_self]
        · simp
      right_inv := fun g => by simp }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_subtype] at hcard
  set c := (Finset.univ.filter fun f : Fin n → R => f i = f j).card
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hcard
    exact Fintype.card_ne_zero hcard.symm
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, uniformAnswer_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, ← hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by exact_mod_cast hc)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hc) (ENNReal.natCast_ne_top _),
    one_mul]

/-- **Birthday bound.** Among `n` independent uniform samples from a
    finite, nonempty range `R`, the probability that some pair of
    samples coincides is at most `n · (n - 1) / (2 · |R|)`.

    *Specialisation:* when `R = List.Vector Bool κ` (`|R| = 2^κ`) the
    bound becomes `collisionBound κ n`.

    *Proof:* union bound over `(n choose 2)` pairs, each pair coinciding
    with probability `1 / |R|` by independence of uniform samples. -/
theorem birthdayBound (n : Nat) {R : Type} [Fintype R] [Nonempty R] :
    (uniformAnswer (Fin n → R)).toOuterMeasure
      {f | ∃ i j : Fin n, i ≠ j ∧ f i = f j}
      ≤ (n * (n - 1) : ENNReal) / (2 * Fintype.card R) := by
  classical
  set μ := (uniformAnswer (Fin n → R)).toOuterMeasure
  -- Union bound over unordered off-diagonal pairs `{i, j}`.
  have hsub : {f : Fin n → R | ∃ i j : Fin n, i ≠ j ∧ f i = f j} ⊆
      ⋃ z : {z : Sym2 (Fin n) // ¬ z.IsDiag}, {f | (z.1.map f).IsDiag} := by
    rintro f ⟨i, j, hij, hf⟩
    exact Set.mem_iUnion.2 ⟨⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩,
      by simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using hf⟩
  have hpair : ∀ z : {z : Sym2 (Fin n) // ¬ z.IsDiag},
      μ {f | (z.1.map f).IsDiag} = (Fintype.card R : ENNReal)⁻¹ := by
    rintro ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ i j =>
      rw [Sym2.mk_isDiag_iff] at hz
      have hs : {f : Fin n → R | (Sym2.map f s(i, j)).IsDiag} = {f | f i = f j} := by
        ext f
        simp [Sym2.map_mk, Sym2.mk_isDiag_iff]
      rw [hs]
      exact uniform_pair_eq hz
  have hchoose : ((n.choose 2 : Nat) : ENNReal) * 2 = (n * (n - 1) : ENNReal) := by
    rw [Nat.choose_two_right, ← Nat.cast_ofNat (R := ENNReal) (n := 2), ← Nat.cast_mul,
      Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd, Nat.cast_mul,
      ENNReal.natCast_sub, Nat.cast_one]
  calc μ {f | ∃ i j : Fin n, i ≠ j ∧ f i = f j}
      ≤ μ (⋃ z : {z : Sym2 (Fin n) // ¬ z.IsDiag}, {f | (z.1.map f).IsDiag}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ z : {z : Sym2 (Fin n) // ¬ z.IsDiag}, μ {f | (z.1.map f).IsDiag} :=
        MeasureTheory.measure_iUnion_fintype_le μ _
    _ = (n.choose 2 : Nat) * (Fintype.card R : ENNReal)⁻¹ := by
        rw [Finset.sum_congr rfl (fun z _ => hpair z), Finset.sum_const, Finset.card_univ,
          Sym2.card_subtype_not_diag, Fintype.card_fin, nsmul_eq_mul]
    _ = (n * (n - 1) : ENNReal) / (2 * Fintype.card R) := by
        rw [← hchoose, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
          mul_assoc, ← mul_assoc 2, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]

/-- Specialisation to κ-bit digests: the birthday bound is exactly
    `collisionBound κ n = n(n-1)/2^(κ+1)`. Reduction to `birthdayBound`. -/
theorem birthdayBound_kappa (κ n : Nat) {R : Type}
    [Fintype R] [Nonempty R] (h_card : Fintype.card R = 2 ^ κ) :
    (uniformAnswer (Fin n → R)).toOuterMeasure
      {f | ∃ i j : Fin n, i ≠ j ∧ f i = f j}
      ≤ collisionBound κ n := by
  -- Reduce to `birthdayBound`, then rewrite `2 * |R| = 2^(κ+1)` via h_card.
  refine (birthdayBound n).trans ?_
  unfold collisionBound
  rw [h_card]
  -- Goal: ↑n * (↑n - 1) / (2 * ↑(2^κ)) ≤ ↑n * (↑n - 1) / 2^(κ+1)
  -- Reduce to equality of denominators.
  have h_denom : (2 : ENNReal) * ((2 ^ κ : ℕ) : ENNReal) = (2 : ENNReal) ^ (κ + 1) := by
    push_cast
    rw [pow_succ, mul_comm]
  rw [h_denom]

/-- **Fresh-query uniformity.** In the lazy-sampling RO, the response
    to a query *not yet in the cache* is distributed uniformly on
    `spec.Range`, projecting `(value, ending log)` to just the value.

    *Proof:* immediate from the `none` branch of `OracleComp.query`. -/
theorem RO_fresh_uniform {spec : OracleSpec}
    (d : spec.Domain) (log : QueryLog spec)
    (h_novel : log.lookup d = none) :
    ((OracleComp.query d log).map Prod.fst) =
      uniformAnswer spec.Range := by
  show ((OracleComp.query d log).map Prod.fst) = _
  unfold OracleComp.query
  rw [h_novel]
  -- Goal: ((uniformAnswer spec.Range).bind (fun r => PMF.pure (r, log.append d r))).map Prod.fst = _
  rw [PMF.map_bind]
  -- Now each summand: (PMF.pure (r, log.append d r)).map Prod.fst = PMF.pure r
  simp only [PMF.pure_map]
  -- Goal: (uniformAnswer spec.Range).bind (fun r => PMF.pure r) = _
  exact PMF.bind_pure _

end VectorCommitment.Probability
