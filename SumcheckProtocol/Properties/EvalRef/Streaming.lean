import SumcheckProtocol.Properties.EvalRef.Basic
import SumcheckProtocol.Src.LagrangeStream

/-!
# Correctness of the shared streaming primitives

* `loopSum_eq` — the accumulating loop computes the finite sum.
* `lagSum_spec` — §4.1 sequential Lagrange generation: the depth-first traversal
  hands leaf `a` the weight `w · χ_a(r)`, so an additive consumer accumulates
  exactly `w • Σ_a χ_a(r) • G a`.
-/

namespace SumcheckProtocol.EvalRef

theorem loopSum_eq {M : Type*} [AddCommMonoid M] :
    ∀ (N : ℕ) (g : Fin N → M), loopSum N g = ∑ i, g i
  | 0, _ => rfl
  | N + 1, g => by
      rw [loopSum, Fin.foldl_succ_last, Fin.sum_univ_castSucc, ← loopSum_eq N]
      rfl

/-- §4.1 correctness: if the consumer adds `v • G a` to an observation `φ` of
its state, the traversal adds `w • Σ_a χ_a(r) • G a`. -/
theorem lagSum_spec {𝔽 M N : Type*} [CommRing 𝔽] [AddCommMonoid N] [Module 𝔽 N] (φ : M → N) :
    ∀ {j : ℕ} (r : Fin j → 𝔽) (w : 𝔽) (step : M → Fin (2 ^ j) → 𝔽 → M) (G : Fin (2 ^ j) → N)
      (_hstep : ∀ s a v, φ (step s a v) = φ s + v • G a) (acc : M),
      φ (lagSum r w step acc) = φ acc + w • ∑ a, chi r a • G a
  | 0, r, w, step, G, hstep, acc => by
      rw [lagSum, hstep, sum_two_pow_zero, chi_zero, one_smul]
  | j + 1, r, w, step, G, hstep, acc => by
      obtain ⟨x, s, rfl⟩ : ∃ x s, r = Fin.cons x s :=
        ⟨r 0, Fin.tail r, (Fin.cons_self_tail r).symm⟩
      rw [lagSum, lagSum_spec φ _ _ _ (fun a => G (consIdx 1 a)) (fun _ _ _ => hstep _ _ _),
        lagSum_spec φ _ _ _ (fun a => G (consIdx 0 a)) (fun _ _ _ => hstep _ _ _), sum_consIdx,
        Fin.sum_univ_two]
      simp only [Fin.tail_cons, Fin.cons_zero, chi_consIdx, eqf_bitVal_zero, eqf_bitVal_one,
        mul_smul, ← Finset.smul_sum, smul_add, add_assoc]

end SumcheckProtocol.EvalRef
