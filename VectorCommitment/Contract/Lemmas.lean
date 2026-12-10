import VectorCommitment.Contract

/-! Basic facts about the contract's properties. -/
namespace VCContract

open VectorCommitment

variable {V : Type} [VectorCommitment V]

/-- Unconditional uniqueness under the public check yields zero binding error
even for attackers making adaptive oracle queries. -/
theorem positionBinding_zero_of_no_break (I : Instance V) (σ : OracleSpec)
    (noBreak : ∀ b : Break I, ¬ b.AcceptedAt I.vk) (q : Nat) :
    PositionBinding (pureVerifierModel I σ) q 0 := by
  classical
  intro attack _
  have game_eq : bindingGame (pureVerifierModel I σ) attack =
      attack.bind (fun _ => .ret false) := by
    apply congrArg (AdaptiveComp.bind attack)
    funext b
    have no := noBreak b
    unfold Break.AcceptedAt at no
    change AdaptiveComp.ret (_ && _ && decide (b.first.disagrees b.second)) = _
    congr 1
    apply Bool.eq_false_iff.mpr
    intro h
    apply no
    simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  rw [game_eq, AdaptiveComp.simulateQ, AdaptiveComp.run_bind, PMF.map_bind]
  simp [AdaptiveComp.run_ret]

theorem Extractable.mono {I : Instance V} {σ : OracleSpec}
    {vm : VerifierModel I σ} {q : Nat} {ε ε' : ENNReal} (h : Extractable vm q ε) (hε : ε ≤ ε') :
    Extractable vm q ε' := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, fun S cp op hb => (hE S cp op hb).trans hε⟩

theorem ProgEquivocation.mono {W : Type} [HidingVectorCommitment W] {I : Instance W} {σ : OracleSpec}
    {vm : VerifierModel I σ} {pm : ProverModel I vm} {q : Nat} {ε ε' : ENNReal} (hε : ε ≤ ε')
    (h : ProgEquivocation pm q ε) : ProgEquivocation pm q ε' := by
  obtain ⟨S, sc, so, h⟩ := h
  refine ⟨S, sc, so, fun msg qs obs hw => ?_⟩
  obtain ⟨h1, h2⟩ := h msg qs obs hw
  exact ⟨h1.trans (add_le_add le_rfl hε), h2.trans (add_le_add le_rfl hε)⟩

end VCContract
