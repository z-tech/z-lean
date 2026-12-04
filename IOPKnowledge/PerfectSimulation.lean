import IOPKnowledge.Contract

namespace IOPKnowledge.PerfectSimulation
open IOPContract

/-- Exact simulation of every test on the complete view gives zero distinguishing advantage. -/
theorem named_of_law {Stmt Wit Coins C : Type} {Sym Rand : ℕ → Type} {len : ℕ → ℕ}
    [Fintype Coins] [Fintype C] [∀ j, Fintype (Rand j)]
    (π : IOP Stmt Wit Sym len Rand Coins) (R : Stmt → Wit → Prop)
    (S : Stmt → C → View Stmt Sym len Rand π.rounds)
    (law : ∀ x w, R x w → ∀ test : View Stmt Sym len Rand π.rounds → Bool, prob (fun cρ : Coins × Seq Rand π.rounds => test (π.view x w cρ.1 cρ.2)) =
      prob (fun c => test (S x c))) :
    ∀ x w, R x w → ∀ test : View Stmt Sym len Rand π.rounds → Bool, |prob (fun cρ : Coins × Seq Rand π.rounds => test (π.view x w cρ.1 cρ.2)) -
      prob (fun c => test (S x c))| ≤ (0 : ℚ) := by
  intro x w rel test
  rw [law x w rel test, sub_self, abs_zero]

end IOPKnowledge.PerfectSimulation
