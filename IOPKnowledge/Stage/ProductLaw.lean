import IOPKnowledge.JointLaw

/-! # Product laws

`prob_pair_law`: if two families have the same law as two simulators, their product does too.
A corollary of `JointLaw.prob_joint_of_fiber` (two applications with constant fibres, plus two
factor swaps). -/
open IOPContract IOPKnowledge

namespace IOPKnowledge.ProductLaw

theorem prob_swap {A B : Type} [Fintype A] [Fintype B] (E : A → B → Bool) :
    prob (fun ω : A × B => E ω.1 ω.2) = prob (fun ω : B × A => E ω.2 ω.1) :=
  Conditioning.prob_comp_equiv (Equiv.prodComm A B) (fun ω : B × A => E ω.2 ω.1)

theorem prob_pair_law {C₁ C₂ Y₁ Y₂ A₁ A₂ : Type} [Fintype C₁] [Fintype C₂] [Fintype Y₁] [Fintype Y₂]
    (f₁ : C₁ → A₁) (s₁ : Y₁ → A₁) (f₂ : C₂ → A₂) (s₂ : Y₂ → A₂)
    (h₁ : ∀ ev : A₁ → Bool, prob (fun c => ev (f₁ c)) = prob (fun y => ev (s₁ y)))
    (h₂ : ∀ ev : A₂ → Bool, prob (fun c => ev (f₂ c)) = prob (fun y => ev (s₂ y)))
    (ev : A₁ × A₂ → Bool) :
    prob (fun c : C₁ × C₂ => ev (f₁ c.1, f₂ c.2)) = prob (fun y : Y₁ × Y₂ => ev (s₁ y.1, s₂ y.2)) :=
  (prob_swap (fun c₁ c₂ => ev (f₁ c₁, f₂ c₂))).trans <|
    (JointLaw.prob_joint_of_fiber (fun (_ : C₁) c₂ => f₂ c₂) (fun (_ : C₁) y₂ => s₂ y₂)
      (fun _ => h₂) (fun c₁ a₂ => ev (f₁ c₁, a₂))).trans <|
    (JointLaw.prob_joint_of_fiber (fun (_ : Y₂) c₁ => f₁ c₁) (fun (_ : Y₂) y₁ => s₁ y₁)
      (fun _ => h₁) (fun y₂ a₁ => ev (a₁, s₂ y₂))).trans <|
    (prob_swap (fun y₁ y₂ => ev (s₁ y₁, s₂ y₂))).symm

end IOPKnowledge.ProductLaw
