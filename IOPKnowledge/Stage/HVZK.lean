import IOPKnowledge.Stage.IOP
import IOPKnowledge.JointLaw

/-! # HVZK of an authored IOP

HVZK with error 0 from the per-challenge law of the read answers. The simulator samples the
challenges itself, then the answer law. -/
open IOPContract IOPKnowledge IOPKnowledge.ObservedVerifier

namespace StageProgram.Block
variable {A B : Claim} {p : Block A B} {Stmt Wit Coins F : Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
  [Zero F]

theorem Authoring.hvzk
    (a : Authoring (Stmt := Stmt) (Wit := Wit) (Coins := Coins) (F := F) (len := len) (Rand := Rand) p)
    [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    {Y : Type} [Fintype Y] [Nonempty Y] (R : Stmt → Wit → Prop)
    (sim : Stmt → Seq Rand p.length → Y → QueryAnswers (fun _ => F) len p.length)
    (law : ∀ x w, R x w → ∀ (ρ : Seq Rand p.length) (ev : QueryAnswers (fun _ => F) len p.length → Bool),
      prob (fun c => ev ((a.toIOP.verifier x ρ).run (a.toIOP.honest x w c ρ)).2) =
        prob (fun y => ev (sim x ρ y))) :
    a.toIOP.ZeroKnowledge R (fun _ => 0) := by
  refine ⟨Seq Rand p.length × Y, inferInstance, inferInstance,
    fun x ρy => (x, ρy.1, sim x ρy.1 ρy.2), ?_⟩
  intro x w hR test
  have h := IOPKnowledge.JointLaw.prob_joint_of_fiber
    (fun ρ c => ((a.toIOP.verifier x ρ).run (a.toIOP.honest x w c ρ)).2) (sim x) (law x w hR)
    (fun ρ ans => test (x, ρ, ans))
  exact abs_nonpos_iff.mpr (sub_eq_zero.mpr h)

end StageProgram.Block
