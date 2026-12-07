import IOPKnowledge.Stage.HVZK
import IOPKnowledge.Stage.Examples.Fold

/-! # Example: the full contract

The full z-lean contract `Fulfils` for the toy fold IOP (n = 2): completeness, RBR knowledge
soundness with the named extractor, HVZK (error 0), query complexity. -/
open IOPContract IOPKnowledge StageProgram IOPKnowledge.ObservedVerifier

namespace StageExamples.Fold
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (N : ℕ)

/-- The view reveals `f = w = x`, which is public, so the simulator replays the honest answers on `x`. -/
theorem zk : (author F N).toIOP.ZeroKnowledge (fun x w => w = x) (fun _ => 0) :=
  (author F N).hvzk (Y := Unit) _
    (fun x ρ _ => (((author F N).toIOP.verifier x ρ).run ((author F N).toIOP.honest x x () ρ)).2)
    (fun x w h ρ ev => by subst h; rfl)

theorem fulfils : (author F N).toIOP.Fulfils (fun x w => w = x)
    (fun k _ => ((proto F N).cursor (k - 1)).head.error) (fun _ => 0) (fun k _ => len N k) :=
  ⟨complete F N, ⟨Unit, inferInstance, inferInstance, _, _, knowledge F N⟩, zk F N, queries F N⟩

end StageExamples.Fold
