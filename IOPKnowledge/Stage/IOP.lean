import IOPKnowledge.Stage.Contract
import IOPKnowledge.Stage.ObservedVerifier

/-! # Authored IOPs

`Authoring` packages physical messages, a causal prover and the read expression that returns the
final decision. `Authoring.toIOP` is the public-coin IOP; its knowledge soundness and query bound
need one terminal fact, `FinalLaw`, relating the source claim to the read expression. -/

namespace StageProgram.Block
open IOPContract IOPKnowledge IOPKnowledge.ClaimChain IOPKnowledge.ObservedVerifier
variable {A B : Claim} (p : Block A B)
variable {Stmt Wit Coins F : Type} {len : ℕ → ℕ} {Rand : ℕ → Type} [Zero F]

/-- Physical messages, causal prover, and the read expression returning the final decision. -/
structure Authoring where
  start : Stmt → A.State
  layout : p.Layout (ProofString (fun _ => F) len) Rand
  prover : Stmt → Wit → Coins → (i : ℕ) → Seq Rand i → ProofString (fun _ => F) len (i+1)
  finalRead : Stmt → Seq Rand p.length → Expr (Cells len p.length) F Bool

variable {p} (a : Authoring (Stmt := Stmt) (Wit := Wit) (Coins := Coins) (F := F)
  (len := len) (Rand := Rand) p)

def Authoring.toIOP : IOP Stmt Wit (fun _ => F) len Rand Coins where
  rounds := p.length
  prover := a.prover
  verifier x ρ := ObservedVerifier.compile (a.finalRead x ρ)

/-- The sole terminal correspondence relates the source claim to the source read expression. -/
def Authoring.FinalLaw : Prop := ∀ x (pf : WordSeq F len p.length) (ρ : Seq Rand p.length),
  CausalRounds.chain (p.compile a.start a.layout) p.length x pf ρ =
    (a.finalRead x ρ).eval (fun q => pf q.1 q.2)

theorem Authoring.terminal (h : a.FinalLaw) (x : Stmt)
    (pf : WordSeq F len p.length) (ρ : Seq Rand p.length) :
    CausalRounds.chain (p.compile a.start a.layout) p.length x pf ρ = a.toIOP.decision x pf ρ :=
  (h x pf ρ).trans (ObservedVerifier.decision (a.finalRead x ρ) pf).symm

theorem Authoring.queries (q : ℕ → Stmt → ℕ)
    (budget : ∀ x ρ (j : Fin p.length), (byRound (a.finalRead x ρ) j).card ≤ q (j.val+1) x) :
    a.toIOP.QueryComplexity q := by
  intro x ρ pf j
  exact (congrArg Finset.card (ObservedVerifier.reads (a.finalRead x ρ) pf j)).le.trans (budget x ρ j)

variable [∀ j, Fintype (Rand j)]
theorem Authoring.knowledge (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString (fun _ => F) len 1 → Wit) (hk : 0 < p.length) (h : a.FinalLaw)
    (first : ∀ x m, ¬ R x (D x m) → prob (fun r =>
       (p.cursor 1).input.valid ((p.cursor 0).head.advance (a.start x)
       (a.layout.message 0 m) (a.layout.challenge 0 r))) ≤ (p.cursor 0).head.error) :
    let π := a.toIOP
    let c := CausalRounds.chain (p.compile a.start a.layout)
    KnowledgeSoundWith π R (fun k _ => (p.cursor (k-1)).head.error) Unit
      (firstMessageExtractor π D hk)
      (nativeState π R D (chainBad c) hk (terminalLaw_of_chain π R D hk c (a.terminal h))) :=
  p.compiled_knowledge a.toIOP R D a.start a.layout rfl hk (a.terminal h) first

end StageProgram.Block
