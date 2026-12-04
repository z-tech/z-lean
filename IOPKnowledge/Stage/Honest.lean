import IOPKnowledge.Stage.IOP

/-! # Honest provers and completeness

A `LocalProver` prepares each physical proof word from its memory before the fresh challenge.
`LocalProver.complete` derives completeness of the authored IOP from preservation of one typed
source step. -/

namespace StageProgram.Block
open IOPContract IOPKnowledge.ObservedVerifier
variable {A B : Claim} {p : Block A B}
variable {Stmt Wit Coins F : Type} {len : ℕ → ℕ} {Rand : ℕ → Type}

/-- Preparing a physical proof word also prepares its continuation, before the fresh
challenge is available. The challenge updates the private state for the next round. -/
structure LocalProver (Stmt Wit Coins F : Type) (len : ℕ → ℕ) (Rand : ℕ → Type) where
  Memory : ℕ → Type
  initial : Stmt → Wit → Coins → Memory 0
  prepare : (j : ℕ) → Memory j → ProofString (fun _ => F) len (j+1) × (Rand (j+1) → Memory (j+1))

variable (h : LocalProver Stmt Wit Coins F len Rand)

def LocalProver.replay (x : Stmt) (w : Wit) (c : Coins) : (j : ℕ) → Seq Rand j → h.Memory j
  | 0, _ => h.initial x w c
  | j+1, ρ => (h.prepare j (replay x w c j (ρ.take j (Nat.le_succ _)))).2 (ρ (Fin.last j))

theorem LocalProver.replay_snoc (x : Stmt) (w : Wit) (c : Coins) (j : ℕ)
    (ρ : Seq Rand j) (r : Rand (j+1)) :
    h.replay x w c (j+1) (ρ.snoc r) = (h.prepare j (h.replay x w c j ρ)).2 r := by
  rw [replay, IOPKnowledge.take_snoc_of_le ρ r (Nat.le_refl j), IOPKnowledge.ClaimChain.take_self,
    Seq.snoc, Fin.snoc_last]

variable [Zero F] (start : Stmt → A.State) (wire : p.Layout (ProofString (fun _ => F) len) Rand)
    (finalRead : Stmt → Seq Rand p.length → Expr (Cells len p.length) F Bool)

def LocalProver.author : Authoring (Stmt := Stmt) (Wit := Wit) (Coins := Coins)
    (F := F) (len := len) (Rand := Rand) p where
  start := start
  layout := wire
  prover x w c j ρ := (h.prepare j (h.replay x w c j ρ)).1
  finalRead := finalRead

/-- Preservation concerns a single typed source step: decode the physical honest message
with the actual layout and deliver the same fresh coin to the stage and the private continuation.
The invariant may relate a prover's retained private state to the mathematical claim. -/
theorem LocalProver.complete [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)]
    [∀ j, Nonempty (Rand j)] (R : Stmt → Wit → Prop)
    (law : (h.author start wire finalRead).FinalLaw)
    (Inv : Stmt → Wit → (j : ℕ) → (p.cursor j).input.State → h.Memory j → Prop)
    (initial : ∀ x w c, R x w → Inv x w 0 (start x) (h.initial x w c))
    (step : ∀ x w j, j < p.length → ∀ s m r, Inv x w j s m →
      Inv x w (j+1) ((p.cursor j).head.advance s (wire.message j (h.prepare j m).1)
        (wire.challenge j r)) ((h.prepare j m).2 r))
    (finish : ∀ x w s m, Inv x w p.length s m → (p.cursor p.length).input.valid s = true) :
    (h.author start wire finalRead).toIOP.Complete R := by
  let a := h.author start wire finalRead
  apply IOPKnowledge.CausalRounds.complete (p.compile start wire) a.toIOP R (a.terminal law)
    (fun x w c j s ρ => Inv x w j s (h.replay x w c j ρ))
  · intro x w c hx _
    exact initial x w c hx
  · intro x w c _ j hj s ρ r hi
    rw [h.replay_snoc]
    exact step x w j hj s (h.replay x w c j ρ) r hi
  · intro x w c s ρ hi
    exact finish x w s (h.replay x w c _ ρ) hi

end StageProgram.Block
