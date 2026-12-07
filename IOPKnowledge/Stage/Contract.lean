import IOPKnowledge.Stages
import IOPKnowledge.Stage.CausalRounds

/-! # Compiling a stage block to the IOP contract

A `StageProgram.Block` is flattened to a `Schedule`; a `Cursor` tracks the current claim and the
statically known remainder. `Block.compile` turns a block and a message `Layout` into a causal round
program, and `compiled_knowledge` gives round-by-round knowledge soundness of the compiled IOP from
the rows' certificates alone. `run_flatten` states adequacy: the compiled schedule runs the authored
block on the same messages and coins. -/

open IOPContract IOPKnowledge
namespace StageProgram

inductive Schedule : Claim → Claim → Type 1 where
  | done (A : Claim) : Schedule A A
  | more {A B C : Claim} : Reduction A B → Schedule B C → Schedule A C

namespace Schedule
def append : {A B C : Claim} → Schedule A B → Schedule B C → Schedule A C
  | _, _, _, .done _, q => q
  | _, _, _, .more a tail, q => .more a (tail.append q)

def length : {A B : Claim} → Schedule A B → ℕ
  | _, _, .done _ => 0
  | _, _, .more _ t => t.length+1

theorem length_append {A B C} (p : Schedule A B) (q : Schedule B C) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | done => simp [append, length]
  | more a t ih => simp only [append, length, ih]; omega
end Schedule

namespace Block
def schedule : {A B : Claim} → Block A B → Schedule A B
  | _, _, .skip _ => .done _
  | _, _, .atom a => .more a (.done _)
  | _, _, .seq p q => p.schedule.append q.schedule

theorem schedule_length {A B} (p : Block A B) : p.schedule.length = p.length := by
  induction p with
  | skip => rfl
  | atom => rfl
  | seq p q hp hq => simp [schedule, Schedule.length_append, hp, hq, length]
end Block

/-- The current claim and the statically known remainder advance in lockstep.
The identity transition after the final round makes natural-number indexing total. -/
structure Cursor (B : Claim) where
  input : Claim
  tail : Schedule input B

namespace Cursor
variable {B : Claim}

def next : Cursor B → Cursor B
  | ⟨_, .done _⟩ => ⟨_, .done _⟩
  | ⟨_, .more _ t⟩ => ⟨_, t⟩

private def identityRow (A : Claim) : Reduction A A where
  Msg := Unit
  Rand := Unit
  finite := inferInstance
  advance s _ _ := s
  error := 0
  nonneg := le_rfl
  sound s _ h := by simp [h, Conditioning.prob_false]

noncomputable def head : {B : Claim} → (c : Cursor B) → Reduction c.input c.next.input
  | _, ⟨_, .done A⟩ => identityRow A
  | _, ⟨_, .more a _⟩ => a

def drop (c : Cursor B) : ℕ → Cursor B
  | 0 => c
  | j+1 => (c.drop j).next
end Cursor

namespace Block
variable {A B : Claim} (p : Block A B)
def cursor (j : ℕ) : Cursor B := (Cursor.mk A p.schedule).drop j

/-- A message may be decoded from an arbitrary raw string. The fresh coin
map is bijective so the source IOP and stage sample the same distribution. -/
structure Layout (Msg Rand : ℕ → Type) where
  message : (j : ℕ) → Msg (j+1) → (p.cursor j).head.Msg
  challenge : (j : ℕ) → Rand (j+1) → (p.cursor j).head.Rand
  uniform : ∀ j, j < p.length → ∃ e : Rand (j+1) ≃ (p.cursor j).head.Rand,
    ∀ r, challenge j r = e r

noncomputable def compile {Stmt : Type} {Msg Rand : ℕ → Type} (x₀ : Stmt → A.State)
    (wire : p.Layout Msg Rand) : CausalRounds.Program Stmt Msg Rand where
  State j := (p.cursor j).input.State
  start := x₀
  advance j _ s m r := (p.cursor j).head.advance s (wire.message j m) (wire.challenge j r)
  valid j _ := (p.cursor j).input.valid

/-- The compiler discharges the later-round ClaimChain premise for *every*
physical message and challenge prefix. Concatenations and loops require no
protocol-specific soundness obligations beyond the rows' certificates. -/
theorem compiled_step {Stmt : Type} {Msg Rand : ℕ → Type} [∀ j, Fintype (Rand j)]
    (x₀ : Stmt → A.State) (wire : p.Layout Msg Rand) (j : ℕ) (hj : j < p.length) (x : Stmt)
    (pf : Seq Msg (j+1)) (ρ : Seq Rand j)
    (h : CausalRounds.chain (p.compile x₀ wire) j x (pf.take j (Nat.le_succ _)) ρ = false) :
    prob (fun r => CausalRounds.chain (p.compile x₀ wire) (j+1) x pf (ρ.snoc r))
      ≤ (p.cursor j).head.error := by
  apply CausalRounds.chain_step (p.compile x₀ wire) (fun k _ => (p.cursor (k-1)).head.error) j _ x pf ρ h
  intro _ s m hf
  let site := (p.cursor j).head
  let inst := site.finite
  obtain ⟨e, he⟩ := wire.uniform j hj
  have bound := (@Conditioning.prob_comp_equiv (Rand (j+1)) site.Rand _ inst e
    (fun r => (p.cursor (j+1)).input.valid (site.advance s (wire.message j m) r))).le.trans
    (site.sound _ _ hf)
  convert bound using 1
  · apply congrArg prob
    funext r
    exact congrArg (fun q => (p.cursor (j+1)).input.valid (site.advance s (wire.message j m) q)) (he r)
  · rfl

section Knowledge
open IOPKnowledge.ClaimChain
variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
    [∀ j, Fintype (Rand j)] (π : IOP Stmt Wit Sym len Rand Coins)
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (D : Stmt → ProofString Sym len 1 → Wit)
    (x₀ : Stmt → A.State) (wire : p.Layout (ProofString Sym len) Rand)

/-- Public-coin IOP knowledge with its named first-message extractor. The client
supplies the protocol's round count, terminal decision correspondence, and first
round knowledge bound. All later error rows and nonnegativity come from the AST. -/
theorem compiled_knowledge (count : π.rounds = p.length) (nonempty : 0 < p.length)
    (terminal : ∀ x pf ρ, CausalRounds.chain (p.compile x₀ wire) π.rounds x pf ρ = π.decision x pf ρ)
    (first : ∀ x (m : ProofString Sym len 1), ¬ R x (D x m) →
      prob (fun r => (p.cursor 1).input.valid
        ((p.cursor 0).head.advance (x₀ x) (wire.message 0 m) (wire.challenge 0 r))) ≤ (p.cursor 0).head.error) :
    let hk : 0 < π.rounds := count ▸ nonempty
    let c := CausalRounds.chain (p.compile x₀ wire)
    KnowledgeSoundWith π R (fun k _ => (p.cursor (k-1)).head.error) Unit
      (firstMessageExtractor π D hk)
      (nativeState π R D (chainBad c) hk (terminalLaw_of_chain π R D hk c terminal)) := by
  have hk : 0 < π.rounds := by omega
  apply knowledgeSoundWith_of_claimChain π R D hk
  · exact terminal
  · intro x n _
    exact (p.cursor n).head.nonneg
  · intro x pf ρ hf
    have h := first x _ hf
    convert h using 1
    apply congrArg prob
    funext r
    simp only [CausalRounds.chain, CausalRounds.eval, Seq.snoc, Fin.snoc_last]
    rfl
  · intro x n hn pf ρ hf
    exact p.compiled_step x₀ wire (n+1) (by omega) x pf ρ hf
end Knowledge
end Block
end StageProgram

namespace StageProgram.Schedule

def Tape : {A B : Claim} → Schedule A B → Type
  | _, _, .done _ => Unit
  | _, _, .more row t => (row.Msg × row.Rand) × t.Tape

def run : {A B : Claim} → (s : Schedule A B) → A.State → s.Tape → B.State
  | _, _, .done _, x, _ => x
  | _, _, .more row tail, x, t => tail.run (row.advance x t.1.1 t.1.2) t.2

def concat : {A B C : Claim} → (p : Schedule A B) → (q : Schedule B C) →
    p.Tape → q.Tape → (p.append q).Tape
  | _, _, _, .done _, _, _, y => y
  | _, _, _, .more _ t, q, x, y => (x.1, t.concat q x.2 y)

theorem run_concat {A B C} (p : Schedule A B) (q : Schedule B C) (s : A.State) (x : p.Tape) (y : q.Tape) :
    (p.append q).run s (p.concat q x y) = q.run (p.run s x) y := by
  induction p with
  | done => rfl
  | more row t ih => exact ih q _ x.2 y

end StageProgram.Schedule

namespace StageProgram.Block

def flatten : {A B : Claim} → (p : Block A B) → p.Transcript → p.schedule.Tape
  | _, _, .skip _, _ => ()
  | _, _, .atom _, t => (t, ())
  | _, _, .seq p q, t => p.schedule.concat q.schedule (p.flatten t.1) (q.flatten t.2)

/-- The exact schedule consumed by the IOP compiler executes the authored
abstract syntax tree on the same messages and coins, independent of the client. -/
theorem run_flatten {A B} (p : Block A B) (s : A.State) (t : p.Transcript) :
    p.schedule.run s (p.flatten t) = p.run s t := by
  induction p with
  | skip => rfl
  | atom => rfl
  | seq p q hp hq =>
    change (p.schedule.append q.schedule).run s (p.schedule.concat q.schedule (p.flatten t.1) (q.flatten t.2))
      = q.run (p.run s t.1) t.2
    rw [Schedule.run_concat, hp, hq]

end StageProgram.Block
