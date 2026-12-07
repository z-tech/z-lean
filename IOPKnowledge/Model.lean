import IOPKnowledge.Encoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A public-coin IOP model with round errors, budgets and a named statement relation. -/
namespace ProofTargets
open IOPContract
open scoped BigOperators

structure Bounds (Stmt : Type) where
  knowledgeError : Nat → Stmt → ℚ
  privacyError : Stmt → ℚ
  queries : Nat → Stmt → Nat

structure Budgets (Stmt : Type) where
  knowledge : Stmt → ℚ
  privacy : Stmt → ℚ

/-- Protocol data only. No completeness, extraction or simulation evidence. -/
structure Model (F Stmt Wit : Type) (R : Stmt → Wit → Prop) where
  len : Nat → Nat
  Rand : Nat → Type
  Coins : Type
  protocol : IOP Stmt Wit (fun _ => F) len Rand Coins
  coinsFinite : Fintype Coins
  coinsNonempty : Nonempty Coins
  randomFinite : ∀ j, Fintype (Rand j)
  randomNonempty : ∀ j, Nonempty (Rand j)
  relationDecidable : ∀ x w, Decidable (R x w)
  bounds : Bounds Stmt
  budgets : Budgets Stmt

namespace Model
variable {F Stmt Wit : Type} {R : Stmt → Wit → Prop}

def Completeness (m : Model F Stmt Wit R) : Prop :=
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  m.protocol.Complete R

def KnowledgeSoundness (m : Model F Stmt Wit R) : Prop :=
  letI := m.randomFinite
  letI := m.randomNonempty
  letI := m.relationDecidable
  m.protocol.KnowledgeSound R m.bounds.knowledgeError

def HonestVerifierZK (m : Model F Stmt Wit R) : Prop :=
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  m.protocol.ZeroKnowledge R m.bounds.privacyError

def QueryBound (m : Model F Stmt Wit R) : Prop :=
  m.protocol.QueryComplexity m.bounds.queries

/-- Excludes negative or vacuous error budgets; not a concrete security level. -/
def BoundsValid (m : Model F Stmt Wit R) : Prop :=
  ∀ x,
    (∀ j : Fin m.protocol.rounds, 0 ≤ m.bounds.knowledgeError (j.val + 1) x) ∧
    0 ≤ m.bounds.privacyError x ∧
    0 ≤ m.budgets.knowledge x ∧ m.budgets.knowledge x < 1 ∧
    0 ≤ m.budgets.privacy x ∧ m.budgets.privacy x < 1 ∧
    (∑ j : Fin m.protocol.rounds, m.bounds.knowledgeError (j.val + 1) x) ≤
      m.budgets.knowledge x ∧
    m.bounds.privacyError x ≤ m.budgets.privacy x

def Contract (m : Model F Stmt Wit R) : Prop :=
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  letI := m.relationDecidable
  m.protocol.Fulfils R m.bounds.knowledgeError m.bounds.privacyError m.bounds.queries

/-- Intended mathematical IOP capstone for a SPECIFIC implemented Model. -/
def Capstone (m : Model F Stmt Wit R) : Prop :=
  m.Contract ∧ m.BoundsValid

/-- Mechanical assembly only. The substantive five premises must be proved for
the concrete protocol; this theorem supplies none of their security arguments. -/
theorem capstone_of_parts (m : Model F Stmt Wit R)
    (complete : m.Completeness) (sound : m.KnowledgeSoundness)
    (zk : m.HonestVerifierZK) (queries : m.QueryBound) (bounds : m.BoundsValid) :
    m.Capstone := by
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  letI := m.relationDecidable
  exact ⟨⟨complete, sound, zk, queries⟩, bounds⟩

end Model
end ProofTargets

namespace ProofTargets.Model
open IOPContract

variable {F X W X' W' : Type} {R : X → W → Prop} {R' : X' → W' → Prop}

/-- Realize a second statement relation with the same protocol and evaluate the error and query
ledgers at its encoded public input. -/
noncomputable def pullback (m : Model F X W R) (e : Encoding R R') : Model F X' W' R' where
  len := m.len
  Rand := m.Rand
  Coins := m.Coins
  protocol := m.protocol.pullback e.stmt e.encode
  coinsFinite := m.coinsFinite
  coinsNonempty := m.coinsNonempty
  randomFinite := m.randomFinite
  randomNonempty := m.randomNonempty
  relationDecidable := fun _ _ => Classical.propDecidable _
  bounds := ⟨fun j x => m.bounds.knowledgeError j (e.stmt x),
    m.bounds.privacyError ∘ e.stmt, fun j x => m.bounds.queries j (e.stmt x)⟩
  budgets := ⟨m.budgets.knowledge ∘ e.stmt, m.budgets.privacy ∘ e.stmt⟩

theorem capstone_pullback (m : Model F X W R) (e : Encoding R R') (h : m.Capstone) :
    (m.pullback e).Capstone := by
  letI := m.coinsFinite
  letI := m.coinsNonempty
  letI := m.randomFinite
  letI := m.randomNonempty
  letI := m.relationDecidable
  letI := (m.pullback e).relationDecidable
  exact ⟨IOP.Fulfils.pullback m.protocol h.1 e, fun x => h.2 (e.stmt x)⟩

end ProofTargets.Model
