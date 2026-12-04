import Mathlib.Data.List.Basic

/-! Certified search for a protocol configuration. Missing candidates permit fallback.
Exhaustion aborts the search. Both outcomes propagate through dependent stages. -/
namespace IOPKnowledge.CheckedSearch

inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | no | abort
  deriving DecidableEq, Repr

namespace Outcome
variable {α β ι : Type}

def bind : Outcome α → (α → Outcome β) → Outcome β
  | .ok a, f => f a
  | .no, _ => .no
  | .abort, _ => .abort

def getD : Outcome α → α → α
  | .ok a, _ => a
  | _, fallback => fallback

theorem bind_ok {x : Outcome α} {f : α → Outcome β} {b : β} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind]

def first (tryAt : ι → Outcome α) : List ι → Outcome α
  | [] => .no
  | i :: is => match tryAt i with
    | .no => first tryAt is
    | other => other

theorem first_ok {tryAt : ι → Outcome α} {a : α} :
    ∀ {is}, first tryAt is = .ok a → ∃ i ∈ is, tryAt i = .ok a
  | [], h => by cases h
  | i :: is, h => by
    simp only [first] at h
    cases e : tryAt i with
    | no =>
      rw [e] at h
      obtain ⟨j, hj, found⟩ := first_ok h
      exact ⟨j, List.mem_cons_of_mem _ hj, found⟩
    | abort => simp [e] at h
    | ok b =>
      simp [e] at h
      exact ⟨i, List.mem_cons_self, h ▸ e⟩

/-- Follow successful transitions until a terminal state or the fuel bound. -/
def path (stop : α → Bool) (next : α → Outcome α) : ℕ → α → Outcome (List α)
  | 0, _ => .abort
  | f+1, a => if stop a then .ok [] else
    (next a).bind fun b => (path stop next f b).bind fun bs => .ok (b :: bs)

theorem path_all {stop : α → Bool} {next : α → Outcome α} {P : α → Prop}
    (step : ∀ a b, next a = .ok b → P b) :
    ∀ f a bs, path stop next f a = .ok bs → ∀ b ∈ bs, P b
  | 0, _, _, h => by cases h
  | f+1, a, bs, h => by
    simp only [path] at h
    split at h
    · cases h; simp
    · obtain ⟨b, hb, tail⟩ := bind_ok.mp h
      obtain ⟨rest, hr, eq⟩ := bind_ok.mp tail
      cases eq
      simpa using And.intro (step a b hb) (path_all step f b rest hr)

end Outcome
end IOPKnowledge.CheckedSearch
