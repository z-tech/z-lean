import Mathlib.Data.Fin.Basic

/-! A prefix of dependent round messages determines the state it computes.
A projection into a smaller state can discard some messages and some state
fields. Relating each step relates the projected runs at every prefix. -/
namespace IOPKnowledge.PrefixScan
universe u v w
variable {M : ℕ → Type u} {S : Type v}

def eval (init : S) (advance : (i : ℕ) → M i → S → S) :
    (n : ℕ) → ((i : Fin n) → M i.val) → S
  | 0, _ => init
  | n+1, inputs =>
      advance n (inputs (Fin.last n)) (eval init advance n (fun i => inputs i.castSucc))

/-- Refinement into the same evaluator for a projection of a concrete machine.
Only the bounded prefix is needed to compute the observation. -/
theorem projects {X : ℕ → Type w} (state : (i : ℕ) → X i) (project : (i : ℕ) → X i → S)
    (init : S) (advance : (i : ℕ) → M i → S → S) (input : (i : ℕ) → M i)
    (start : project 0 (state 0) = init)
    (step : ∀ i, project (i+1) (state (i+1)) = advance i (input i) (project i (state i))) :
    ∀ n, project n (state n) = eval init advance n (fun i => input i.val)
  | 0 => start
  | n+1 => (step n).trans (congrArg (advance n (input n)) (projects state project init advance input start step n))

/-- Two frames with equal initial observations and equal observed inputs
through the cut have the same resulting observation. -/
theorem agree (advance : (i : ℕ) → M i → S → S) {x y : S} {n : ℕ} {p q : (i : Fin n) → M i.val}
    (start : x = y) (inputs : ∀ i, p i = q i) :
    eval x advance n p = eval y advance n q := by rw [start, funext inputs]
end IOPKnowledge.PrefixScan
