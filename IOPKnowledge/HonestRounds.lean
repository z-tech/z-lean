import Mathlib.Data.Nat.Basic

/-! Replay of honest reductions. Residual claims are indexed by the number
of challenges consumed and the number of variables remaining. An implementation
may store a different, dependent state and need only expose the running value. -/
namespace IOPKnowledge.HonestRounds

theorem tracks {A : Type*} {n : ℕ} (actual : ℕ → A) (residual : ℕ → ℕ → A)
    (advance : Fin n → A → A) (start : actual 0 = residual 0 n)
    (wire : ∀ j : Fin n, actual (j.val+1) = advance j (actual j))
    (honest : ∀ (j : Fin n) r, j.val+1+r = n → advance j (residual j (r+1)) = residual (j.val+1) r) :
    ∀ j r, j+r = n → actual j = residual j r
  | 0, r, eq => by simpa [← eq] using start
  | j+1, r, eq => by
    let i : Fin n := ⟨j, by omega⟩
    rw [wire i, tracks actual residual advance start wire honest j (r+1) (by omega)]
    exact honest i r eq

end IOPKnowledge.HonestRounds
