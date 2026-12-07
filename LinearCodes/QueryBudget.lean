import Mathlib.Data.PNat.Basic

namespace LinearCodes.QueryBudget

/-- The sampled code dimension at a fixed padding guess. -/
structure Candidate where
  pad : ℕ
  domain : ℕ+
  radius : ℕ
  queries : ℕ
  deriving DecidableEq, Repr

/-- A sampling budget can size its domain independently of the actual message
width (for example, via a preselected table). -/
structure Policy where
  dimension : ℕ → ℕ
  domain : ℕ → ℕ+
  count : ℕ+ → ℕ → ℕ

def Policy.atPad (p : Policy) (pad : ℕ) : Candidate :=
  let dim := p.dimension pad
  let n := p.domain dim
  let radius := ((n : ℕ) - dim) / 2
  ⟨pad, n, radius, p.count n radius⟩

/-- Exhaustion, an unusable radius, a missing query count and a fixed point
are independent outcomes. Clients select their own interpretation of each. -/
inductive Result (p : Policy) where
  | exhausted
  | badRadius (pad : ℕ)
  | missing (pad : ℕ)
  | found (pad : ℕ) (pos : 0 < (p.atPad pad).radius)
      (existsCount : (p.atPad pad).queries ≠ 0) (fits : (p.atPad pad).queries ≤ pad)

def search (p : Policy) : ℕ → ℕ → Result p
  | 0, _ => .exhausted
  | f+1, pad =>
    let c := p.atPad pad
    if hr : c.radius = 0 then .badRadius pad
    else if ht : c.queries = 0 then .missing pad
    else if fits : c.queries ≤ pad then .found pad (Nat.pos_of_ne_zero hr) ht fits
    else search p f c.queries

/-- A sentinel-based generator returns its last sampled candidate on failure. -/
def Result.defaulted {p : Policy} : Result p → Candidate
  | .exhausted => ⟨0, 1, 0, 0⟩
  | .badRadius k | .missing k | .found k .. => p.atPad k

theorem Result.defaulted_count {p : Policy} (r : Result p) :
    r.defaulted.queries = 0 ∨ r.defaulted.queries = p.count r.defaulted.domain r.defaulted.radius := by
  cases r <;> first | exact Or.inl rfl | exact Or.inr rfl

end LinearCodes.QueryBudget
