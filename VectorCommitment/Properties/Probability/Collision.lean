import VectorCommitment.Properties.Probability.RandomOracle
import Mathlib.Basic.ENNReal.Basic

/-!
# The collision error expression

`collisionBound κ q = q(q-1)/2^(κ+1)` is the probability bound of
`coupling_trace_le_collisionBound` in `AdaptiveCollision.lean`: a computation
spending at most `q` queries to a `κ`-bit random oracle produces a colliding
trace with at most this probability.
-/

namespace VectorCommitment.Probability

/-- The concrete collision error expression `q(q-1) / 2^(κ+1)`.
    `κ` is the digest bit-length; `q` is the adversary's RO query budget. -/
noncomputable def collisionBound (κ q : Nat) : ENNReal :=
  (q * (q - 1) : ENNReal) / 2 ^ (κ + 1)

end VectorCommitment.Probability
