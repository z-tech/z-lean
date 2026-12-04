import IOPKnowledge.Stages
import Mathlib.Tactic.LinearCombination

/-! # Example: an `n`-round fold equality test

State: a pair of length-`N` vectors (oracle `f`, claimed `g`); valid iff `f = g`. Round: the
verifier draws `r`, both vectors fold as `v'(i) = v(2i) + r * v(2i+1)` (zero past the end).
Soundness per round: a nonzero difference stays nonzero except for at most one `r`. -/

open IOPContract StageProgram

namespace StageExamples.FoldClient
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] (N : ℕ)

-- ### glue: claim and fold (definitions)
def at? (v : Fin N → F) (k : ℕ) : F := if h : k < N then v ⟨k, h⟩ else 0

def fold (v : Fin N → F) (r : F) : Fin N → F := fun i => at? F N v (2*i) + r * at? F N v (2*i+1)

def claim : Claim where
  State := (Fin N → F) × (Fin N → F)
  valid s := decide (s.1 = s.2)

-- ### math: a fold of a nonzero difference vanishes for at most one challenge
omit [Fintype F] [DecidableEq F] in
theorem fold_sub (f g : Fin N → F) (r : F) : fold F N f r - fold F N g r = fold F N (f - g) r := by
  funext i; simp only [fold, at?, Pi.sub_apply]; split_ifs <;> ring

omit [Fintype F] in
/-- at most one bad challenge -/
theorem bad_unique (d : Fin N → F) (hd : d ≠ 0) :
    ∃ r0 : F, ∀ r, fold F N d r = 0 → r = r0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hd
  -- the fold coordinate containing position k
  have hk2 : k.val / 2 < N := lt_of_le_of_lt (Nat.div_le_self _ _) k.2
  let i : Fin N := ⟨k.val / 2, hk2⟩
  by_cases hodd : at? F N d (2*i+1) = 0
  · refine ⟨0, fun r hr => ?_⟩
    exfalso
    have h0 := congrFun hr i
    simp only [fold, hodd, mul_zero, add_zero, Pi.zero_apply] at h0
    -- then the even entry is zero, and k is the even or odd entry
    rcases Nat.even_or_odd k.val with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : 2 * (i : ℕ) = k.val := by simp [i]; omega
      simp only [at?, this, k.2, dite_true] at h0; exact hk h0
    · have : 2 * (i : ℕ) + 1 = k.val := by simp [i]; omega
      simp only [at?, this, k.2, dite_true] at hodd; exact hk hodd
  · refine ⟨-(at? F N d (2*i)) / at? F N d (2*i+1), fun r hr => ?_⟩
    have h0 := congrFun hr i
    simp only [fold, Pi.zero_apply] at h0
    field_simp
    linear_combination h0

/-- the per-round error bound in the counting carrier -/
theorem round_sound (s : (Fin N → F) × (Fin N → F)) (hs : s.1 ≠ s.2) :
    prob (fun r : F => decide (fold F N s.1 r = fold F N s.2 r)) ≤ 1 / Fintype.card F := by
  obtain ⟨r0, hr0⟩ := bad_unique F N (s.1 - s.2) (sub_ne_zero.mpr hs)
  rw [IOPKnowledge.Conditioning.prob_fiber_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : (Finset.univ.filter fun r : F => decide (fold F N s.1 r = fold F N s.2 r) = true) ⊆ {r0} := by
    intro r hr
    simp only [Finset.mem_filter, decide_eq_true_eq] at hr
    simpa using hr0 r (by rw [← fold_sub]; exact sub_eq_zero.mpr hr.2)
  exact_mod_cast (Finset.card_le_card this).trans (by simp)

-- ### glue: the Stages record and the composed protocol
def round : Reduction (claim F N) (claim F N) where
  Msg := Unit
  Rand := F
  finite := inferInstance
  advance s _ r := (fold F N s.1 r, fold F N s.2 r)
  error := 1 / Fintype.card F
  nonneg := by positivity
  sound s _ h := round_sound F N s (by simpa [claim] using h)

def protocol (n : ℕ) : Block (claim F N) (claim F N) := (Block.atom (round F N)).repeatBlock n

/-- every round of the composed protocol meets its own budget against every adversary -/
theorem protocol_certified (n : ℕ) : (protocol F N n).Certified := Block.certified _

end StageExamples.FoldClient
