import IOPKnowledge.Stage.Honest

/-! # Cursors of a repeated row -/
open IOPContract StageProgram

namespace StageProgram
variable {A : Claim}

def Schedule.rep (a : Reduction A A) : ℕ → Schedule A A
  | 0 => .done A
  | k+1 => .more a (Schedule.rep a k)

theorem Schedule.rep_append (a : Reduction A A) (k : ℕ) :
    (Schedule.rep a k).append (.more a (.done A)) = Schedule.rep a (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Schedule.rep, Schedule.append] at ih ⊢; rw [ih]

theorem Block.schedule_repeat (a : Reduction A A) (n : ℕ) :
    ((Block.atom a).repeatBlock n).schedule = Schedule.rep a n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Block.repeatBlock, Block.schedule, ih]; exact Schedule.rep_append a n

theorem Block.length_repeat (a : Reduction A A) (n : ℕ) : ((Block.atom a).repeatBlock n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Block.repeatBlock, Block.length, ih]

theorem Cursor.drop_add {B : Claim} (c : Cursor B) (j k : ℕ) : c.drop (j + k) = (c.drop k).drop j := by
  induction j with
  | zero => simp [Cursor.drop]
  | succ j ih => rw [Nat.succ_add, Cursor.drop, ih]; rfl

theorem Cursor.drop_rep (a : Reduction A A) (n j : ℕ) :
    (Cursor.mk A (Schedule.rep a n)).drop j = ⟨A, Schedule.rep a (n - j)⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Cursor.drop, ih]
    rcases Nat.lt_or_ge j n with h | h
    · obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      rw [hk, show n - (j+1) = k by omega]; rfl
    · rw [show n - j = 0 by omega, show n - (j+1) = 0 by omega]; rfl

end StageProgram
