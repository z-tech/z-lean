import IOPKnowledge.Stage.RepCursor

/-! # Cursors of `seq`

`(seq p q).cursor j` is `p`'s cursor with `q` appended for `j ≤ p.length`, and `q`'s cursor
`j - p.length` after; every cursor at or past the end is the `done` cursor. -/
open IOPContract StageProgram

namespace StageProgram
variable {A B C : Claim}

/-- extend a cursor's remaining schedule -/
def Cursor.appendTail (c : Cursor B) (t : Schedule B C) : Cursor C := ⟨c.input, c.tail.append t⟩

theorem Cursor.drop_done (j : ℕ) : (Cursor.mk B (.done B)).drop j = ⟨B, .done B⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Cursor.drop, ih]; rfl

theorem Cursor.tail_length_drop (s : Schedule A B) :
    ∀ j, ((Cursor.mk A s).drop j).tail.length = s.length - j
  | 0 => by simp [Cursor.drop]
  | j+1 => by
      rw [Cursor.drop, ← Nat.sub_sub, ← Cursor.tail_length_drop s j]
      generalize (Cursor.mk A s).drop j = c
      rcases c with ⟨_, _ | ⟨_, t⟩⟩ <;> rfl

theorem Cursor.drop_length (s : Schedule A B) : (Cursor.mk A s).drop s.length = ⟨B, .done B⟩ := by
  have h := Cursor.tail_length_drop s s.length
  rw [Nat.sub_self] at h
  generalize (Cursor.mk A s).drop s.length = c at h
  rcases c with ⟨_, _ | ⟨_, t⟩⟩
  · rfl
  · simp [Schedule.length] at h

/-- **Past the end**: every cursor at or after the length is the `done` cursor. -/
theorem Block.cursor_ge_length (p : Block A B) {j : ℕ} (h : p.length ≤ j) : p.cursor j = ⟨B, .done B⟩ := by
  rw [Block.cursor, show j = (j - p.length) + p.schedule.length by rw [Block.schedule_length]; omega,
    Cursor.drop_add, Cursor.drop_length, Cursor.drop_done]

theorem Cursor.drop_append_le (s : Schedule A B) (t : Schedule B C) :
    ∀ j, j ≤ s.length → (Cursor.mk A (s.append t)).drop j = ((Cursor.mk A s).drop j).appendTail t
  | 0, _ => rfl
  | j+1, h => by
      rw [Cursor.drop, Cursor.drop_append_le s t j (by omega), Cursor.drop]
      have hl := Cursor.tail_length_drop s j
      generalize (Cursor.mk A s).drop j = c at hl
      rcases c with ⟨_, _ | ⟨_, u⟩⟩
      · simp [Schedule.length] at hl; omega
      · rfl

theorem Cursor.drop_append_ge (s : Schedule A B) (t : Schedule B C) (k : ℕ) :
    (Cursor.mk A (s.append t)).drop (k + s.length) = (Cursor.mk B t).drop k := by
  rw [Cursor.drop_add, Cursor.drop_append_le s t _ le_rfl, Cursor.drop_length]; rfl

/-- **Left phase of a sequence**: the cursor is the left block's, with the right schedule appended. -/
theorem Block.cursor_seq_left (p : Block A B) (q : Block B C) {j : ℕ} (h : j ≤ p.length) :
    (Block.seq p q).cursor j = (p.cursor j).appendTail q.schedule :=
  Cursor.drop_append_le _ _ j (by rw [Block.schedule_length]; exact h)

/-- **Right phase of a sequence**: the cursor is the right block's, shifted. -/
theorem Block.cursor_seq_right (p : Block A B) (q : Block B C) (k : ℕ) :
    (Block.seq p q).cursor (k + p.length) = q.cursor k := by
  rw [Block.cursor, Block.schedule, ← Block.schedule_length p]; exact Cursor.drop_append_ge _ _ k

/-- the input claim is unchanged by appending -/
theorem Block.input_seq_left (p : Block A B) (q : Block B C) {j : ℕ} (h : j ≤ p.length) :
    ((Block.seq p q).cursor j).input = (p.cursor j).input := by
  rw [Block.cursor_seq_left p q h]; rfl

theorem Block.input_seq_right (p : Block A B) (q : Block B C) (k : ℕ) :
    ((Block.seq p q).cursor (k + p.length)).input = (q.cursor k).input := by
  rw [Block.cursor_seq_right]

end StageProgram

-- ### checks: the per-shape lemmas of the clients follow in one line each
example (a : Reduction A A) (n j : ℕ) (h : n ≤ j) :
    ((Block.atom a).repeatBlock n).cursor j = ⟨A, .done A⟩ :=
  Block.cursor_ge_length _ (by rw [Block.length_repeat]; exact h)

example (row0 : Reduction A C) (a : Reduction C C) (n j : ℕ) :
    (Block.seq (.atom row0) ((Block.atom a).repeatBlock n)).cursor (j + 1) = ⟨C, Schedule.rep a (n - j)⟩ := by
  refine (Block.cursor_seq_right (.atom row0) _ j).trans ?_
  rw [Block.cursor, Block.schedule_repeat, Cursor.drop_rep]
