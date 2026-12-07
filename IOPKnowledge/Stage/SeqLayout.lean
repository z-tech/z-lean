import IOPKnowledge.Stage.SeqCursor

/-! # Layouts of `seq`

The right phase is indexed as `p.length + k`, so `p.length + (k+1)` reduces to `(p.length + k) + 1`
and no index casts reach the client. `Block.Layout.seq` combines the phases' layouts. -/
open IOPContract StageProgram IOPKnowledge.ObservedVerifier

namespace StageProgram
variable {A B C : Claim}

-- ### generic transports along cursor equalities
theorem Cursor.advance_heq {D : Claim} {cur cur' : Cursor D} (h : cur = cur')
    (s : cur.input.State) (s' : cur'.input.State) (hs : HEq s s')
    (m : cur.head.Msg) (m' : cur'.head.Msg) (hm : HEq m m')
    (r : cur.head.Rand) (r' : cur'.head.Rand) (hr : HEq r r') :
    HEq (cur.head.advance s m r) (cur'.head.advance s' m' r') := by
  subst h; cases hs; cases hm; cases hr; rfl

theorem Cursor.advance_appendTail_heq {c : Cursor B} {t : Schedule B C} {I D : Claim} {a : Reduction I D}
    {u : Schedule D B} (hc : c = ⟨I, .more a u⟩) {cur : Cursor C} (hcur : cur = c.appendTail t)
    (s : cur.input.State) (s' : c.input.State) (hs : HEq s s')
    (m : cur.head.Msg) (m' : c.head.Msg) (hm : HEq m m')
    (r : cur.head.Rand) (r' : c.head.Rand) (hr : HEq r r') :
    HEq (cur.head.advance s m r) (c.head.advance s' m' r') := by
  subst hcur; subst hc; cases hs; cases hm; cases hr; rfl

theorem Cursor.valid_heq {D : Claim} {cur cur' : Cursor D} (h : cur = cur')
    (s : cur.input.State) (s' : cur'.input.State) (hs : HEq s s') :
    cur.input.valid s = cur'.input.valid s' := by
  subst h; cases hs; rfl

-- ### cursors of a sequence, in the offset-left form
variable (p : Block A B) (q : Block B C)

theorem Block.cursor_seq_right' (k : ℕ) : (Block.seq p q).cursor (p.length + k) = q.cursor k := by
  rw [Nat.add_comm]; exact Block.cursor_seq_right p q k

theorem Block.cursor_more {j : ℕ} (h : j < p.length) :
    ∃ (I D : Claim) (a : Reduction I D) (u : Schedule D B), p.cursor j = ⟨I, .more a u⟩ := by
  have hl := Cursor.tail_length_drop p.schedule j
  rw [Block.schedule_length] at hl
  unfold Block.cursor
  generalize (Cursor.mk A p.schedule).drop j = c at hl ⊢
  rcases c with ⟨I, _ | ⟨a, u⟩⟩
  · simp [Schedule.length] at hl; omega
  · exact ⟨I, _, a, u, rfl⟩

theorem Block.head_seq_left {j : ℕ} (h : j < p.length) :
    ((Block.seq p q).cursor j).head.Msg = (p.cursor j).head.Msg ∧
    ((Block.seq p q).cursor j).head.Rand = (p.cursor j).head.Rand := by
  rw [Block.cursor_seq_left p q h.le]
  obtain ⟨I, D, a, u, hc⟩ := Block.cursor_more p h
  rw [hc]; exact ⟨rfl, rfl⟩

theorem Block.head_seq_ge {j : ℕ} (h : p.length ≤ j) :
    ((Block.seq p q).cursor j).head.Msg = (q.cursor (j - p.length)).head.Msg ∧
    ((Block.seq p q).cursor j).head.Rand = (q.cursor (j - p.length)).head.Rand := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Block.cursor_seq_right']; exact ⟨rfl, rfl⟩

-- ### the sequential layout
variable {Msg Rand : ℕ → Type} (wp : p.Layout Msg Rand)
  (wq : q.Layout (fun k => Msg (p.length + k)) (fun k => Rand (p.length + k)))

def Block.Layout.seq : (Block.seq p q).Layout Msg Rand where
  message j x := if h : j < p.length then cast (Block.head_seq_left p q h).1.symm (wp.message j x)
    else cast (Block.head_seq_ge p q (by omega)).1.symm
      (wq.message (j - p.length) (cast (congrArg Msg (by omega)) x))
  challenge j x := if h : j < p.length then cast (Block.head_seq_left p q h).2.symm (wp.challenge j x)
    else cast (Block.head_seq_ge p q (by omega)).2.symm
      (wq.challenge (j - p.length) (cast (congrArg Rand (by omega)) x))
  uniform j hj := by
    by_cases h : j < p.length
    · obtain ⟨e, he⟩ := wp.uniform j h
      exact ⟨e.trans (Equiv.cast (Block.head_seq_left p q h).2.symm), fun r => by simp [h, he]⟩
    · have hj' : j - p.length < q.length := by simp only [Block.length] at hj; omega
      obtain ⟨e, he⟩ := wq.uniform (j - p.length) hj'
      exact ⟨(Equiv.cast (congrArg Rand (by omega))).trans
        (e.trans (Equiv.cast (Block.head_seq_ge p q (by omega)).2.symm)), fun r => by simp [h, he]⟩

theorem Block.Layout.seq_left {j : ℕ} (h : j < p.length) (x : Msg (j+1)) (y : Rand (j+1)) :
    HEq ((Block.Layout.seq p q wp wq).message j x) (wp.message j x) ∧
    HEq ((Block.Layout.seq p q wp wq).challenge j y) (wp.challenge j y) := by
  simp only [Block.Layout.seq, dite_eq_left h]; exact ⟨cast_heq _ _, cast_heq _ _⟩

theorem Block.Layout.seq_right (k : ℕ) (x : Msg (p.length + k + 1)) (y : Rand (p.length + k + 1)) :
    HEq ((Block.Layout.seq p q wp wq).message (p.length + k) x) (wq.message k x) ∧
    HEq ((Block.Layout.seq p q wp wq).challenge (p.length + k) y) (wq.challenge k y) := by
  simp only [Block.Layout.seq, dite_eq_right (show ¬ p.length + k < p.length by omega)]
  have key : ∀ k' (_ : k' = k) (x' : Msg (p.length + (k'+1))) (y' : Rand (p.length + (k'+1))),
      HEq x' x → HEq y' y → HEq (wq.message k' x') (wq.message k x) ∧ HEq (wq.challenge k' y') (wq.challenge k y) := by
    intro k' hk; subst hk; intro x' y' hx hy; cases hx; cases hy; exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨h1, h2⟩ := key (p.length + k - p.length) (by omega) _ _ (cast_heq _ _) (cast_heq _ _)
  exact ⟨(cast_heq _ _).trans h1, (cast_heq _ _).trans h2⟩

end StageProgram
