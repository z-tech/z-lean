import IOPKnowledge.Stage.RepCursor

/-! # Head row plus repeated row

The cursor-indexed compiler on `seq (atom row0) (repeat (atom a) n)`. States, messages and
challenges past the head row are transported to the row's own types once, here, so clients reason
about iterated `a.advance` with no casts. -/
open IOPContract StageProgram

namespace StageProgram.HeadRepeat
variable {A C : Claim} (row0 : Reduction A C) (a : Reduction C C) (n : ℕ)

def block : Block A C := .seq (.atom row0) ((Block.atom a).repeatBlock n)

theorem length : (block row0 a n).length = 1 + n := by
  simp only [block, Block.length, Block.length_repeat]

theorem cursor_succ (j : ℕ) : (block row0 a n).cursor (j+1) = ⟨C, Schedule.rep a (n - j)⟩ := by
  rw [Block.cursor, Cursor.drop_add]
  show (Cursor.mk C ((Block.atom a).repeatBlock n).schedule).drop j = _
  rw [Block.schedule_repeat, Cursor.drop_rep]

theorem state (j : ℕ) : ((block row0 a n).cursor (j+1)).input.State = C.State := by
  rw [cursor_succ]

theorem msg {j : ℕ} (h : j < n) : ((block row0 a n).cursor (j+1)).head.Msg = a.Msg := by
  rw [cursor_succ, show n - j = (n - j - 1) + 1 by omega]; rfl

theorem rand {j : ℕ} (h : j < n) : ((block row0 a n).cursor (j+1)).head.Rand = a.Rand := by
  rw [cursor_succ, show n - j = (n - j - 1) + 1 by omega]; rfl

theorem msg_ge {j : ℕ} (h : ¬ j < n) : ((block row0 a n).cursor (j+1)).head.Msg = Unit := by
  rw [cursor_succ, show n - j = 0 by omega]; rfl

theorem rand_ge {j : ℕ} (h : ¬ j < n) : ((block row0 a n).cursor (j+1)).head.Rand = Unit := by
  rw [cursor_succ, show n - j = 0 by omega]; rfl

theorem step_cast {B : Claim} {cur : Cursor B} {t : Schedule C B} (hc : cur = ⟨C, .more a t⟩)
    (s : cur.input.State) (m : cur.head.Msg) (r : cur.head.Rand)
    (hs : cur.input.State = C.State) (hn : cur.next.input.State = C.State)
    (hm : cur.head.Msg = a.Msg) (hr : cur.head.Rand = a.Rand) :
    cast hn (cur.head.advance s m r) = a.advance (cast hs s) (cast hm m) (cast hr r) := by
  subst hc; rfl

/-- one transported step -/
theorem advance {j : ℕ} (h : j < n) (s : ((block row0 a n).cursor (j+1)).input.State)
    (m : ((block row0 a n).cursor (j+1)).head.Msg) (r : ((block row0 a n).cursor (j+1)).head.Rand) :
    cast (state row0 a n (j+1)) (((block row0 a n).cursor (j+1)).head.advance s m r) =
      a.advance (cast (state row0 a n j) s) (cast (msg row0 a n h) m) (cast (rand row0 a n h) r) :=
  step_cast a (by rw [cursor_succ, show n - j = (n - j - 1) + 1 by omega]; rfl) s m r _ _ _ _

theorem valid_cast {B : Claim} {cur : Cursor B} {t : Schedule C B} (hc : cur = ⟨C, t⟩)
    (s : cur.input.State) (hs : cur.input.State = C.State) :
    cur.input.valid s = C.valid (cast hs s) := by
  subst hc; rfl

theorem valid (j : ℕ) (s : ((block row0 a n).cursor (j+1)).input.State) :
    ((block row0 a n).cursor (j+1)).input.valid s = C.valid (cast (state row0 a n j) s) :=
  valid_cast (cursor_succ row0 a n j) s _


section Layout
variable {Msg Rand : ℕ → Type} (m0 : Msg 1 → row0.Msg) (mk : ∀ k, Msg (k+2) → a.Msg)
  (c0 : Rand 1 ≃ row0.Rand) (ck : ∀ k, Rand (k+2) ≃ a.Rand)

/-- the physical layout from per-row decoders and coin equivalences -/
def layout : (block row0 a n).Layout Msg Rand where
  message
    | 0 => m0
    | j+1 => fun m => if h : j < n then cast (msg row0 a n h).symm (mk j m) else cast (msg_ge row0 a n h).symm ()
  challenge
    | 0 => c0
    | j+1 => fun r => if h : j < n then cast (rand row0 a n h).symm (ck j r) else cast (rand_ge row0 a n h).symm ()
  uniform j hj := by
    rw [length] at hj
    match j, hj with
    | 0, _ => exact ⟨c0, fun _ => rfl⟩
    | j+1, hj =>
      have h : j < n := by omega
      exact ⟨(ck j).trans (Equiv.cast (rand row0 a n h).symm), fun r => by simp [h]⟩

theorem message_cast {j : ℕ} (h : j < n) (x : Msg (j+2)) :
    cast (msg row0 a n h) ((layout row0 a n m0 mk c0 ck).message (j+1) x) = mk j x := by
  simp [layout, h]

theorem challenge_cast {j : ℕ} (h : j < n) (x : Rand (j+2)) :
    cast (rand row0 a n h) ((layout row0 a n m0 mk c0 ck).challenge (j+1) x) = ck j x := by
  simp [layout, h]

variable {Stmt : Type} (x₀ : Stmt → A.State)

/-- the cast-free run of the head row and `j` repeated rows -/
def run (x : Stmt) : (j : ℕ) → Seq Msg (j+1) → Seq Rand (j+1) → C.State
  | 0, pf, ρ => row0.advance (x₀ x) (m0 (pf 0)) (c0 (ρ 0))
  | j+1, pf, ρ => a.advance (run x j (pf.take (j+1) (Nat.le_succ _)) (ρ.take (j+1) (Nat.le_succ _)))
      (mk j (pf (Fin.last (j+1)))) (ck j (ρ (Fin.last (j+1))))

/-- **The compiled program, transported, is the cast-free run.** -/
theorem eval_run (x : Stmt) : ∀ j, j ≤ n → ∀ (pf : Seq Msg (j+1)) (ρ : Seq Rand (j+1)),
    cast (state row0 a n j)
      (IOPKnowledge.CausalRounds.eval ((block row0 a n).compile x₀ (layout row0 a n m0 mk c0 ck)) x (j+1) pf ρ) =
      run row0 a m0 mk c0 ck x₀ x j pf ρ
  | 0, _, _, _ => rfl
  | j+1, hj, pf, ρ => by
      have h : j < n := by omega
      refine (advance row0 a n h _ _ _).trans ?_
      rw [eval_run x j (by omega)]
      simp [run, layout, h]

theorem valid_run (x : Stmt) (pf : Seq Msg (n+1)) (ρ : Seq Rand (n+1)) :
    IOPKnowledge.CausalRounds.chain ((block row0 a n).compile x₀ (layout row0 a n m0 mk c0 ck)) (n+1) x pf ρ =
      C.valid (run row0 a m0 mk c0 ck x₀ x n pf ρ) := by
  refine (valid row0 a n n _).trans ?_
  rw [eval_run row0 a n m0 mk c0 ck x₀ x n le_rfl]

section Complete
open IOPKnowledge.ObservedVerifier
variable {Wit Coins F : Type} [Zero F] {len : ℕ → ℕ} {Rand' : ℕ → Type}
  [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand' j)] [∀ j, Nonempty (Rand' j)]
  (hp : Block.LocalProver Stmt Wit Coins F len Rand')
  (m0' : ProofString (fun _ => F) len 1 → row0.Msg) (mk' : ∀ k, ProofString (fun _ => F) len (k+2) → a.Msg)
  (c0' : Rand' 1 ≃ row0.Rand) (ck' : ∀ k, Rand' (k+2) ≃ a.Rand)
  (fin : Stmt → Seq Rand' (block row0 a n).length → Expr (Cells len (block row0 a n).length) F Bool)
  (R : Stmt → Wit → Prop)
  (I0 : Stmt → Wit → A.State → hp.Memory 0 → Prop)
  (I : Stmt → Wit → (k : ℕ) → C.State → hp.Memory (k+1) → Prop)

/-- the invariant on the cursor-indexed program, from the head and row invariants -/
def inv : Stmt → Wit → (j : ℕ) → ((block row0 a n).cursor j).input.State → hp.Memory j → Prop
  | x, w, 0, s, mm => I0 x w s mm
  | x, w, j+1, s, mm => I x w j (cast (state row0 a n j) s) mm

/-- **Perfect completeness for a head row plus repeated rows**, from cast-free local facts. -/
theorem complete (law : (hp.author x₀ (layout row0 a n m0' mk' c0' ck') fin).FinalLaw)
    (initial : ∀ x w c, R x w → I0 x w (x₀ x) (hp.initial x w c))
    (step0 : ∀ x w s mm r, I0 x w s mm →
      I x w 0 (row0.advance s (m0' (hp.prepare 0 mm).1) (c0' r)) ((hp.prepare 0 mm).2 r))
    (stepK : ∀ x w k, k < n → ∀ s mm r, I x w k s mm →
      I x w (k+1) (a.advance s (mk' k (hp.prepare (k+1) mm).1) (ck' k r)) ((hp.prepare (k+1) mm).2 r))
    (finish : ∀ x w s mm, I x w n s mm → C.valid s = true) :
    (hp.author x₀ (layout row0 a n m0' mk' c0' ck') fin).toIOP.Complete R := by
  refine hp.complete (start := x₀) (wire := layout row0 a n m0' mk' c0' ck') (finalRead := fin)
    (R := R) (law := ?law) (Inv := inv row0 a n hp I0 I) ?_ ?_ ?_
  case law => exact law
  · intro x w c hx; exact initial x w c hx
  · intro x w j hj s mm r hi
    rw [length] at hj
    match j, hj, s, mm, hi with
    | 0, _, s, mm, hi => exact step0 x w s mm r hi
    | j+1, hj, s, mm, hi =>
      have h : j < n := by omega
      show I x w (j+1) (cast (state row0 a n (j+1)) _) _
      rw [advance row0 a n h]
      have e1 := message_cast row0 a n m0' mk' c0' ck' h (hp.prepare (j+1) mm).1
      have e2 := challenge_cast row0 a n m0' mk' c0' ck' h r
      rw [e1, e2]
      exact stepK x w j h _ mm r hi
  · have key : ∀ L, L = n + 1 → ∀ x w (s : ((block row0 a n).cursor L).input.State) (mm : hp.Memory L),
        inv row0 a n hp I0 I x w L s mm → ((block row0 a n).cursor L).input.valid s = true := by
      intro L hL; subst hL; intro x w s mm hi
      rw [valid row0 a n n s]; exact finish x w _ mm hi
    exact key _ ((length row0 a n).trans (by omega))
end Complete
end Layout

end StageProgram.HeadRepeat
