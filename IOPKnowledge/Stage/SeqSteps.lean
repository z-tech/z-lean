import IOPKnowledge.Stage.SeqLayout

/-! # Completeness through `seq`

Step preservation as a predicate `Steps` on (block, layout, invariant), composed by `seq`
(`steps_seq`). The honest prover is viewed through `Prep` (memory and `prepare` only); a sub-block at
offset `o` sees `Prep.shift o`, which needs no casts because `o + (j+1)` reduces to `(o+j)+1`.
`complete_of_steps` turns `Steps` and a final law into completeness. -/
open IOPContract StageProgram IOPKnowledge.ObservedVerifier

namespace StageProgram
variable {A B C : Claim} {F : Type}

/-- the part of an honest prover that the step obligations see -/
structure Prep (F : Type) (len : ℕ → ℕ) (Rnd : ℕ → Type) where
  Memory : ℕ → Type
  prepare : (j : ℕ) → Memory j → ProofString (fun _ => F) len (j+1) × (Rnd (j+1) → Memory (j+1))

def Prep.shift {len : ℕ → ℕ} {Rnd : ℕ → Type} (h : Prep F len Rnd) (o : ℕ) :
    Prep F (fun j => len (o + j)) (fun j => Rnd (o + j)) :=
  ⟨fun j => h.Memory (o + j), fun j m => h.prepare (o + j) m⟩

def Block.LocalProver.prep {Stmt Wit Coins : Type} {len : ℕ → ℕ} {Rnd : ℕ → Type}
    (hp : Block.LocalProver Stmt Wit Coins F len Rnd) : Prep F len Rnd := ⟨hp.Memory, hp.prepare⟩

variable {len : ℕ → ℕ} {Rnd : ℕ → Type}

/-- **Step preservation** of an invariant through every round of a block. -/
def Steps (h : Prep F len Rnd) (p : Block A B) (wire : p.Layout (ProofString (fun _ => F) len) Rnd)
    (I : (j : ℕ) → (p.cursor j).input.State → h.Memory j → Prop) : Prop :=
  ∀ j, j < p.length → ∀ s m r, I j s m →
    I (j+1) ((p.cursor j).head.advance s (wire.message j (h.prepare j m).1) (wire.challenge j r))
      ((h.prepare j m).2 r)

/-- the invariant at the end of a block, on the end claim's own state type -/
def AtEnd (h : Prep F len Rnd) (p : Block A B) (I : (j : ℕ) → (p.cursor j).input.State → h.Memory j → Prop)
    (s : B.State) (m : h.Memory p.length) : Prop :=
  ∃ s' : (p.cursor p.length).input.State, HEq s' s ∧ I p.length s' m

/-- the invariant at the start of a block, on the start claim's own state type -/
def AtStart (h : Prep F len Rnd) (p : Block A B) (I : (j : ℕ) → (p.cursor j).input.State → h.Memory j → Prop)
    (s : A.State) (m : h.Memory 0) : Prop :=
  ∃ s' : (p.cursor 0).input.State, HEq s' s ∧ I 0 s' m

section Seq
variable (h : Prep F len Rnd) (p : Block A B) (q : Block B C)
  (wp : p.Layout (ProofString (fun _ => F) len) Rnd)
  (wq : q.Layout (ProofString (fun _ => F) (fun k => len (p.length + k))) (fun k => Rnd (p.length + k)))
  (Ip : (j : ℕ) → (p.cursor j).input.State → h.Memory j → Prop)
  (Iq : (k : ℕ) → (q.cursor k).input.State → (h.shift p.length).Memory k → Prop)

/-- the composed invariant -/
def SeqI (j : ℕ) (s : ((Block.seq p q).cursor j).input.State) (m : h.Memory j) : Prop :=
  (j ≤ p.length ∧ ∃ s' : (p.cursor j).input.State, HEq s s' ∧ Ip j s' m) ∨
  ∃ k, ∃ _ : j = p.length + k, ∃ s' : (q.cursor k).input.State, HEq s s' ∧
    ∃ m' : h.Memory (p.length + k), HEq m m' ∧ Iq k s' m'

theorem seqI_right (glue : ∀ s m, AtEnd h p Ip s m → AtStart (h.shift p.length) q Iq s m)
    {j s m} (hj : p.length ≤ j) (hi : SeqI h p q Ip Iq j s m) :
    ∃ k, ∃ _ : j = p.length + k, ∃ s' : (q.cursor k).input.State, HEq s s' ∧
      ∃ m' : h.Memory (p.length + k), HEq m m' ∧ Iq k s' m' := by
  rcases hi with ⟨hjp, s', hs, hI⟩ | hr
  · obtain rfl : j = p.length := by omega
    have e : (p.cursor p.length).input.State = B.State := by rw [Block.cursor_ge_length p le_rfl]
    obtain ⟨s'', hs'', hI'⟩ := glue (cast e s') m ⟨s', (cast_heq e s').symm, hI⟩
    exact ⟨0, rfl, s'', hs.trans ((cast_heq e s').symm.trans hs''.symm), m, HEq.rfl, hI'⟩
  · exact hr

/-- **Steps compose through `seq`.** -/
theorem steps_seq (hP : Steps h p wp Ip) (hQ : Steps (h.shift p.length) q wq Iq)
    (glue : ∀ s m, AtEnd h p Ip s m → AtStart (h.shift p.length) q Iq s m) :
    Steps h (Block.seq p q) (Block.Layout.seq p q wp wq) (SeqI h p q Ip Iq) := by
  intro j hj s m r hi
  simp only [Block.length] at hj
  by_cases hjp : j < p.length
  · rcases hi with ⟨_, s', hs, hI⟩ | ⟨k, hk, _⟩
    · obtain ⟨hm, hr⟩ := Block.Layout.seq_left p q wp wq hjp (h.prepare j m).1 r
      obtain ⟨I, D, a, u, hc⟩ := Block.cursor_more p hjp
      exact Or.inl ⟨by omega, _, Cursor.advance_appendTail_heq hc (Block.cursor_seq_left p q hjp.le)
        _ _ hs _ _ hm _ _ hr, hP j hjp s' m r hI⟩
    · omega
  · obtain ⟨k, hk, s', hs, m', hm, hI⟩ := seqI_right h p q Ip Iq glue (by omega) hi
    subst hk
    obtain rfl := eq_of_heq hm
    obtain ⟨hmsg, hrnd⟩ := Block.Layout.seq_right p q wp wq k (h.prepare (p.length + k) m).1 r
    exact Or.inr ⟨k+1, rfl, _, Cursor.advance_heq (Block.cursor_seq_right' p q k) _ _ hs _ _ hmsg _ _ hrnd,
      _, HEq.rfl, hQ k (by omega) s' m r hI⟩

theorem atStart_seq (s : A.State) (m : h.Memory 0) (h0 : AtStart h p Ip s m) :
    AtStart h (Block.seq p q) (SeqI h p q Ip Iq) s m := by
  obtain ⟨s', hs, hI⟩ := h0
  exact ⟨cast rfl s', HEq.rfl.trans hs, Or.inl ⟨Nat.zero_le _, s', HEq.rfl, hI⟩⟩

theorem atEnd_seq (glue : ∀ s m, AtEnd h p Ip s m → AtStart (h.shift p.length) q Iq s m)
    (s : C.State) (m : h.Memory (Block.seq p q).length) (he : AtEnd h (Block.seq p q) (SeqI h p q Ip Iq) s m) :
    AtEnd (h.shift p.length) q Iq s m := by
  obtain ⟨s0, hs0, hi⟩ := he
  obtain ⟨k, hk, s', hs, m', hm, hI⟩ := seqI_right h p q Ip Iq glue (by simp only [Block.length]; omega) hi
  obtain rfl : k = q.length := by simp only [Block.length] at hk; omega
  exact ⟨s', hs.symm.trans hs0, by obtain rfl := eq_of_heq hm; exact hI⟩
end Seq

/-- **Completeness from `Steps`**: initial invariant, step preservation, valid at the end. -/
theorem complete_of_steps {Stmt Wit Coins : Type} [Zero F] [Fintype Coins] [Nonempty Coins]
    [∀ j, Fintype (Rnd j)] [∀ j, Nonempty (Rnd j)]
    (hp : Block.LocalProver Stmt Wit Coins F len Rnd) (p : Block A B)
    (wire : p.Layout (ProofString (fun _ => F) len) Rnd) (start : Stmt → A.State)
    (fin : Stmt → Seq Rnd p.length → Expr (Cells len p.length) F Bool) (R : Stmt → Wit → Prop)
    (law : (hp.author start wire fin).FinalLaw)
    (I : Stmt → Wit → (j : ℕ) → (p.cursor j).input.State → hp.Memory j → Prop)
    (initial : ∀ x w c, R x w → AtStart hp.prep p (I x w) (start x) (hp.initial x w c))
    (steps : ∀ x w, Steps hp.prep p wire (I x w))
    (finish : ∀ x w s m, AtEnd hp.prep p (I x w) s m → B.valid s = true) :
    (hp.author start wire fin).toIOP.Complete R := by
  refine hp.complete (start := start) (wire := wire) (finalRead := fin) (R := R) (law := ?law)
    (Inv := I) ?_ (fun x w => steps x w) ?_
  case law => exact law
  · intro x w c hx
    obtain ⟨s', hs, hI⟩ := initial x w c hx
    obtain rfl := eq_of_heq hs; exact hI
  · intro x w s m hi
    have e := Block.cursor_ge_length p (le_refl p.length)
    have hv := Cursor.valid_heq e s (cast (by rw [e]) s) (cast_heq _ _).symm
    rw [hv]; exact finish x w _ m ⟨s, (cast_heq _ _).symm, hi⟩
end StageProgram
