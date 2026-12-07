import IOPKnowledge.Stage.SeqSteps

/-! # Completeness through `foreach`

`foreach` with rows whose claims vary with the index, composed from `steps_seq` by induction. Rows
give a layout, an invariant and step preservation at any offset `o`; consecutive rows are linked on
the boundary claim's own state type. `len` and `Rnd` are explicit in `loopLayout`. -/
open IOPContract StageProgram IOPKnowledge.ObservedVerifier

namespace StageProgram
variable {F : Type} {len : ℕ → ℕ} {Rnd : ℕ → Type}
variable (claims : ℕ → Claim) (row : (i : ℕ) → Block (claims i) (claims (i+1)))

/-- the loop over the first `n` rows -/
abbrev loop (n : ℕ) : Block (claims 0) (claims n) := Block.foreach claims n (fun j => row j.val)

/-- the layout of a block with no rounds -/
def Block.Layout.empty {A B : Claim} (p : Block A B) (hp : p.length = 0) {Msg Rnd' : ℕ → Type} :
    p.Layout Msg Rnd' where
  message j _ := cast (by rw [Block.cursor_ge_length p (by omega)]; rfl) ()
  challenge j _ := cast (by rw [Block.cursor_ge_length p (by omega)]; rfl) ()
  uniform j hj := by omega

variable (wrow : ∀ i o, (row i).Layout (ProofString (fun _ => F) (fun j => len (o + j))) (fun j => Rnd (o + j)))

variable (len Rnd) in
/-- the loop's layout: each row's layout at its offset; `len` and `Rnd` are explicit because
higher-order unification cannot recover them from `wrow` -/
def loopLayout : (n : ℕ) → (loop claims row n).Layout (ProofString (fun _ => F) len) Rnd
  | 0 => Block.Layout.empty _ rfl
  | n+1 => Block.Layout.seq (loop claims row n) (row n) (loopLayout n) (wrow n (loop claims row n).length)

variable (h : Prep F len Rnd) (Init : (claims 0).State → h.Memory 0 → Prop)
  (Irow : ∀ i o, (j : ℕ) → ((row i).cursor j).input.State → (h.shift o).Memory j → Prop)

/-- the loop's invariant -/
def loopI : (n : ℕ) → (j : ℕ) → ((loop claims row n).cursor j).input.State → h.Memory j → Prop
  | 0 => fun j s m => ∃ hj : j = 0, ∃ s' : (claims 0).State, HEq s s' ∧ Init s' (cast (congrArg h.Memory hj) m)
  | n+1 => SeqI h (loop claims row n) (row n) (loopI n) (Irow n (loop claims row n).length)

variable (link0 : ∀ s m, Init s m → AtStart (h.shift 0) (row 0) (Irow 0 0) s m)
  (link : ∀ i o s m, AtEnd (h.shift o) (row i) (Irow i o) s m →
    AtStart (h.shift (o + (row i).length)) (row (i+1)) (Irow (i+1) (o + (row i).length)) s m)

include link0 link in
theorem loop_glue : ∀ n s m, AtEnd h (loop claims row n) (loopI claims row h Init Irow n) s m →
    AtStart (h.shift (loop claims row n).length) (row n) (Irow n (loop claims row n).length) s m
  | 0, s, m, ⟨s0, hs0, hj, s', hs, hI⟩ => by
      obtain rfl := eq_of_heq ((hs.symm.trans hs0))
      exact link0 _ m hI
  | n+1, s, m, he =>
      link n _ s m (atEnd_seq h (loop claims row n) (row n) (loopI claims row h Init Irow n)
        (Irow n _) (loop_glue n) s m he)

variable (rowSteps : ∀ i o, Steps (h.shift o) (row i) (wrow i o) (Irow i o))

include link0 link rowSteps in
/-- **Steps compose through `foreach`.** -/
theorem steps_loop : ∀ n, Steps h (loop claims row n) (loopLayout len Rnd claims row wrow n) (loopI claims row h Init Irow n)
  | 0 => fun _j hj => absurd hj (Nat.not_lt_zero _)
  | n+1 => steps_seq h (loop claims row n) (row n) (loopLayout len Rnd claims row wrow n) (wrow n _)
      (loopI claims row h Init Irow n) (Irow n _) (steps_loop n) (rowSteps n _)
      (loop_glue claims row h Init Irow link0 link n)

theorem atStart_loop : ∀ n s m, Init s m → AtStart h (loop claims row n) (loopI claims row h Init Irow n) s m
  | 0, s, m, hi => ⟨cast (by rfl) s, HEq.rfl, rfl, s, HEq.rfl, hi⟩
  | n+1, s, m, hi => atStart_seq h (loop claims row n) (row n) _ _ s m (atStart_loop n s m hi)

include link0 link in
theorem atEnd_loop (n : ℕ) (s m) (he : AtEnd h (loop claims row (n+1)) (loopI claims row h Init Irow (n+1)) s m) :
    AtEnd (h.shift (loop claims row n).length) (row n) (Irow n (loop claims row n).length) s m :=
  atEnd_seq h (loop claims row n) (row n) _ _ (loop_glue claims row h Init Irow link0 link n) s m he

end StageProgram
