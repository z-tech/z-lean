import VectorCommitment.Instances.ArkMc.Spec.Tree

/-! # Completeness of the ark-mc construction

`complete`: for every configuration, every valid shape and every nonempty,
strictly increasing, in-range query set, the honest opening verifies. This is
the book's Lemma "MT is complete" for the direct construction, for any arities,
caps, ragged vertices and promotions.
-/
namespace ArkMc

variable {α β γ : Type}

/-! ## Blocks commute with maps -/

theorem chunks_eq (a : Nat) (xs : List β) :
    chunks a xs = if 0 < a ∧ xs ≠ [] then xs.take a :: chunks a (xs.drop a) else [] := by
  rw [chunks]
  split <;> simp_all

theorem chunks_map (a : Nat) (f : β → γ) (xs : List β) :
    chunks a (xs.map f) = (chunks a xs).map (List.map f) := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ m ih =>
    rw [chunks_eq a (xs.map f), chunks_eq a xs]
    split_ifs with h1 h2 h2
    · have hlt : (xs.drop a).length < m := by
        have := List.length_pos_of_ne_nil h2.2
        simp only [List.length_drop]; omega
      rw [List.map_cons, ← List.map_drop, ih _ hlt _ rfl, List.map_take]
    · exact absurd ⟨h1.1, by simpa using h1.2⟩ h2
    · exact absurd ⟨h2.1, by simpa using h2.2⟩ h1
    · rfl

theorem split_map (a : Nat) (b : Bool) (f : β → γ) (xs : List β) :
    split a b (xs.map f) = ((split a b xs).1.map (List.map f), (split a b xs).2.map f) := by
  unfold split
  cases b <;> simp [chunks_map, ← List.map_take, List.map_drop]

/-! ## Open, commit and verify agree on one level -/

/-- What the verifier knows of a flagged item. -/
def erase : Bool × α → Option α
  | (true, x) => some x
  | (false, _) => none

theorem openBlocks_snd (L : Level α) (sep : Nat → Nat → Sep) (i : Nat) (bs : List (List (Bool × α))) :
    (openBlocks L sep i bs).2.map Prod.snd = hashBlocks L sep i (bs.map (List.map Prod.snd)) := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih => simp [openBlocks, hashBlocks, ih]

theorem stepOpen_snd (L : Level α) (sep : Nat → Nat → Sep) (b : Bool) (ps : List (Bool × α)) :
    (stepOpen L sep b ps).2.map Prod.snd = stepCommit L sep b (ps.map Prod.snd) := by
  simp [stepOpen, stepCommit, split_map, openBlocks_snd]

theorem any_erase (b : List (Bool × α)) : (b.map erase).any Option.isSome = b.any (·.1) := by
  induction b with
  | nil => rfl
  | cons p b ih => obtain ⟨t, x⟩ := p; cases t <;> simp_all [erase]

/-- The filled block is the block itself, and exactly its unflagged items are consumed. -/
theorem fill_erase (b : List (Bool × α)) (s : List α) :
    fill (b.map erase) (b.filterMap (fun p => if p.1 then none else some p.2) ++ s) =
      some (b.map Prod.snd, s) := by
  induction b with
  | nil => rfl
  | cons p b ih => obtain ⟨t, x⟩ := p; cases t <;> simp [erase, fill, ih]

theorem verifyBlocks_erase (L : Level α) (sep : Nat → Nat → Sep) (i : Nat)
    (bs : List (List (Bool × α))) (s : List α) :
    verifyBlocks L sep i (bs.map (List.map erase)) ((openBlocks L sep i bs).1 ++ s) =
      some ((openBlocks L sep i bs).2.map erase, s) := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases h : b.any (·.1)
    · simp only [List.map_cons, openBlocks, verifyBlocks, any_erase, h, emit, Bool.false_eq_true,
        ite_false, List.nil_append, ih, Option.map_some, erase]
    · simp only [List.map_cons, openBlocks, verifyBlocks, any_erase, h, ite_true, emit,
        List.append_assoc, fill_erase, Option.bind_some, ih, Option.map_some, List.length_map, erase]

theorem stepVerify_erase (L : Level α) (sep : Nat → Nat → Sep) (b : Bool) (ps : List (Bool × α)) :
    stepVerify L sep b (ps.map erase) (stepOpen L sep b ps).1 =
      some ((stepOpen L sep b ps).2.map erase) := by
  have h := verifyBlocks_erase L sep 0 (split L.arity b ps).1 []
  rw [List.append_nil] at h
  simp only [stepVerify, stepOpen, split_map, h, Option.bind_some, ite_true, List.map_append]

/-! ## All levels -/

variable (c : Config α) (n : Nat)

theorem verifyUp_erase (plan : List (Nat × Level α × Bool)) (ps : List (Bool × α)) :
    verifyUp c n plan (ps.map erase) (openUp c n plan ps).1 = some ((openUp c n plan ps).2.map erase) := by
  induction plan generalizing ps with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨j, L, b⟩ := e
    simp only [openUp, verifyUp, stepVerify_erase, Option.bind_some, ih]

theorem commitUp_ne_nil (plan : List (Nat × Level α × Bool)) (xs : List α) : commitUp c n plan xs ≠ [] := by
  cases plan with
  | nil => simp [commitUp]
  | cons e rest => obtain ⟨j, L, b⟩ := e; simp [commitUp]

theorem openUp_snd (plan : List (Nat × Level α × Bool)) (ps : List (Bool × α)) :
    (openUp c n plan ps).2.map Prod.snd = (commitUp c n plan (ps.map Prod.snd)).getLast?.getD [] := by
  induction plan generalizing ps with
  | nil => simp [openUp, commitUp]
  | cons e rest ih =>
    obtain ⟨j, L, b⟩ := e
    simp only [openUp, commitUp]
    rw [List.getLast?_cons, ih, stepOpen_snd]
    cases h : (commitUp c n rest (stepCommit L (c.sep n j) b (List.map Prod.snd ps))).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) (commitUp_ne_nil c n _ _)
    | some l => rfl

/-! ## The bottom layer -/

/-- The opened values: `msg[q]` for each query `q`. -/
def values (msg : List α) (qs : List Nat) : List α := qs.filterMap (msg[·]?)

theorem lookup_values (msg : List α) (qs : List Nat) (hr : ∀ q ∈ qs, q < msg.length) (i : Nat) :
    (qs.zip (values msg qs)).lookup i = if i ∈ qs then msg[i]? else none := by
  induction qs with
  | nil => simp [values]
  | cons q qs ih =>
    have hq : q < msg.length := hr q (by simp)
    have rest := ih (fun q' h => hr q' (by simp [h]))
    simp only [values, List.filterMap_cons, List.getElem?_eq_getElem hq] at rest ⊢
    simp only [List.zip_cons_cons, List.lookup_cons, List.mem_cons]
    by_cases e : i = q
    · subst e; simp [List.getElem?_eq_getElem hq]
    · have : (i == q) = false := by simpa using e
      simp only [this, e, false_or]
      exact rest

theorem values_length (msg : List α) (qs : List Nat) (hr : ∀ q ∈ qs, q < msg.length) :
    (values msg qs).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq : q < msg.length := hr q (by simp)
    have h := ih (fun q' h => hr q' (by simp [h]))
    simp only [values] at h ⊢
    simp [List.getElem?_eq_getElem hq, h]

theorem marks_snd (qs : List Nat) (msg : List α) : (marks qs msg).map Prod.snd = msg := by
  simp [marks, List.map_map, Function.comp_def]

theorem marks_erase (qs : List Nat) (msg : List α) (hr : ∀ q ∈ qs, q < msg.length) :
    (marks qs msg).map erase = initial msg.length qs (values msg qs) := by
  apply List.ext_getElem
  · simp [marks, initial]
  · intro i h1 h2
    simp only [marks, initial, List.map_map, List.getElem_map, List.getElem_zipIdx,
      List.getElem_range, lookup_values msg qs hr, Function.comp_apply]
    by_cases hi : i ∈ qs <;> simp [erase, hi]

theorem capMatches_erase [DecidableEq α] (ps : List (Bool × α)) :
    capMatches (ps.map erase) (ps.map Prod.snd) = true := by
  simp only [capMatches, List.length_map, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro p hp
  rw [List.zip_map, List.mem_map] at hp
  obtain ⟨⟨⟨t, x⟩, ⟨t', y⟩⟩, mem, rfl⟩ := hp
  have : (t, x) = (t', y) := by
    obtain ⟨k, hk1, hk2⟩ := List.mem_iff_getElem.mp mem
    simp only [List.getElem_zip, Prod.mk.injEq] at hk2
    rw [← hk2.1, ← hk2.2]
  cases this
  cases t <;> simp [erase]

/-! ## Completeness -/

/-- **Completeness** (book, Lemma "MT is complete", direct construction). -/
theorem complete [DecidableEq α] (msg : List α) (qs : List Nat) (hv : c.valid msg.length = true)
    (hne : qs ≠ []) (hs : qs.Pairwise (· < ·)) (hr : ∀ q ∈ qs, q < msg.length) :
    verify c (commit c msg).1 msg.length qs (values msg qs) (openProof c msg qs) = true := by
  have hup := verifyUp_erase c msg.length (c.plan (c.carry msg.length)) (marks qs msg)
  have hsnd := openUp_snd c msg.length (c.plan (c.carry msg.length)) (marks qs msg)
  rw [marks_snd] at hsnd
  rw [marks_erase qs msg hr] at hup
  simp only [verify, hv, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨hne, hs⟩, fun q h => hr q h⟩, values_length msg qs hr⟩, ?_⟩
  simp only [openProof, commit] at hup ⊢
  rw [hup, ← hsnd]
  exact capMatches_erase _

end ArkMc
