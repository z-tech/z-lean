import IOPKnowledge.Query
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-! Ordered verifier histories record each disclosed cell followed by its round's challenge.
Filling unobserved cells with zero preserves the entire run of any verifier respecting its read set. -/
namespace IOPKnowledge.ObservableHistory
open IOPContract IOPKnowledge.Query

inductive Entry (F : Type) (len : ℕ → ℕ) (Rand : ℕ → Type) (k : ℕ) where
  | cell (j : Fin k) (pos : Fin (len (j.val + 1))) (v : F)
  | chal (j : Fin k) (c : Rand (j.val + 1))

section History
variable {F : Type} {len : ℕ → ℕ} {Rand : ℕ → Type} {k : ℕ}
variable (reads : (j : Fin k) → Finset (Fin (len (j.val+1))))

/-- round `j+1` of the history: its read cells in increasing position, then `ρ_{j+1}` -/
def roundEntries (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k) (j : Fin k) :
    List (Entry F len Rand k) :=
  ((reads j).sort (· ≤ ·)).map (fun pos => .cell j pos (pf j pos)) ++ [.chal j (ρ j)]

/-- **The full observable history** of the verifier on proof strings `pf` and challenges `ρ`:
for each round `1..k` in the order of the round schedule, each disclosed cell in address order followed by its challenge.
The read set can depend on the public challenges. -/
def history (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k) : List (Entry F len Rand k) :=
  (List.finRange k).flatMap (roundEntries reads ρ pf)

theorem length_roundEntries (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k)
    (j : Fin k) : (roundEntries reads ρ pf j).length = (reads j).card + 1 := by
  simp [roundEntries, Finset.length_sort]

/-- history length = read cells + one challenge per round -/
theorem history_length (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k) :
    (history reads ρ pf).length = ∑ j, (reads j).card + k := by
  rw [history, List.length_flatMap]
  simp only [length_roundEntries]
  rw [← Fin.sum_univ_def, Finset.sum_add_distrib]
  simp

theorem mem_history_cell (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k) (j : Fin k)
    (pos : Fin (len (j.val + 1))) (v : F) :
    Entry.cell j pos v ∈ history reads ρ pf ↔ pos ∈ reads j ∧ v = pf j pos := by
  simp only [history, roundEntries, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_append, List.mem_map, Finset.mem_sort, List.mem_singleton, reduceCtorEq, or_false]
  constructor
  · rintro ⟨j', pos', hp, he⟩
    cases he
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨j, pos, hp, rfl⟩

theorem mem_history_chal (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k) (j : Fin k)
    (c : Rand (j.val + 1)) : Entry.chal j c ∈ history reads ρ pf ↔ c = ρ j := by
  simp only [history, roundEntries, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_append, List.mem_map, List.mem_singleton, reduceCtorEq, and_false, exists_false,
    false_or]
  constructor
  · rintro ⟨j', he⟩; cases he; rfl
  · rintro rfl; exact ⟨j, rfl⟩

/-! ### Projection of the history to the IOP contract's `View` -/

/-- the answer an entry gives for cell `pos` of round `j+1` -/
def entryAnswer (j : Fin k) (pos : Fin (len (j.val + 1))) :
    Entry F len Rand k → Option F
  | .cell j' pos' v => if j' = j ∧ pos'.val = pos.val then some v else none
  | .chal _ _ => none

/-- **total projection** of a history to the IOP contract's `QueryAnswers` (`none` = cell not in history) -/
def answersOfHistory (h : List (Entry F len Rand k)) :
    QueryAnswers (fun _ => F) len k :=
  fun j pos => h.findSome? (entryAnswer j pos)

/-- the read-list answers of proof strings `pf` -/
def histAnswers (pf : Seq (ProofString (fun _ => F) len) k) :
    QueryAnswers (fun _ => F) len k :=
  fun j pos => if pos ∈ reads j then some (pf j pos) else none

theorem entryAnswer_some {j : Fin k} {pos : Fin (len (j.val + 1))}
    {e : Entry F len Rand k} {v : F} (h : entryAnswer j pos e = some v) : e = .cell j pos v := by
  cases e with
  | chal _ _ => simp [entryAnswer] at h
  | cell j' pos' v' =>
      simp only [entryAnswer] at h
      split_ifs at h with hc
      obtain ⟨rfl, hp⟩ := hc
      cases h
      rw [Fin.ext hp]

/-- the projection recovers exactly the read-list answers -/
theorem answersOfHistory_history (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k) :
    answersOfHistory (history reads ρ pf) = histAnswers reads pf := by
  funext j pos
  simp only [answersOfHistory, histAnswers]
  split_ifs with hmem
  · cases hf : (history reads ρ pf).findSome? (entryAnswer j pos) with
    | none =>
        rw [List.findSome?_eq_none_iff] at hf
        have := hf _ ((mem_history_cell reads ρ pf j pos _).2 ⟨hmem, rfl⟩)
        simp [entryAnswer] at this
    | some v =>
        obtain ⟨e, he, hv⟩ := List.exists_of_findSome?_eq_some hf
        rw [entryAnswer_some hv] at he
        rw [((mem_history_cell reads ρ pf j pos v).1 he).2]
  · rw [List.findSome?_eq_none_iff]
    intro e he
    cases hv : entryAnswer j pos e with
    | none => rfl
    | some v =>
        rw [entryAnswer_some hv] at he
        exact absurd ((mem_history_cell reads ρ pf j pos v).1 he).1 hmem

variable [Zero F]

/-- proof strings filled from answers (`0` at unanswered cells) -/
def fillOf (A : QueryAnswers (fun _ => F) len k) : Seq (ProofString (fun _ => F) len) k :=
  fun j pos => (A j pos).getD 0

theorem agreeOn_fill (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k) :
    AgreeOn (reads) pf (fillOf (answersOfHistory (history reads ρ pf))) := by
  intro j pos hpos
  simp [answersOfHistory_history, fillOf, histAnswers, hpos]


theorem run_history (Q : Query (fun _ => F) len k) (hQ : ReadsWithin reads Q)
    (ρ : Seq Rand k) (pf : Seq (ProofString (fun _ => F) len) k) :
    Q.run pf = Q.run (fillOf (answersOfHistory (history reads ρ pf))) :=
  run_eq_of_agreeOn hQ (agreeOn_fill reads ρ pf)
end History
end IOPKnowledge.ObservableHistory
