import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! Physical coordinates for variable-width blocks. A boundary token can
depend on both adjacent descriptors. There is no boundary after the last
block. Zero-width blocks retain their boundary, when present. -/
namespace IOPKnowledge.BlockLayout
variable {A T : Type*}

def offset (width : A → ℕ) (xs : List A) (i : ℕ) := ((xs.take i).map width).sum

@[simp] theorem offset_zero (w : A → ℕ) (xs : List A) : offset w xs 0 = 0 := by simp [offset]
@[simp] theorem offset_cons (w : A → ℕ) (x : A) (xs : List A) (i : ℕ) :
    offset w (x::xs) (i+1) = w x + offset w xs i := by simp [offset]

theorem offset_succ (w : A → ℕ) (xs : List A) (i : Fin xs.length) :
    offset w xs (i.val+1) = offset w xs i + w (xs.get i) := by
  unfold offset
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem i.isLt]
  simp

theorem monotone (w : A → ℕ) (xs : List A) : Monotone (offset w xs) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < xs.length
  · calc
      _ ≤ offset w xs i + w (xs.get ⟨i,h⟩) := Nat.le_add_right ..
      _ = _ := (offset_succ w xs ⟨i,h⟩).symm
  · simp [offset, List.take_of_length_le (show xs.length ≤ i by omega),
      List.take_of_length_le (show xs.length ≤ i+1 by omega)]

/-- Return the value from a disjoint collection of physical intervals. -/
theorem lookup {M : Type*} [AddCommMonoid M] {n : ℕ} (start : ℕ → ℕ) (width : Fin n → ℕ)
    (mono : Monotone start) (endAt : ∀ i : Fin n, start i + width i ≤ start (i.val+1))
    (blocks : (i : Fin n) → Fin (width i) → M) (s : Fin n) (j : Fin (width s)) :
    (∑ i : Fin n, if h : start i ≤ start s+j ∧ start s+j < start i + width i then
      blocks i ⟨start s+j-start i, by omega⟩ else 0) = blocks s j := by
  rw [Finset.sum_eq_single s]
  · simp [j.isLt]
  · intro t _ ne
    apply dif_neg
    have diff : t.val ≠ s.val := fun eq => ne (Fin.ext eq)
    rcases lt_or_gt_of_ne diff with lt | gt
    · have := (endAt t).trans (mono (show t.val+1 ≤ s.val by omega))
      omega
    · have := (endAt s).trans (mono (show s.val+1 ≤ t.val by omega))
      omega
  · simp

variable (size : A → ℕ) (body : ℕ → A → List T) (join : ℕ → A → A → T)
def emit : ℕ → List A → List T
  | _, [] => []
  | s, [a] => body s a
  | s, a::b::xs => body s a ++ [join s a b] ++ emit (s+1) (b::xs)

variable (width : ∀ s a, (body s a).length = size a)
include width

/-- Look up either a body token or its following boundary, in one traversing law. -/
theorem get [Inhabited A] : ∀ (xs : List A) (s i j : ℕ), i < xs.length →
    j < size (xs.getD i default) + (if i+1 < xs.length then 1 else 0) →
    (emit body join s xs)[offset (fun a => size a + 1) xs i + j]? =
      if j < size (xs.getD i default) then (body (s+i) (xs.getD i default))[j]?
      else some (join (s+i) (xs.getD i default) (xs.getD (i+1) default))
  | [], _, _, _, h, _ => by simp at h
  | [a], s, 0, j, _, hj => by
    simp only [List.length_singleton, List.getD_cons_zero, lt_self_iff_false, ite_false, Nat.add_zero] at hj
    simp [emit, hj]
  | [a], _, i+1, _, hi, _ => by simp at hi
  | a::b::xs, s, 0, j, _, hj => by
    have bound : j ≤ size a := by simpa using hj
    simp only [emit, offset_zero, Nat.zero_add, List.getD_cons_zero, Nat.add_zero]
    rw [List.getElem?_append_left (by simp [width]; omega)]
    by_cases lt : j < size a
    · rw [if_pos lt, List.getElem?_append_left (by simpa [width] using lt)]
    · obtain rfl : j = size a := by omega
      simp [List.getElem?_append_right, width]
  | a::b::xs, s, i+1, j, hi, hj => by
    have ih := get (b::xs) (s+1) i j (by simpa using hi) (by simpa using hj)
    simp only [emit, offset_cons]
    rw [List.getElem?_append_right (by simp [width]; omega)]
    simp only [List.length_append, List.length_singleton, width]
    rw [show size a + 1 + offset (fun a => size a + 1) (b::xs) i + j - (size a + 1) = offset (fun a => size a + 1) (b::xs) i + j by omega]
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih

theorem covers [Inhabited A] : ∀ (xs : List A) (s k : ℕ), k < (emit body join s xs).length →
    ∃ i j, i < xs.length ∧ j < size (xs.getD i default) + (if i+1 < xs.length then 1 else 0) ∧
      k = offset (fun a => size a + 1) xs i + j
  | [], _, _, h => by simp [emit] at h
  | [a], s, k, h => ⟨0, k, by simp, by simpa [emit, width] using h, by simp⟩
  | a::b::xs, s, k, h => by
    by_cases first : k ≤ size a
    · exact ⟨0,k,by simp,by simpa using first,by simp⟩
    · obtain ⟨i,j,hi,hj,hk⟩ := covers (b::xs) (s+1) (k - (size a+1))
        (by simp only [emit, List.length_append, List.length_singleton, width] at h; omega)
      exact ⟨i+1,j,by simpa using hi,by simpa using hj, by rw [offset_cons]; omega⟩

end IOPKnowledge.BlockLayout
