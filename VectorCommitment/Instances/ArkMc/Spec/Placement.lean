import VectorCommitment.Instances.ArkMc.Deterministic.Binding

/-! # Placement arithmetic

Widths of the shape (book, Definition "shape") and the book's Lemma
"placement validity": the top level produces at most `c` digests iff every
level's arrivals fit under the levels above it.
-/
namespace ArkMc

variable {β : Type}

theorem chunks_length (a : Nat) (ha : 0 < a) (xs : List β) :
    (chunks a xs).length = (xs.length + a - 1) / a := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ m ih =>
    rw [chunks_eq]
    split_ifs with hc
    · have hpos := List.length_pos_of_ne_nil hc.2
      have hlt : (xs.drop a).length < m := by simp only [List.length_drop]; omega
      rw [List.length_cons, ih _ hlt _ rfl, List.length_drop, h]
      by_cases hm : m ≤ a
      · have e1 : m - a = 0 := by omega
        rw [e1, Nat.zero_add, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
      · have e1 : m - a + a - 1 = m - 1 := by omega
        have e2 : m + a - 1 = (m - 1) + a := by omega
        rw [e1, e2, Nat.add_div_right _ ha]
    · have : xs = [] := by by_contra hx; exact hc ⟨ha, hx⟩
      subst this; simp at h; subst h
      exact (Nat.div_eq_of_lt (by omega)).symm

theorem nextWidth_close (a : Nat) (ha : 0 < a) (w : Nat) : nextWidth a false w = (w + a - 1) / a := by
  simp [nextWidth, split, chunks_length a ha]

theorem div_ceil_mul (k a : Nat) (ha : 0 < a) : (k * a + a - 1) / a = k := by
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

theorem nextWidth_promote (a : Nat) (ha : 0 < a) (w : Nat) : nextWidth a true w = w / a + w % a := by
  simp only [nextWidth, split, ite_true, List.length_drop, List.length_replicate, chunks_length a ha,
    List.length_take]
  have hle : w / a * a ≤ w := Nat.div_mul_le_self w a
  rw [Nat.min_eq_left hle, div_ceil_mul _ _ ha, Nat.mod_eq_sub_mul_div, Nat.mul_comm a]

/-- Closing never sends fewer than `⌈w/a⌉` items up, and neither does promoting. -/
theorem ceil_le_nextWidth (a : Nat) (ha : 0 < a) (b : Bool) (w : Nat) :
    (w + a - 1) / a ≤ nextWidth a b w := by
  cases b
  · rw [nextWidth_close a ha]; exact Nat.le_refl _
  · rw [nextWidth_promote a ha]
    have hdm := Nat.div_add_mod w a
    have hr : w % a ≤ a * (w % a) := Nat.le_mul_of_pos_left _ ha
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul ha]
    have : (w / a + w % a).succ * a = a * (w / a) + a * (w % a) + a := by
      rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm (w / a), Nat.mul_comm (w % a)]
    rw [this]
    omega

theorem ceil_le_iff (a : Nat) (ha : 0 < a) (w c : Nat) : (w + a - 1) / a ≤ c ↔ w ≤ c * a := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ha, Nat.succ_mul]
  omega

/-- Arrivals fit at every level: `w ≤ c · (product of the arities from this
level to the top)`, with levels listed bottom first as `(arity, carry)`. -/
def Fits (c : Nat) : List (Nat × Bool) → Nat → Prop
  | [], _ => True
  | (a, b) :: rest, w => w ≤ c * ((a, b) :: rest).foldr (fun e p => e.1 * p) 1 ∧ Fits c rest (nextWidth a b w)

/-- **Placement validity** (book, Lemma "placement validity"). For levels listed
bottom first, the top one closing and every arity positive, the top width is
at most `c` iff the arrivals of every level fit under the levels above it. -/
theorem placement_validity (c : Nat) :
    ∀ (rs : List (Nat × Bool)), rs ≠ [] → (rs.getLast?.map Prod.snd = some false) →
      (∀ e ∈ rs, 0 < e.1) → ∀ w,
      rs.foldl (fun w e => nextWidth e.1 e.2 w) w ≤ c ↔ Fits c rs w
  | [], hne, _, _, _ => absurd rfl hne
  | [(a, b)], _, hlast, hpos, w => by
    have hb : b = false := by simpa using hlast
    subst hb
    have ha : 0 < a := hpos _ List.mem_cons_self
    simp only [List.foldl_cons, List.foldl_nil, Fits, List.foldr_cons, List.foldr_nil, Nat.mul_one,
      and_true]
    rw [nextWidth_close a ha, ceil_le_iff a ha]
  | (a, b) :: e :: rest, _, hlast, hpos, w => by
    have ha : 0 < a := hpos _ List.mem_cons_self
    have ih := placement_validity c (e :: rest) (by simp) (by simpa using hlast)
      (fun e' he' => hpos e' (List.mem_cons_of_mem _ he')) (nextWidth a b w)
    rw [List.foldl_cons, ih]
    constructor
    · intro hf
      refine ⟨?_, hf⟩
      have h1 : nextWidth a b w ≤ c * (e :: rest).foldr (fun e p => e.1 * p) 1 := by
        obtain ⟨e1, e2⟩ := e; exact hf.1
      have h2 := (ceil_le_iff a ha w _).mp (Nat.le_trans (ceil_le_nextWidth a ha b w) h1)
      simp only [List.foldr_cons] at h2 ⊢
      calc w ≤ _ := h2
        _ = _ := by ac_rfl
    · exact fun h => h.2

end ArkMc
