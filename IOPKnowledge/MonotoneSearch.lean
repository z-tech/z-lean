import Mathlib.Tactic

namespace IOPKnowledge.MonotoneSearch
variable (P : ℕ → Prop) [DecidablePred P]

/-- binary phase on `(lo, hi]` -/
def binSearch : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      if P ((lo + hi) / 2) then binSearch f lo ((lo + hi) / 2)
      else binSearch f ((lo + hi) / 2) hi
    else hi

/-- exponential phase `hi = 1, 2, 4, …` (`0` = not found within the fuel) -/
def expSearch (bits : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, lo, hi =>
    if P hi then binSearch P bits lo hi else expSearch bits f hi (2 * hi)

variable (mono : Monotone P)

include mono in
theorem binSearch_spec : ∀ (f lo hi : ℕ),
    (∀ t, 1 ≤ t → t ≤ lo → ¬ P t) → P hi → lo < hi → hi - lo ≤ 2 ^ f →
    lo < binSearch P f lo hi ∧ P (binSearch P f lo hi) ∧
      ∀ t, 1 ≤ t → t < binSearch P f lo hi → ¬ P t
  | 0, lo, hi, hlo, hhi, hlt, hf => by
    simp only [binSearch]
    rw [pow_zero] at hf
    exact ⟨hlt, hhi, fun t h1 ht => hlo t h1 (by omega)⟩
  | f + 1, lo, hi, hlo, hhi, hlt, hf => by
    rw [pow_succ] at hf
    simp only [binSearch]
    split_ifs with h1 h2
    · exact binSearch_spec f lo ((lo + hi) / 2) hlo h2 (by omega) (by omega)
    · obtain ⟨a, b, c⟩ := binSearch_spec f ((lo + hi) / 2) hi
        (fun t ht1 ht2 hT => h2 (mono ht2 hT)) hhi (by omega) (by omega)
      exact ⟨by omega, b, c⟩
    · exact ⟨hlt, hhi, fun t ht1 ht2 => hlo t ht1 (by omega)⟩

include mono in
theorem expSearch_spec (bits : ℕ) : ∀ (f lo hi : ℕ),
    (∀ t, 1 ≤ t → t ≤ lo → ¬ P t) → lo < hi → hi * 2 ^ f ≤ 2 ^ bits →
    expSearch P bits f lo hi ≠ 0 →
    1 ≤ expSearch P bits f lo hi ∧ P (expSearch P bits f lo hi) ∧
      ∀ t, 1 ≤ t → t < expSearch P bits f lo hi → ¬ P t
  | 0, _, _, _, _, _, hne => by simp [expSearch] at hne
  | f + 1, lo, hi, hlo, hlt, hb, hne => by
    simp only [expSearch] at hne ⊢
    split_ifs at hne ⊢ with h
    · have hhi : hi ≤ 2 ^ bits :=
        le_trans (Nat.le_mul_of_pos_right hi (Nat.two_pow_pos _)) hb
      obtain ⟨a, b, c⟩ := binSearch_spec P mono bits lo hi hlo h hlt (by omega)
      exact ⟨by omega, b, c⟩
    · have hb' : 2 * hi * 2 ^ f ≤ 2 ^ bits := by
        calc 2 * hi * 2 ^ f = hi * 2 ^ (f + 1) := by ring
          _ ≤ 2 ^ bits := hb
      refine expSearch_spec bits f hi (2 * hi) ?_ (by omega) hb' hne
      intro t ht1 ht2 hT
      exact h (mono ht2 hT)

end IOPKnowledge.MonotoneSearch
