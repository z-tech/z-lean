import IOPKnowledge.Stages
import Mathlib.Tactic.LinearCombination

/-! # Example: a halving fold

`foreach` with state size `2^(n-j)` at stage `j`: each round halves the live oracle. -/

open IOPContract StageProgram

namespace StageExamples.HalvingFold
variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

-- ### glue: claims and fold (definitions)
def at? {M : ℕ} (v : Fin M → F) (k : ℕ) : F := if h : k < M then v ⟨k, h⟩ else 0

def fold {M M' : ℕ} (v : Fin M → F) (r : F) : Fin M' → F :=
  fun i => at? F v (2*i) + r * at? F v (2*i+1)

def claim (M : ℕ) : Claim where
  State := (Fin M → F) × (Fin M → F)
  valid s := decide (s.1 = s.2)

-- ### math
omit [Fintype F] [DecidableEq F] in
theorem fold_sub {M M' : ℕ} (f g : Fin M → F) (r : F) :
    (fold F f r : Fin M' → F) - fold F g r = fold F (f - g) r := by
  funext i; simp only [fold, at?, Pi.sub_apply]; split_ifs <;> ring

omit [Fintype F] in
theorem bad_unique {M M' : ℕ} (hM : M ≤ 2 * M') (d : Fin M → F) (hd : d ≠ 0) :
    ∃ r0 : F, ∀ r, (fold F d r : Fin M' → F) = 0 → r = r0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hd
  have hk2 : k.val / 2 < M' := by have := k.2; omega
  let i : Fin M' := ⟨k.val / 2, hk2⟩
  by_cases hodd : at? F d (2*i+1) = 0
  · refine ⟨0, fun r hr => ?_⟩
    exfalso
    have h0 := congrFun hr i
    simp only [fold, hodd, mul_zero, add_zero, Pi.zero_apply] at h0
    rcases Nat.even_or_odd k.val with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : 2 * (i : ℕ) = k.val := by simp [i]; omega
      simp only [at?, this, k.2, dite_true] at h0; exact hk h0
    · have : 2 * (i : ℕ) + 1 = k.val := by simp [i]; omega
      simp only [at?, this, k.2, dite_true] at hodd; exact hk hodd
  · refine ⟨-(at? F d (2*i)) / at? F d (2*i+1), fun r hr => ?_⟩
    have h0 := congrFun hr i
    simp only [fold, Pi.zero_apply] at h0
    field_simp
    linear_combination h0

theorem round_sound {M M' : ℕ} (hM : M ≤ 2 * M') (s : (Fin M → F) × (Fin M → F)) (hs : s.1 ≠ s.2) :
    prob (fun r : F => decide ((fold F s.1 r : Fin M' → F) = fold F s.2 r)) ≤ 1 / Fintype.card F := by
  obtain ⟨r0, hr0⟩ := bad_unique F (M' := M') hM (s.1 - s.2) (sub_ne_zero.mpr hs)
  rw [IOPKnowledge.Conditioning.prob_fiber_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have : (Finset.univ.filter fun r : F =>
      decide ((fold F s.1 r : Fin M' → F) = fold F s.2 r) = true) ⊆ {r0} := by
    intro r hr
    simp only [Finset.mem_filter, decide_eq_true_eq] at hr
    simpa using hr0 r (by rw [← fold_sub]; exact sub_eq_zero.mpr hr.2)
  exact_mod_cast (Finset.card_le_card this).trans (by simp)

-- ### glue: Stages records and the composed protocol
def round {M M' : ℕ} (hM : M ≤ 2 * M') : Reduction (claim F M) (claim F M') where
  Msg := Unit
  Rand := F
  finite := inferInstance
  advance s _ r := (fold F s.1 r, fold F s.2 r)
  error := 1 / Fintype.card F
  nonneg := by positivity
  sound s _ h := round_sound F hM s (by simpa [claim] using h)

def protocol (n : ℕ) : Block (claim F (2^n)) (claim F (2^(n-n))) :=
  Block.foreach (fun j => claim F (2^(n-j))) n fun j =>
    .atom (round F (by
      have h : n - j.val = (n - (j.val+1)) + 1 := by omega
      rw [h, pow_succ]; omega))

theorem protocol_certified (n : ℕ) : (protocol F n).Certified := Block.certified _

theorem protocol_length (n : ℕ) : (protocol F n).length = n :=
  Block.length_foreach_atoms _ n _

end StageExamples.HalvingFold
