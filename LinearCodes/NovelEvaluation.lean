import LinearCodes.NovelBasisPad
import LinearCodes.NovelBasisRank

/-! Encoder image, uniqueness, and rank of an aligned padding block for a
novel-basis evaluation code. The evaluation set can be shorter than the FFT
domain. In particular the interpolation law applies to punctured codes. -/
namespace LinearCodes.NovelBasis
open Polynomial
variable {F : Type} [Field F] (β : ℕ → F) {d m n : ℕ}

noncomputable abbrev message (d m : ℕ) (c : Fin m → F) := ∑ i : Fin m, C (c i) * basis β d i.val

variable (size : m ≤ 2^d) (norm : ∀ j < d, (Wpoly β j).eval (β j) ≠ 0)
include size norm

theorem message_mem (c : Fin m → F) : message β d m c ∈ degreeLT F m := by
  rw [← prefix_span_degreeLT β d m size norm]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem mem_encoder_image (points : Fin n → F) (word : Fin n → F) :
    word ∈ Set.range (encode β d m n points) ↔
      ∃ p : F[X], p.degree < m ∧ ∀ x, p.eval (points x) = word x := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_, mem_degreeLT.mp (message_mem β size norm c), fun x => (encode_eq_eval ..).symm⟩
  · rintro ⟨p,hp,eval⟩
    obtain ⟨c,hc⟩ := exists_prefix_coefficients β d m size norm p hp
    exact ⟨c, funext fun x => (encode_eq_eval ..).trans (hc ▸ eval x)⟩

theorem encoder_injective [CharP F 2] (points : Fin n ↪ F) (capacity : m ≤ n) :
    Function.Injective (encode β d m n points) := by
  classical
  intro u v eq
  apply FFT.message_polynomial_injective β d m size norm
  have deg (c : Fin m → F) : (message β d m c).degree < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (mem_degreeLT.mp (message_mem β size norm c)).trans_le (by exact_mod_cast capacity)
  exact eq_of_degrees_lt_of_eval_index_eq Finset.univ points.injective.injOn (deg u) (deg v)
    (fun x _ => (encode_eq_eval ..).symm.trans ((congrFun eq x).trans (encode_eq_eval ..)))

/-- A prefix and a high aligned block have the same interpolation law after
rescaling the requested values by the common nonzero basis factor. -/
theorem aligned_pad_surjective {r offset q : ℕ} (aligned : m ≤ 2^r) (budget : q ≤ m)
    (points : Fin q ↪ F) (nonzero : ∀ i, (basis β d (2^r*offset)).eval (points i) ≠ 0) :
    Function.Surjective (fun c : Fin m → F => fun i : Fin q =>
      ∑ j : Fin m, c j * (basis β d (2^r*offset+j.val)).eval (points i)) := by
  intro values
  obtain ⟨c,hc⟩ := prefix_evaluation_surjective β d m q budget size norm points points.injective
    (fun i => values i / (basis β d (2^r*offset)).eval (points i))
  exact ⟨c, funext fun i => by
    dsimp only
    rw [Pad.pad_eval_factor β d r offset m aligned c (points i)]
    change _ * encode β d m q points c i = _
    rw [congrFun hc i, mul_div_cancel₀ _ (nonzero i)]⟩

end LinearCodes.NovelBasis
