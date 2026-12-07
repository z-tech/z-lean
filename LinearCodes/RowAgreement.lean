import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-! Agreement, decoding and transformations of an interleaved code use one
exceptional set of physical rows, independently of the number of columns. -/
namespace LinearCodes.RowAgreement
open Finset

variable {I J A M : Type*} [Fintype I] [Fintype J] [DecidableEq A]

def errors (x y : I → J → A) := univ.filter fun i => ∃ j, x i j ≠ y i j

theorem count_eq_hamming (x y : I → J → A) :
    (errors x y).card = hammingDist x y := by
  unfold errors hammingDist
  congr 1
  ext i
  simp [funext_iff, not_forall]

theorem count_agree (x y : I → J → A) :
    (univ.filter fun i => ∀ j, x i j = y i j).card + (errors x y).card = Fintype.card I := by
  classical
  simpa [errors, not_forall] using
    card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => ∀ j, x i j = y i j)

theorem outside {x y : I → J → A} {i : I} (h : i ∉ errors x y) : x i = y i := by
  simpa [errors, funext_iff, not_exists] using h

theorem bound {p : I → Prop} [DecidablePred p] {x y : I → J → A}
    (agrees : ∀ i, ¬p i → x i = y i) :
    (errors x y).card ≤ (univ.filter p).card := by
  refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra h
  obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
  exact hj (congrFun (agrees i h) j)

theorem map_le {K B : Type*} [Fintype K] [DecidableEq B]
    (f : I → (J → A) → (K → B)) (x y : I → J → A) :
    (errors (fun i => f i (x i)) (fun i => f i (y i))).card ≤ (errors x y).card := by
  simp only [count_eq_hamming]
  exact hammingDist_comp_le_hammingDist f

/-- Separation at every interleaving width is precisely ordinary codeword separation.
One differing message column witnesses the lower bound at every positive width. -/
theorem separated_iff (enc : M → I → A) (k : ℕ) :
    (∀ w (v v' : Fin w → M), v ≠ v' →
      k < (errors (fun i j => enc (v j) i) (fun i j => enc (v' j) i)).card) ↔
    ∀ a b, a ≠ b → k < hammingDist (enc a) (enc b) := by
  constructor
  · intro sep a b ne
    have h := sep 1 (fun _ => a) (fun _ => b) (fun eq => ne (congrFun eq 0))
    simpa [errors, hammingDist] using h
  · intro sep w v v' ne
    obtain ⟨c, hc⟩ := Function.ne_iff.mp ne
    rw [count_eq_hamming]
    exact (sep _ _ hc).trans_le (hammingDist_comp_le_hammingDist
      (x := fun i j => enc (v j) i) (y := fun i j => enc (v' j) i) (fun _ row => row c))

theorem unique {r : ℕ} {enc : M → I → J → A}
    (separated : ∀ m n, m ≠ n → 2*r < (errors (enc m) (enc n)).card)
    {x : I → J → A} {a b : M} (ha : (errors (enc a) x).card ≤ r)
    (hb : (errors (enc b) x).card ≤ r) : a = b := by
  by_contra ne
  have h := separated a b ne
  simp only [count_eq_hamming] at h ha hb
  have := hammingDist_triangle_right (enc a) (enc b) x
  omega

open Classical in
noncomputable def decode (near : M → Prop) : Option M :=
  if h : ∃! m, near m then some h.exists.choose else none

theorem decode_some {near : M → Prop} {m : M} (h : decode near = some m) :
    near m ∧ ∀ n, near n → n = m := by
  unfold decode at h
  split at h
  · rename_i hex
    cases Option.some.inj h
    exact ⟨hex.exists.choose_spec, fun _ hn => hex.unique hn hex.exists.choose_spec⟩
  · cases h

theorem decode_of_unique {near : M → Prop} (h : ∀ a b, near a → near b → a = b) :
    (∀ m, near m → decode near = some m) ∧ (decode near = none → ∀ m, ¬near m) := by
  have hit (m) (hm : near m) : decode near = some m := by
    have ex : ∃! n, near n := ⟨m, hm, fun n hn => h n m hn hm⟩
    simp only [decode, dif_pos ex]
    exact congrArg some (h _ _ ex.exists.choose_spec hm)
  exact ⟨hit, fun miss m hm => Option.some_ne_none m ((hit m hm).symm.trans miss)⟩

/-- A computable decoder with exact success semantics realizes the specification,
including its failure branch, under any equivalence of message representations. -/
theorem realize {N : Type*} (e : M ≃ N) {near : M → Prop} (actual : Option N)
    (correct : ∀ m, near m ↔ actual = some (e m)) : actual = (decode near).map e := by
  have single (a b) (ha : near a) (hb : near b) : a = b :=
    e.injective (Option.some.inj (((correct a).mp ha).symm.trans ((correct b).mp hb)))
  cases h : actual with
  | some n =>
    have good : near (e.symm n) := (correct _).2 (by simpa using h)
    rw [(decode_of_unique single).1 _ good, Option.map_some, e.apply_symm_apply]
  | none =>
    cases hdec : decode near with
    | none => rfl
    | some m => exact nomatch h.symm.trans ((correct m).mp (decode_some hdec).1)

end LinearCodes.RowAgreement
