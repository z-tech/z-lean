import IOPKnowledge.ProbBridge
import Mathlib.Algebra.BigOperators.Field

/-! Uniform observations of an additive pad map, sampled at a tuple of row positions.
Applications supply surjectivity on distinct positions up to their pad budget. -/

namespace LinearCodes.Sampling
open LinearCodes LinearCodes.Uniform
open scoped BigOperators
variable {X P V : Type} [DecidableEq X] [AddGroup P] [AddGroup V]

def readIndex {t : ℕ} (Q : Fin t → X) (i : Fin t) : ↥(Finset.univ.image Q) :=
  ⟨Q i, Finset.mem_image_of_mem Q (Finset.mem_univ i)⟩

def sample (row : X → P →+ V) {t : ℕ} (Q : Fin t → X) : P →+ (↥(Finset.univ.image Q) → V) :=
  AddMonoidHom.pi fun x => row x.val

def DistinctSurjective (row : X → P →+ V) (budget : ℕ) : Prop :=
  ∀ r (xs : Fin r → X), Function.Injective xs → r ≤ budget →
    Function.Surjective (fun p : P => fun i => row (xs i) p)

theorem sample_surjective (row : X → P →+ V) {budget t : ℕ} (h : DistinctSurjective row budget)
    (Q : Fin t → X) (hq : (Finset.univ.image Q).card ≤ budget) : Function.Surjective (sample row Q) := by
  classical
  let D := Finset.univ.image Q
  let xs (i : Fin D.card) := (D.equivFin.symm i).val
  intro y
  obtain ⟨p, hp⟩ := h D.card xs (Subtype.val_injective.comp D.equivFin.symm.injective) hq
    (fun i => y (D.equivFin.symm i))
  refine ⟨p, funext fun x => ?_⟩
  simpa [sample, xs] using congrFun hp (D.equivFin x)

/-- A query tuple can contain repeated positions; its consistent values lift to a function
on the set of distinct positions. -/
theorem realizeReads (row : X → P →+ V) {budget t : ℕ} (h : DistinctSurjective row budget)
    (Q : Fin t → X) (hq : (Finset.univ.image Q).card ≤ budget) (y : Fin t → V)
    (hy : ∀ i i', Q i = Q i' → y i = y i') : ∃ p : P, (fun i => row (Q i) p) = y := by
  classical
  have mem (x : ↥(Finset.univ.image Q)) : ∃ i, Q i = x.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    exact ⟨i, hi⟩
  obtain ⟨p, hp⟩ := sample_surjective row h Q hq (fun x => y (mem x).choose)
  exact ⟨p, funext fun i => (congrFun hp (readIndex Q i)).trans (hy _ i (mem _).choose_spec)⟩

/-- Projecting an arbitrary response onto its first occurrence has exactly the
same range as reading a padded word when the distinct positions fit the budget. -/
theorem range_reads (row : X → P →+ V) {budget t : ℕ} (h : DistinctSurjective row budget)
    (Q : Fin t → X) (hq : (Finset.univ.image Q).card ≤ budget) (pick : Fin t → Fin t)
    (same : ∀ i, Q (pick i) = Q i) (consistent : ∀ i j, Q i = Q j → pick i = pick j) :
    (AddMonoidHom.pi (fun i => row (Q i))).range =
      (AddMonoidHom.pi (fun i => Pi.evalAddMonoidHom (fun _ : Fin t => V) (pick i))).range := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun i => row (Q i) p, funext fun i => congrArg (fun x => row x p) (same i)⟩
  · rintro ⟨v, rfl⟩
    exact realizeReads row h Q hq (fun i => v (pick i)) (fun i j eq => congrArg v (consistent i j eq))

variable [Fintype P] [Fintype V]

/-- Translating the source preserves the joint law of all reads, including repeats. -/
theorem readShiftLaw (row : X → P →+ V) {budget t : ℕ} (h : DistinctSurjective row budget)
    (Q : Fin t → X) (hq : (Finset.univ.image Q).card ≤ budget)
    (src : X → V) (ev : (Fin t → V) → Bool) :
    IOPContract.prob (fun p : P => ev (fun i => row (Q i) p + src (Q i))) =
      IOPContract.prob (fun p : P => ev (fun i => row (Q i) p)) := by
  simp only [IOPKnowledge.ProbBridge.prob_eq_seedProb]
  let e := fun y : ↥(Finset.univ.image Q) → V => ev (fun i => y (readIndex Q i)) = true
  have hs := sample_surjective row h Q hq
  exact (seedProb_comp_masked_surjective (sample row Q) hs (fun x => src x.val) e).trans
    (seedProb_comp_surjective_addHom (sample row Q) hs e).symm

section Multicolumn
variable {F : Type} [Field F] {k : ℕ}

def dotRow (g : X → Fin k → F) (x : X) : (Fin k → F) →+ F where
  toFun p := ∑ j, p j * g x j
  map_zero' := by simp
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]

def batchRow (I : Type) (row : X → P →+ V) (x : X) : (I → P) →+ (I → V) where
  toFun p i := row x (p i)
  map_zero' := funext fun _ => map_zero (row x)
  map_add' p q := funext fun i => map_add (row x) (p i) (q i)

omit [DecidableEq X] [Fintype P] [Fintype V] in
theorem batchSurjective (I : Type) (row : X → P →+ V) {k : ℕ} (h : DistinctSurjective row k) :
    DistinctSurjective (batchRow I row) k := by
  intro r xs hi hr y
  choose p hp using fun i : I => h r xs hi hr (fun j => y j i)
  exact ⟨p, funext fun j => funext fun i => congrFun (hp i) j⟩
end Multicolumn

variable {F : Type} [Field F]

/-- Surjectivity of the pad map at every set of `≤ P` DISTINCT rows realizes any source on an
arbitrary (repeating) tuple whose image has `≤ P` elements, by a single pad vector. -/
theorem exists_shift {X : Type} [DecidableEq X] {P : ℕ} (g : X → Fin P → F)
    (hsurj : ∀ (r : ℕ) (rows : Fin r → X), Function.Injective rows → r ≤ P →
      Function.Surjective (fun pads : Fin P → F => fun i => ∑ j, pads j * g (rows i) j))
    {t : ℕ} (Q : Fin t → X) (hQ : (Finset.univ.image Q).card ≤ P) (v : X → F) :
    ∃ δ : Fin P → F, ∀ i, ∑ j, δ j * g (Q i) j = v (Q i) := by
  obtain ⟨p, hp⟩ := realizeReads (dotRow g) hsurj Q hQ (v ∘ Q) (fun _ _ eq => congrArg v eq)
  exact ⟨p, congrFun hp⟩

/-- Repeated positions carry equal values; extend those values to the query domain once. -/
theorem exists_sample {X : Type} [DecidableEq X] {P : ℕ} (g : X → Fin P → F)
    (hsurj : ∀ (r : ℕ) (rows : Fin r → X), Function.Injective rows → r ≤ P →
      Function.Surjective (fun pads : Fin P → F => fun i => ∑ j, pads j * g (rows i) j))
    {t : ℕ} (Q : Fin t → X) (hQ : (Finset.univ.image Q).card ≤ P) (Y : Fin t → F)
    (hY : ∀ i i', Q i = Q i' → Y i = Y i') :
    ∃ δ : Fin P → F, ∀ i, ∑ j, δ j * g (Q i) j = Y i := by
  obtain ⟨p, hp⟩ := realizeReads (dotRow g) hsurj Q hQ Y hY
  exact ⟨p, congrFun hp⟩

end LinearCodes.Sampling
