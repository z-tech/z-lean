import LinearCodes.MCA.Definitions
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Uniform finite masks

General event laws for bijections, surjective additive maps, and dependent masks.
This layer imports neither the Zook protocol nor its IOP contract.
-/

namespace LinearCodes.Uniform
open scoped BigOperators

/-- `seedProb` is the accepted count over the seed-space size, for ANY decidability instance. -/
theorem seedProb_eq_card_div {S : Type*} [Fintype S] (P : S → Prop) [DecidablePred P] :
    LinearCodes.seedProb P = ((Finset.univ.filter P).card : ℚ) / Fintype.card S := by
  unfold LinearCodes.seedProb
  congr 3
  ext x
  simp only [Finset.mem_filter]

/-- Uniform finite coins are invariant under a bijection, for every event. -/
theorem seedProb_comp_bijective {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B) (hf : Function.Bijective f) (P : B → Prop) :
    LinearCodes.seedProb (fun a => P (f a)) = LinearCodes.seedProb P := by
  classical
  let e := Equiv.ofBijective f hf
  rw [seedProb_eq_card_div, seedProb_eq_card_div]
  have hcard : (Finset.univ.filter fun a => P (f a)).card =
      (Finset.univ.filter fun b => P b).card := by
    rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
    rfl
  rw [hcard, Fintype.card_congr e]

/-- A surjective additive map sends uniform input coins to uniform output coins (all fibers
have the size of the kernel; injectivity is not needed). -/
theorem seedProb_comp_surjective_addHom {A B : Type*} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f) (P : B → Prop) :
    LinearCodes.seedProb (fun a => P (f a)) = LinearCodes.seedProb P := by
  classical
  let k := (Finset.univ.filter fun a : A => f a = 0).card
  have hcount (test : B → Prop) [DecidablePred test] :
      (Finset.univ.filter fun a => test (f a)).card =
        (Finset.univ.filter fun b => test b).card * k := by
    have hc := Finset.sum_card_fiberwise_eq_card_filter Finset.univ
      (Finset.univ.filter fun b => test b) f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← hc]
    apply Finset.sum_const_nat
    intro b _
    exact AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)
  have hdom : Fintype.card A = Fintype.card B * k := by
    simpa using hcount (fun _ => True)
  have hk : k ≠ 0 := by
    apply Nat.ne_of_gt
    apply Finset.card_pos.mpr
    exact ⟨0, by simp⟩
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  rw [seedProb_eq_card_div, seedProb_eq_card_div, hcount P, hdom, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ hkQ

/-- A surjective additive pad plus any fixed hidden source leaves the whole vector uniform. -/
theorem seedProb_comp_masked_surjective {A B : Type*} [AddGroup A] [AddGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (source : B) (P : B → Prop) :
    LinearCodes.seedProb (fun a => P (f a + source)) = LinearCodes.seedProb P := by
  calc
    _ = LinearCodes.seedProb (fun b => P (b + source)) :=
      seedProb_comp_surjective_addHom f hf (fun b => P (b + source))
    _ = LinearCodes.seedProb P :=
      seedProb_comp_bijective (fun b => b + source) (Equiv.addRight source).bijective P

/-- A dependent one-time pad is a bijection on the joint coin space; the shift may depend
arbitrarily on all the first coins. -/
def triangularMask {A C : Type*} [AddGroup C] (shift : A → C) : A × C ≃ A × C where
  toFun x := (x.1, x.2 + shift x.1)
  invFun x := (x.1, x.2 - shift x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- Preserve an independent full vector alongside a surjective pad map. -/
def jointMap {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ B) : (A × C) →+ (B × C) where
  toFun x := (f x.1, x.2)
  map_zero' := by simp
  map_add' x y := by simp

/-- Sampled padded observations and a full masked vector (whose shift may depend on the
pad coins) are JOINTLY uniform, for every joint event. -/
theorem seedProb_joint_mask {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : A →+ B)
    (hf : Function.Surjective f) (source : B) (shift : A → C)
    (P : B × C → Prop) :
    LinearCodes.seedProb (fun coins : A × C =>
      P (f coins.1 + source, coins.2 + shift coins.1)) = LinearCodes.seedProb P := by
  have hsurj : Function.Surjective (jointMap (C := C) f) := by
    rintro ⟨b, c⟩
    obtain ⟨a, ha⟩ := hf b
    exact ⟨(a, c), by simp [jointMap, ha]⟩
  let test : A × C → Prop := fun x => P (f x.1 + source, x.2)
  calc
    _ = LinearCodes.seedProb test :=
      seedProb_comp_bijective (triangularMask shift) (triangularMask shift).bijective test
    _ = LinearCodes.seedProb P := by
      simpa [test, jointMap] using
        seedProb_comp_masked_surjective (jointMap (C := C) f) hsurj (source, 0) P

/-- Conditioning on the first coordinate: the law of a product coin space is the average of
the fiber laws (finite nonempty or empty first factor; empty gives `0 = 0/0`). -/
theorem seedProb_product {A B : Type*} [Fintype A] [Fintype B] (P : A → B → Prop) :
    LinearCodes.seedProb (fun x : A × B => P x.1 x.2) =
      (∑ a : A, LinearCodes.seedProb (P a)) / Fintype.card A := by
  classical
  rw [seedProb_eq_card_div]
  have hcard : (Finset.univ.filter fun x : A × B => P x.1 x.2).card =
      ∑ a : A, (Finset.univ.filter fun b => P a b).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [seedProb_eq_card_div]
  rw [hcard, Nat.cast_sum, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_div, div_div, mul_comm (Fintype.card A : ℚ)]

/-- The observation map may be selected after seeing the full masked vector `u`; if each
`f u` is surjective, the joint view `(observations, u)` is exactly jointly uniform. -/
theorem seedProb_adaptive_joint_mask {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    [Fintype A] [Fintype B] [Fintype C] (f : C → A →+ B)
    (hf : ∀ u, Function.Surjective (f u)) (source : C → B) (shift : A → C)
    (P : B × C → Prop) :
    LinearCodes.seedProb (fun coins : A × C =>
      let u := coins.2 + shift coins.1
      P (f u coins.1 + source u, u)) = LinearCodes.seedProb P := by
  let test : A × C → Prop := fun x => P (f x.2 x.1 + source x.2, x.2)
  calc
    _ = LinearCodes.seedProb test :=
      seedProb_comp_bijective (triangularMask shift) (triangularMask shift).bijective test
    _ = LinearCodes.seedProb (fun x : C × A => P (f x.1 x.2 + source x.1, x.1)) :=
      (seedProb_comp_bijective (Equiv.prodComm C A) (Equiv.prodComm C A).bijective test).symm
    _ = (∑ u : C, LinearCodes.seedProb (fun a : A => P (f u a + source u, u))) /
        Fintype.card C :=
      seedProb_product (fun u : C => fun a : A => P (f u a + source u, u))
    _ = (∑ u : C, LinearCodes.seedProb (fun b : B => P (b, u))) / Fintype.card C := by
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      exact seedProb_comp_masked_surjective (f u) (hf u) (source u) (fun b => P (b, u))
    _ = LinearCodes.seedProb (fun x : C × B => P (x.2, x.1)) :=
      (seedProb_product (fun u : C => fun b : B => P (b, u))).symm
    _ = LinearCodes.seedProb P :=
      seedProb_comp_bijective (Equiv.prodComm C B) (Equiv.prodComm C B).bijective P


end LinearCodes.Uniform
