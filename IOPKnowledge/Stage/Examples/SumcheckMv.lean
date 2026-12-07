import IOPKnowledge.Stage.Examples.Sumcheck
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Polynomial

/-! # Example: multivariate sumcheck

The `Oracle` interface of `Sumcheck`, instantiated by a multivariate polynomial over a finite field:
round polynomials are partial hypercube sums, defined by structural recursion on the number of variables
left to sum (no Finset bijections). Gives the sumcheck IOP for `p : MvPolynomial (Fin (m+1)) F` with
individual degrees at most `d`. -/
open Polynomial

namespace StageExamples.SumcheckMv
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- overwrite coordinate `j` -/
def set {α : Type} (y : Fin (m+1) → α) (j : ℕ) (c : α) : Fin (m+1) → α := fun i => if i.val = j then c else y i

variable (p : MvPolynomial (Fin (m+1)) F)

/-- sum over the last `t` coordinates (indices `m+1-t .. m`) of the Boolean hypercube, polynomial values -/
def HP : ℕ → (Fin (m+1) → F[X]) → F[X]
  | 0, y => MvPolynomial.aeval y p
  | t+1, y => HP t (set y (m - t) (C 0)) + HP t (set y (m - t) (C 1))

/-- the same sum, field values -/
def H : ℕ → (Fin (m+1) → F) → F
  | 0, y => MvPolynomial.eval y p
  | t+1, y => H t (set y (m - t) 0) + H t (set y (m - t) 1)

omit [Fintype F] [DecidableEq F] in
theorem eval_aeval (x : F) (y : Fin (m+1) → F[X]) (q : MvPolynomial (Fin (m+1)) F) :
    (MvPolynomial.aeval y q).eval x = MvPolynomial.eval (fun i => (y i).eval x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q n hq => simp [hq]

omit [Fintype F] [DecidableEq F] in
theorem eval_HP (x : F) : ∀ t (y : Fin (m+1) → F[X]), (HP p t y).eval x = H p t (fun i => (y i).eval x)
  | 0, y => eval_aeval x y p
  | t+1, y => by
      simp only [HP, H, eval_add, eval_HP x t]
      congr 2 <;> funext i <;> simp only [set] <;> split_ifs <;> simp

omit [Fintype F] [DecidableEq F] in
theorem H_congr : ∀ t (y y' : Fin (m+1) → F), (∀ i : Fin (m+1), i.val < m + 1 - t → y i = y' i) →
    H p t y = H p t y'
  | 0, y, y', h => by
      show MvPolynomial.eval y p = MvPolynomial.eval y' p
      rw [show y = y' from funext fun i => h i (by omega)]
  | t+1, y, y', h => by
      simp only [H]
      congr 1 <;> refine H_congr t _ _ fun i hi => ?_ <;> simp only [set] <;> split_ifs <;> first
        | rfl | exact h i (by omega)

/-- the point of round `k`: challenges below `k`, the variable at `k` -/
def point (k : ℕ) (r : Fin (m+1) → F) : Fin (m+1) → F[X] :=
  fun i => if i.val < k then C (r i) else if i.val = k then X else 0

/-- coordinates `≠ i0` are constants and coordinate `i0` is `X` -/
def Good (i0 : Fin (m+1)) (y : Fin (m+1) → F[X]) : Prop :=
  (y i0 = X ∨ ∃ c, y i0 = C c) ∧ ∀ i, i ≠ i0 → ∃ c, y i = C c

omit [Fintype F] [DecidableEq F] in
theorem natDegree_aeval {i0 : Fin (m+1)} {y : Fin (m+1) → F[X]} (hy : Good i0 y) :
    (MvPolynomial.aeval y p).natDegree ≤ MvPolynomial.degreeOf i0 p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have hle : ∀ i ∈ s.support, ((y i) ^ s i).natDegree ≤ if i = i0 then s i else 0 := by
    intro i _
    refine natDegree_pow_le.trans ?_
    by_cases h : i = i0
    · subst h; rcases hy.1 with h1 | ⟨c, h1⟩ <;> simp [h1]
    · obtain ⟨c, hc⟩ := hy.2 i h; simp [hc, h]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact MvPolynomial.monomial_le_degreeOf i0 hs
  · exact Nat.zero_le _

omit [Fintype F] [DecidableEq F] in
theorem natDegree_HP {i0 : Fin (m+1)} (hd : MvPolynomial.degreeOf i0 p ≤ d) :
    ∀ t (y : Fin (m+1) → F[X]), t ≤ m - i0.val → Good i0 y → (HP p t y).natDegree ≤ d
  | 0, y, _, hy => (natDegree_aeval p hy).trans hd
  | t+1, y, ht, hy => by
      have hne : ∀ c : F, Good i0 (set y (m - t) (C c)) := fun c => by
        refine ⟨?_, fun i hi => ?_⟩
        · simp only [set]; rw [ite_eq_right (by omega)]; exact hy.1
        · simp only [set]; split_ifs
          · exact ⟨c, rfl⟩
          · exact hy.2 i hi
      exact (natDegree_add_le _ _).trans (max_le (natDegree_HP hd t _ (by omega) (hne 0))
        (natDegree_HP hd t _ (by omega) (hne 1)))

variable {d : ℕ} (hd : ∀ i, MvPolynomial.degreeOf i p ≤ d)

/-- **The polynomial oracle**: round `k` is the hypercube sum over coordinates `k+1 .. m`. -/
def oracle : Sumcheck.Oracle F m d where
  round k r := HP p (m - k) (point k r)
  final r := MvPolynomial.eval r p
  total := H p (m + 1) (fun _ => 0)
  deg k r := by
    by_cases hk : k ≤ m
    · refine natDegree_HP p (i0 := ⟨k, by omega⟩) (hd _) _ _ le_rfl ⟨Or.inl (by simp [point]), fun i hi => ?_⟩
      have : i.val ≠ k := fun e => hi (Fin.ext e)
      by_cases h : i.val < k
      · exact ⟨r i, by simp [point, h]⟩
      · exact ⟨0, by simp [point, h, this]⟩
    · have : m - k = 0 := by omega
      rw [this]
      refine (natDegree_aeval p (i0 := Fin.last m) ⟨Or.inr ⟨r (Fin.last m), by simp [point, show m < k by omega]⟩, fun i hi => ⟨r i, ?_⟩⟩).trans (hd _)
      · simp [point, show i.val < k by have := i.isLt; omega]
  loc k r r' h := by
    congr 1; funext i; simp only [point]; split_ifs with hi
    · rw [h i hi]
    · rfl
    · rfl
  start r := by
    rw [eval_HP, eval_HP]
    simp only [H, Nat.sub_self, Nat.sub_zero]
    congr 1 <;> refine H_congr p m _ _ fun i hi => ?_ <;> simp only [set, point] <;> split_ifs <;> simp_all
  step k r hk := by
    rw [eval_HP, eval_HP, eval_HP, show m - k = (m - (k+1)) + 1 by omega]
    simp only [H, show m - (m - (k+1)) = k + 1 by omega]
    congr 1 <;> refine H_congr p _ _ _ fun i hi => ?_ <;> simp only [set, point] <;> split_ifs <;> simp_all <;>
      first | omega | exact congrArg r (Fin.ext (by assumption))
  last r := by
    simp only [Nat.sub_self, HP]
    rw [eval_aeval]; refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
    simp only [point]; split_ifs with h1 h2
    · simp
    · simp; congr 1; exact Fin.ext (by simp [h2])
    · exact absurd i.isLt (by omega)


-- ### the recursive sum is the hypercube sum (for the auditor-facing statement)
def bit (c : Bool) : F := if c then 1 else 0

/-- `y` below index `m+1-t`, the bits of `b` from there on -/
def ext (t : ℕ) (y : Fin (m+1) → F) (b : Fin t → Bool) : Fin (m+1) → F :=
  fun i => if h : m + 1 - t ≤ i.val then bit (b ⟨i.val - (m + 1 - t), by have := i.isLt; omega⟩) else y i

omit [Fintype F] [DecidableEq F] in
theorem cons_mk {t : ℕ} (c : Bool) (b : Fin t → Bool) (n : ℕ) (h : n < t + 1) :
    (Fin.cons c b : Fin (t+1) → Bool) ⟨n, h⟩ = if h0 : n = 0 then c else b ⟨n - 1, by omega⟩ := by
  rcases n with _ | n
  · rfl
  · simp only [Nat.add_one_ne_zero, dite_false]; exact Fin.cons_succ (α := fun _ => Bool) c b ⟨n, by omega⟩

omit [Fintype F] [DecidableEq F] in
theorem ext_cons {t : ℕ} (ht : t + 1 ≤ m + 1) (y : Fin (m+1) → F) (c : Bool) (b : Fin t → Bool) :
    ext (t+1) y (Fin.cons c b) = ext t (set y (m - t) (bit c)) b := by
  funext i
  simp only [ext, set, cons_mk]
  split_ifs <;> first | omega | rfl | exact congrArg _ (congrArg b (Fin.ext (by simp only; omega)))

omit [Fintype F] [DecidableEq F] in
theorem H_sum : ∀ t, t ≤ m + 1 → ∀ y, H p t y = ∑ b : Fin t → Bool, MvPolynomial.eval (ext t y b) p
  | 0, _, y => by
      rw [Fintype.sum_unique]; simp only [H]
      refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
      simp only [ext]; rw [dite_eq_right (by have := i.isLt; omega)]
  | t+1, ht, y => by
      have e := Fintype.sum_equiv (Fin.consEquiv fun _ => Bool)
        (fun x : Bool × (Fin t → Bool) => MvPolynomial.eval (ext (t+1) y (Fin.cons x.1 x.2)) p)
        (fun b => MvPolynomial.eval (ext (t+1) y b) p) (fun _ => rfl)
      show H p t (set y (m - t) 0) + H p t (set y (m - t) 1) = _
      rw [← e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, H_sum t (by omega), H_sum t (by omega)]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_ <;> rw [ext_cons ht] <;> simp [bit]

omit [Fintype F] in
/-- **The claimed sum is the Boolean hypercube sum of `p`.** -/
theorem total_eq : (oracle p hd).total = ∑ b : Fin (m+1) → Bool, MvPolynomial.eval (fun i => bit (b i)) p := by
  show H p (m+1) _ = _
  rw [H_sum p _ le_rfl]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine congrArg (fun z => MvPolynomial.eval z p) (funext fun i => ?_)
  simp only [ext, Nat.sub_self, Nat.zero_le, dite_true, Nat.sub_zero]

/-- **Sumcheck for a multivariate polynomial**: knowledge soundness at `d/|F|` per round. -/
noncomputable def knowledge := Sumcheck.knowledge (oracle p hd)
theorem complete : (Sumcheck.author (oracle p hd)).toIOP.Complete (fun v _ => v = (oracle p hd).total) :=
  Sumcheck.complete _

/-- Completeness, with the relation stated as the hypercube sum. -/
theorem complete_hypercube : (Sumcheck.author (oracle p hd)).toIOP.Complete
    (fun v _ => v = ∑ b : Fin (m+1) → Bool, MvPolynomial.eval (fun i => bit (b i)) p) := by
  rw [← total_eq p hd]; exact Sumcheck.complete _

end
end StageExamples.SumcheckMv
