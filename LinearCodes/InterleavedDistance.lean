import LinearCodes.NovelBasisFFT
import Mathlib.Algebra.Polynomial.Roots

/-! Row-distance and unique decoding for interleaved polynomial evaluations.
One differing column suffices for the scalar root bound, so the minimum distance
does not carry a factor for the number of columns. These are deterministic
code-distance statements, not a proximity test or Fiat–Shamir security proof. -/
namespace LinearCodes.InterleavedDistance
open Polynomial
open scoped BigOperators
variable {F : Type} [Field F] {D columns : ℕ}

abbrev Word (F : Type) (D columns : ℕ) := Fin D → Fin columns → F

noncomputable def distance (a b : Word F D columns) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => a i ≠ b i).card

def evaluate (points : Fin D → F) (p : Fin columns → F[X]) : Word F D columns :=
  fun i j => (p j).eval (points i)

omit [Field F] in
theorem distance_symm (a b : Word F D columns) : distance a b = distance b a := by
  classical
  simp only [distance, ne_comm]

omit [Field F] in
theorem distance_triangle (a b c : Word F D columns) :
    distance a c ≤ distance a b + distance b c := by
  classical
  apply le_trans (Finset.card_le_card (show
    (Finset.univ.filter fun i => a i ≠ c i) ⊆
      (Finset.univ.filter fun i => a i ≠ b i) ∪
      (Finset.univ.filter fun i => b i ≠ c i) from ?_)) (Finset.card_union_le _ _)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_contra hn
  push Not at hn
  exact hi (hn.1.trans hn.2)

variable [DecidableEq F]

/-- Select one differing column. Rows where all columns agree are a subset of
that column difference polynomial's roots; there is no union over columns. -/
theorem agreement_le (points : Fin D → F) (hinj : Function.Injective points)
    (p q : Fin columns → F[X]) (j : Fin columns) (hne : p j ≠ q j) :
    (Finset.univ.filter fun i => evaluate points p i = evaluate points q i).card ≤
      (p j - q j).natDegree := by
  classical
  let same := Finset.univ.filter fun i => evaluate points p i = evaluate points q i
  have hpq : p j - q j ≠ 0 := sub_ne_zero.mpr hne
  have hsub : same.image points ⊆ (p j - q j).roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpq]
    change (p j-q j).eval (points i) = 0
    rw [Polynomial.eval_sub]
    exact sub_eq_zero.mpr (congrFun (Finset.mem_filter.mp hi).2 j)
  calc
    same.card = (same.image points).card := (Finset.card_image_of_injective same hinj).symm
    _ ≤ (p j-q j).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (p j-q j).roots.card := (p j-q j).roots.toFinset_card_le
    _ ≤ (p j-q j).natDegree := Polynomial.card_roots' _

/-- An interleaved degree-<m code has row distance at least D-m+1,
independently of the number of columns. -/
theorem minimum_distance (points : Fin D → F) (hinj : Function.Injective points)
    (m : ℕ) (hmD : m ≤ D) (p q : Fin columns → F[X])
    (hp : ∀ j, (p j).natDegree < m) (hq : ∀ j, (q j).natDegree < m)
    (hne : p ≠ q) :
    D-m+1 ≤ distance (evaluate points p) (evaluate points q) := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, p j ≠ q j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hdegree : (p j-q j).natDegree < m :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (hp j) (hq j))
  have hagree := agreement_le points hinj p q j hj
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin D)))
    (fun i => evaluate points p i = evaluate points q i)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have hdist : (Finset.univ.filter fun i => ¬evaluate points p i = evaluate points q i).card =
      distance (evaluate points p) (evaluate points q) := by
    unfold distance
    congr 1
    ext i
    simp
  rw [hdist] at hsplit
  omega

/-- Two different polynomial codewords cannot both be close to any received
row word when their error radii sum to less than the minimum distance. The
received word need not be an encoding or honestly generated. -/
theorem unique_decoding (points : Fin D → F) (hinj : Function.Injective points)
    (m : ℕ) (hmD : m ≤ D) (p q : Fin columns → F[X])
    (hp : ∀ j, (p j).natDegree < m) (hq : ∀ j, (q j).natDegree < m)
    (received : Word F D columns)
    (hclose : distance (evaluate points p) received +
      distance (evaluate points q) received < D-m+1) : p = q := by
  by_contra hne
  have hmin := minimum_distance points hinj m hmD p q hp hq hne
  have htri := distance_triangle (evaluate points p) received (evaluate points q)
  rw [distance_symm received] at htri
  omega

/-- Apply the distance theorem to the degree-proved novel-basis messages.
The distinctness premise concerns the polynomial messages, not an assumed
injectivity/security property of their encodings. -/
theorem novelBasis_minimum_distance_of_polynomial_ne (beta : ℕ → F) (k m : ℕ)
    (hm : 0 < m) (hsize : m ≤ 2^k) (hmD : m ≤ D)
    (hbeta : ∀ j < k, (NovelBasis.Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin D → F) (hinj : Function.Injective points)
    (a b : Fin columns → Fin m → F)
    (hne : (fun j => ∑ i : Fin m, C (a j i) * NovelBasis.basis beta k i.val) ≠
      (fun j => ∑ i : Fin m, C (b j i) * NovelBasis.basis beta k i.val)) :
    D-m+1 ≤ distance
      (fun x j => NovelBasis.encode beta k m D points (a j) x)
      (fun x j => NovelBasis.encode beta k m D points (b j) x) := by
  have h := minimum_distance points hinj m hmD _ _
    (fun j => NovelBasis.message_natDegree_lt beta k m hm hsize hbeta (a j))
    (fun j => NovelBasis.message_natDegree_lt beta k m hm hsize hbeta (b j)) hne
  have ha : (fun x j => NovelBasis.encode beta k m D points (a j) x) =
      evaluate points (fun j => ∑ i : Fin m, C (a j i) * NovelBasis.basis beta k i.val) := by
    funext x j
    exact NovelBasis.encode_eq_eval beta k m D points (a j) x
  have hb : (fun x j => NovelBasis.encode beta k m D points (b j) x) =
      evaluate points (fun j => ∑ i : Fin m, C (b j i) * NovelBasis.basis beta k i.val) := by
    funext x j
    exact NovelBasis.encode_eq_eval beta k m D points (b j) x
  rw [ha,hb]
  exact h

/-- Distinct coefficient matrices attain the same column-independent distance
bound. Coefficient injectivity is proved from the invertible FFT, not assumed. -/
theorem novelBasis_minimum_distance [CharP F 2] (beta : ℕ → F) (k m : ℕ)
    (hm : 0 < m) (hsize : m ≤ 2^k) (hmD : m ≤ D)
    (hbeta : ∀ j < k, (NovelBasis.Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin D → F) (hinj : Function.Injective points)
    (a b : Fin columns → Fin m → F) (hne : a ≠ b) :
    D-m+1 ≤ distance
      (fun x j => NovelBasis.encode beta k m D points (a j) x)
      (fun x j => NovelBasis.encode beta k m D points (b j) x) := by
  apply novelBasis_minimum_distance_of_polynomial_ne beta k m hm hsize hmD hbeta points hinj a b
  intro heq
  apply hne
  funext j
  apply NovelBasis.FFT.message_polynomial_injective beta k m hsize hbeta
  exact congrFun heq j

/-- Unique decoding of the actual novel-basis coefficient matrix against an
arbitrary received rowword; no oracle extraction premise is used. -/
theorem novelBasis_unique_decoding [CharP F 2] (beta : ℕ → F) (k m : ℕ)
    (hm : 0 < m) (hsize : m ≤ 2^k) (hmD : m ≤ D)
    (hbeta : ∀ j < k, (NovelBasis.Wpoly beta j).eval (beta j) ≠ 0)
    (points : Fin D → F) (hinj : Function.Injective points)
    (a b : Fin columns → Fin m → F) (received : Word F D columns)
    (hclose : distance (fun x j => NovelBasis.encode beta k m D points (a j) x) received +
      distance (fun x j => NovelBasis.encode beta k m D points (b j) x) received < D-m+1) :
    a = b := by
  by_contra hne
  have hmin := novelBasis_minimum_distance beta k m hm hsize hmD hbeta points hinj a b hne
  have htri := distance_triangle
    (fun x j => NovelBasis.encode beta k m D points (a j) x) received
    (fun x j => NovelBasis.encode beta k m D points (b j) x)
  rw [distance_symm received] at htri
  omega

end LinearCodes.InterleavedDistance
