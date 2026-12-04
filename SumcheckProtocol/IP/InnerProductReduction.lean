import SumcheckProtocol.IP.InnerProduct
import SumcheckProtocol.Src.Hypercube
import CompPoly.Multivariate.MvPolyEquiv.Eval
import CompPoly.Multivariate.Eval
import IOPKnowledge.RoundDegree

/-!
# Partial claim reduction for the inner-product sumcheck client (Boolean hypercube, multilinear)

**Boolean-hypercube, multilinear case only.** Every statement below is about the domain `[0, 1]`
(the sum `Σ_{x ∈ {0,1}^n} f(x) · g(x)`) and about `f, g` of `degreeOf ≤ 1` in every variable
(honest checks and soundness), because `IOPKnowledge.RoundDegree`'s hypercube round function is
the `{0,1}^n` one. **Claim reduction only:** no knowledge-soundness / zero-knowledge statement,
and no "acceptance of the remaining transcript" premise. The first `k ≤ n` rounds are certified on
their own.

Contents:

* `eval_line_deg` / `eval_lines_deg` — the reusable **CMvPolynomial degree bridge**: if
  `p.degreeOf j ≤ d` then every coordinate line `Y ↦ eval (update x j Y) p` is the evaluation of a
  univariate polynomial of `natDegree ≤ d` (`IOPKnowledge.RoundDegree.Deg`). Valid for every
  `CMvPolynomial` client, not just the inner product.
* `honestClaim_bool_eq_cubeSum` — the existing client's `honestClaim [0, 1] p` is
  `IOPKnowledge.RoundDegree.cubeSum (fun x => eval x p)`; `honestClaim_mul_eq_cubeSum_ip` is the
  inner-product form for `f * g`.
* `innerProduct_partial_honest` — honest preservation of the first `k` rounds;
  `innerProduct_partial_soundness` — the `2k/|F|` bound for every causal prover strategy
  (`_zero`, `_full` are the `k = 0`, `k = n` cases).

Consumers of the structure `InnerProductStatement` instantiate with `I.f`, `I.g`, `I.claim` and
`I.domain = [0, 1]` (`innerProduct_partial_honest_stmt`, `innerProduct_partial_soundness_stmt`).
-/

namespace InnerProduct

open CPoly Polynomial IOPKnowledge.RoundDegree IOPKnowledge.PartialReduction

/-! ## The degree bridge `CMvPolynomial.degreeOf ↦ Deg` of coordinate lines -/

section DegreeBridge

variable {𝔽 : Type*} [Field 𝔽] [BEq 𝔽] [LawfulBEq 𝔽] {n : ℕ}

omit [Field 𝔽] in
private theorem deg_sum_mem {F : Type*} [CommRing F] {ι : Type*} (s : Finset ι) {d : ℕ}
    {f : ι → F → F} (hf : ∀ i ∈ s, Deg d (f i)) : Deg d (fun Y => ∑ i ∈ s, f i Y) := by
  have := Deg.sum (Finset.univ : Finset s) (f := fun i : s => f i) (fun i => hf i i.2)
  have e : (fun Y => ∑ i ∈ s, f i Y) = fun Y => ∑ i : s, f i Y :=
    funext fun Y => (Finset.sum_coe_sort s fun i => f i Y).symm
  rw [e]
  exact this

omit [BEq 𝔽] [LawfulBEq 𝔽] in
/-- **Degree bridge (reusable, TO UPSTREAM next to `CMvPolynomial.degreeOf`).** Along the
`j`-th coordinate line through `x`, `eval` of a `CMvPolynomial` is the evaluation of a univariate
polynomial of `natDegree ≤ p.degreeOf j`. -/
theorem eval_line_deg (p : CMvPolynomial n 𝔽) (j : Fin n) (x : Fin n → 𝔽) :
    Deg (p.degreeOf j) fun Y => CMvPolynomial.eval (Function.update x j Y) p := by
  have hdeg : p.degreeOf j = (fromCMvPolynomial p).degreeOf j :=
    congrFun (CPoly.degreeOf_equiv (S := 𝔽) (p := p)) j
  set P := fromCMvPolynomial p with hP
  have he : ∀ Y, CMvPolynomial.eval (Function.update x j Y) p =
      ∑ m ∈ P.support, P.coeff m * ∏ i, (Function.update x j Y) i ^ m i := fun Y => by
    rw [CPoly.eval_equiv, MvPolynomial.eval_eq']
  simp_rw [he]
  refine deg_sum_mem _ fun m hm => ?_
  have hmj : m j ≤ p.degreeOf j := hdeg ▸ MvPolynomial.monomial_le_degreeOf j hm
  have hfac : ∀ i, Deg (if i = j then m j else 0)
      (fun Y : 𝔽 => (Function.update x j Y) i ^ m i) := fun i => by
    by_cases h : i = j
    · subst h
      simpa using (Deg.id (F := 𝔽)).pow (m i)
    · simpa [h, Function.update_of_ne h] using Deg.const (x i ^ m i)
  have hprod := Deg.prod Finset.univ hfac
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hprod
  exact ((Deg.const_mul (P.coeff m) hprod).mono hmj)

omit [BEq 𝔽] [LawfulBEq 𝔽] in
/-- The degree bridge with a uniform bound: `degreeOf j ≤ d` for every variable gives per-line
degree `≤ d` for every coordinate line, in exactly the shape `RoundDegree.sumcheck_reduction`
and `honest_structure` take. -/
theorem eval_lines_deg (p : CMvPolynomial n 𝔽) {d : ℕ} (hp : ∀ i : Fin n, p.degreeOf i ≤ d) :
    ∀ (j : Fin n) (x : Fin n → 𝔽),
      Deg d fun Y => CMvPolynomial.eval (Function.update x j Y) p :=
  fun j x => (eval_line_deg p j x).mono (hp j)

omit [BEq 𝔽] [LawfulBEq 𝔽] in
/-- Product of two such polynomials: every coordinate line of `x ↦ eval x f * eval x g` has
degree `≤ d₁ + d₂`. -/
theorem eval_mul_lines_deg (f g : CMvPolynomial n 𝔽) {d₁ d₂ : ℕ}
    (hf : ∀ i : Fin n, f.degreeOf i ≤ d₁) (hg : ∀ i : Fin n, g.degreeOf i ≤ d₂) :
    ∀ (j : Fin n) (x : Fin n → 𝔽),
      Deg (d₁ + d₂) fun Y => CMvPolynomial.eval (Function.update x j Y) f *
        CMvPolynomial.eval (Function.update x j Y) g :=
  fun j x => Deg.mul (eval_lines_deg f hf j x) (eval_lines_deg g hg j x)

end DegreeBridge

/-! ## The claim correspondence: `honestClaim [0, 1] = cubeSum` -/

section Claim

variable {𝔽 : Type*} [CommRing 𝔽] [DecidableEq 𝔽] {n : ℕ}


omit [DecidableEq 𝔽] in
/-- The client's recursive sum over the domain `[0, 1]` is the `Finset` sum over `Fin m → Fin 2`
with the Boolean cast `Fin 2 → ℕ → 𝔽` (the shape `RoundDegree.cubeSum` uses). -/
theorem sumOverDomainRecursive_bool {β : Type*} [AddCommMonoid β] :
    ∀ {m : ℕ} (F : (Fin m → 𝔽) → β),
      sumOverDomainRecursive ([0, 1] : List 𝔽) (· + ·) 0 F =
        ∑ c : Fin m → Fin 2, F fun i => ((c i : ℕ) : 𝔽)
  | 0, F => by
    rw [sumOverDomainRecursive.eq_zero]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact congrArg F (funext fun i => i.elim0)
  | m + 1, F => by
    rw [sumOverDomainRecursive.eq_succ]
    simp only [List.foldl_cons, List.foldl_nil, zero_add]
    rw [sumOverDomainRecursive_bool, sumOverDomainRecursive_bool,
      ← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    have key : ∀ (a : Fin 2) (c' : Fin m → Fin 2),
        (fun i : Fin (m + 1) => Fin.cases ((a : ℕ) : 𝔽) (fun i => ((c' i : ℕ) : 𝔽)) i) =
          fun i => (((Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2) (a, c')) i : ℕ) : 𝔽) := by
      intro a c'
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.consEquiv]
    congr 1
    · exact Finset.sum_congr rfl fun c' _ => congrArg F (by simpa using key 0 c')
    · exact Finset.sum_congr rfl fun c' _ => congrArg F (by simpa using key 1 c')

/-- **Claim correspondence.** The client's `honestClaim` over the domain `[0, 1]` is the
hypercube sum `IOPKnowledge.RoundDegree.cubeSum` of the evaluation function. -/
theorem honestClaim_bool_eq_cubeSum (p : CMvPolynomial n 𝔽) :
    honestClaim ([0, 1] : List 𝔽) p = cubeSum fun x : Fin n → 𝔽 => CMvPolynomial.eval x p := by
  unfold honestClaim residualSum
  simp only []
  rw [sumOverDomainRecursive_bool]
  unfold cubeSum
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  funext i
  unfold addCasesFun
  rw [show Fin.cast _ i = Fin.natAdd 0 (i : Fin (n - 0)) from Fin.ext (by simp), Fin.addCases_right]

end Claim

/-! ## Partial claim reduction for the inner-product claim -/

section Reduction

variable {𝔽 : Type*} [Field 𝔽] [BEq 𝔽] [LawfulBEq 𝔽] [DecidableEq 𝔽] {n : ℕ}

/-- The evaluation function of the inner-product claim: `x ↦ f(x) · g(x)`. -/
def ipEval (f g : CMvPolynomial n 𝔽) : (Fin n → 𝔽) → 𝔽 :=
  fun x => CMvPolynomial.eval x f * CMvPolynomial.eval x g

/-- **Claim correspondence for the inner product.** The existing client's claim
`honestClaim [0, 1] (f * g)` (which is `Valid`'s right-hand side) is the hypercube sum of
`x ↦ f(x) · g(x)`. -/
theorem honestClaim_mul_eq_cubeSum_ip (f g : CMvPolynomial n 𝔽) :
    honestClaim ([0, 1] : List 𝔽) (f * g) = cubeSum (ipEval f g) := by
  rw [honestClaim_bool_eq_cubeSum]
  simp only [CMvPolynomial.eval_mul]
  rfl

/-- **Honest partial reduction, multilinear Boolean-hypercube inner product.** For `f, g` of
`degreeOf ≤ 1` in every variable, every `k ≤ n` and every challenge vector `r`, the honest round
functions `roundFn (ipEval f g)`, sent as the prover messages for the claim
`honestClaim [0, 1] (f * g)`, pass the degree-`≤ 2` and endpoint checks of the first `k` rounds,
and the verifier's running claim entering round `k` is the true residual
`prefixSum (ipEval f g) r k = Σ_{b ∈ {0,1}^{n-k}} f(r_{<k}, b) · g(r_{<k}, b)`. Claim reduction
only: no knowledge-soundness / zero-knowledge statement and no final-check premise. -/
theorem innerProduct_partial_honest (f g : CMvPolynomial n 𝔽)
    (hf : ∀ i : Fin n, f.degreeOf i ≤ 1) (hg : ∀ i : Fin n, g.degreeOf i ≤ 1)
    (k : ℕ) (hk : k ≤ n) (r : Fin n → 𝔽) :
    Checks k 2 (honestClaim ([0, 1] : List 𝔽) (f * g)) (roundFn (ipEval f g)) r ∧
      target (honestClaim ([0, 1] : List 𝔽) (f * g)) (roundFn (ipEval f g)) r k =
        prefixSum (ipEval f g) r k := by
  have hG : ∀ (j : Fin n) (x : Fin n → 𝔽), Deg 2 fun Y => ipEval f g (Function.update x j Y) :=
    eval_mul_lines_deg f g hf hg
  obtain ⟨-, hd, hs⟩ := honest_structure (ipEval f g) hG
  have h := honest_preservation k 2 (cubeSum (ipEval f g)) (roundFn (ipEval f g))
    (fun j hj r => hd j (lt_of_lt_of_le hj hk) r)
    (fun j hj r => hs j (lt_of_lt_of_le hj hk) r) r
  rw [honestClaim_mul_eq_cubeSum_ip]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact truth_eq_prefixSum (ipEval f g) r k hk

/-- **Honest full run (`k = n`).** After all `n` rounds the honest residual claim is the product
`f(r) · g(r)` of the evaluations at the challenge point. -/
theorem innerProduct_partial_honest_full (f g : CMvPolynomial n 𝔽)
    (hf : ∀ i : Fin n, f.degreeOf i ≤ 1) (hg : ∀ i : Fin n, g.degreeOf i ≤ 1)
    (r : Fin n → 𝔽) :
    Checks n 2 (honestClaim ([0, 1] : List 𝔽) (f * g)) (roundFn (ipEval f g)) r ∧
      target (honestClaim ([0, 1] : List 𝔽) (f * g)) (roundFn (ipEval f g)) r n =
        CMvPolynomial.eval r f * CMvPolynomial.eval r g := by
  have h := innerProduct_partial_honest f g hf hg n le_rfl r
  rw [prefixSum_last] at h
  exact h

/-- **Honest zero rounds (`k = 0`).** No check is made and the residual claim is the initial
claim, which is the hypercube sum. -/
theorem innerProduct_partial_honest_zero (f g : CMvPolynomial n 𝔽) (r : Fin n → 𝔽) :
    Checks 0 2 (honestClaim ([0, 1] : List 𝔽) (f * g)) (roundFn (ipEval f g)) r ∧
      target (honestClaim ([0, 1] : List 𝔽) (f * g)) (roundFn (ipEval f g)) r 0 =
        honestClaim ([0, 1] : List 𝔽) (f * g) :=
  ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), target_zero _ _ _⟩

/-- **Zero rounds, false claim.** With no round checked, a false claim never has a true residual:
the event `Checks 0 ∧ target 0 = prefixSum 0` is empty (for every prover, every `r`). -/
theorem innerProduct_partial_soundness_zero (f g : CMvPolynomial n 𝔽) {claim : 𝔽}
    (hne : claim ≠ honestClaim ([0, 1] : List 𝔽) (f * g))
    (ms : ℕ → (Fin n → 𝔽) → 𝔽 → 𝔽) (r : Fin n → 𝔽) :
    ¬ (Checks 0 2 claim ms r ∧ target claim ms r 0 = prefixSum (ipEval f g) r 0) := by
  rintro ⟨-, h⟩
  rw [target_zero, prefixSum_zero, ← honestClaim_mul_eq_cubeSum_ip] at h
  exact hne h

open Classical in
/-- **Partial claim reduction, multilinear Boolean-hypercube inner product.** `f, g` have
`degreeOf ≤ 1` in every variable, `claim` is not `honestClaim [0, 1] (f * g)` (the hypercube
inner product), and `ms` is an *arbitrary causal* prover strategy (round `j` message a function
`F → F` that may depend on the challenges below `j` only). For every `k ≤ n` the fraction of
challenge vectors `r` for which the degree-`≤ 2` and endpoint checks of the first `k` rounds all
pass *and* the verifier's running claim entering round `k` is the true residual
`Σ_{b ∈ {0,1}^{n-k}} f(r_{<k}, b) · g(r_{<k}, b)` is at most `2k / |F|`. Claim reduction only:
no knowledge-soundness / zero-knowledge statement, no acceptance-of-final-check premise. -/
theorem innerProduct_partial_soundness {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    [Fintype F] {n : ℕ} (f g : CMvPolynomial n F)
    (hf : ∀ i : Fin n, f.degreeOf i ≤ 1) (hg : ∀ i : Fin n, g.degreeOf i ≤ 1)
    (k : ℕ) (hk : k ≤ n) {claim : F}
    (hne : claim ≠ honestClaim ([0, 1] : List F) (f * g))
    {ms : ℕ → (Fin n → F) → F → F} (hms : Causal ms) :
    ((Finset.univ.filter fun r : Fin n → F =>
        Checks k 2 claim ms r ∧ target claim ms r k = prefixSum (ipEval f g) r k).card : ℚ) /
        (Fintype.card F : ℚ) ^ n ≤ (k : ℚ) * 2 / Fintype.card F := by
  have hG : ∀ (j : Fin n) (x : Fin n → F), Deg 2 fun Y => ipEval f g (Function.update x j Y) :=
    eval_mul_lines_deg f g hf hg
  rw [honestClaim_mul_eq_cubeSum_ip] at hne
  convert sumcheck_reduction (ipEval f g) hG k hk hne hms

open Classical in
/-- **Full run (`k = n`), false claim.** For every causal prover, the fraction of challenge
vectors for which all `n` round checks pass and the final running claim equals `f(r) · g(r)` is
at most `2n / |F|`. -/
theorem innerProduct_partial_soundness_full {F : Type*} [Field F] [BEq F] [LawfulBEq F]
    [DecidableEq F] [Fintype F] {n : ℕ} (f g : CMvPolynomial n F)
    (hf : ∀ i : Fin n, f.degreeOf i ≤ 1) (hg : ∀ i : Fin n, g.degreeOf i ≤ 1) {claim : F}
    (hne : claim ≠ honestClaim ([0, 1] : List F) (f * g))
    {ms : ℕ → (Fin n → F) → F → F} (hms : Causal ms) :
    ((Finset.univ.filter fun r : Fin n → F =>
        Checks n 2 claim ms r ∧
          target claim ms r n = CMvPolynomial.eval r f * CMvPolynomial.eval r g).card : ℚ) /
        (Fintype.card F : ℚ) ^ n ≤ (n : ℚ) * 2 / Fintype.card F := by
  have h := innerProduct_partial_soundness f g hf hg n le_rfl hne hms
  simpa only [prefixSum_last, ipEval] using h

/-! ### Statements of the existing client -/

/-- `innerProduct_partial_honest` for an `InnerProductStatement` over the domain `[0, 1]` that is
`Valid`. -/
theorem innerProduct_partial_honest_stmt (I : InnerProductStatement 𝔽 n)
    (hdom : I.domain = [0, 1]) (hv : I.Valid)
    (hf : ∀ i : Fin n, I.f.degreeOf i ≤ 1) (hg : ∀ i : Fin n, I.g.degreeOf i ≤ 1)
    (k : ℕ) (hk : k ≤ n) (r : Fin n → 𝔽) :
    Checks k 2 I.claim (roundFn (ipEval I.f I.g)) r ∧
      target I.claim (roundFn (ipEval I.f I.g)) r k = prefixSum (ipEval I.f I.g) r k := by
  have hv' : I.claim = honestClaim ([0, 1] : List 𝔽) (I.f * I.g) := hdom ▸ hv
  rw [hv']
  exact innerProduct_partial_honest I.f I.g hf hg k hk r

open Classical in
/-- `innerProduct_partial_soundness` for an `InnerProductStatement` over the domain `[0, 1]` whose
claim is false (the same hypothesis shape as the client's `innerProduct_soundness`). -/
theorem innerProduct_partial_soundness_stmt {F : Type*} [Field F] [BEq F] [LawfulBEq F]
    [DecidableEq F] [Fintype F] {n : ℕ} (I : InnerProductStatement F n)
    (hdom : I.domain = [0, 1])
    (hne : I.claim ≠ honestClaim I.domain (I.f * I.g))
    (hf : ∀ i : Fin n, I.f.degreeOf i ≤ 1) (hg : ∀ i : Fin n, I.g.degreeOf i ≤ 1)
    (k : ℕ) (hk : k ≤ n)
    {ms : ℕ → (Fin n → F) → F → F} (hms : Causal ms) :
    ((Finset.univ.filter fun r : Fin n → F =>
        Checks k 2 I.claim ms r ∧
          target I.claim ms r k = prefixSum (ipEval I.f I.g) r k).card : ℚ) /
        (Fintype.card F : ℚ) ^ n ≤ (k : ℚ) * 2 / Fintype.card F := by
  rw [hdom] at hne
  exact innerProduct_partial_soundness I.f I.g hf hg k hk hne hms

end Reduction

end InnerProduct
