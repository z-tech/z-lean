import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The IOP contract

What any zero-knowledge interactive oracle proof (IOP) for a relation `R` must satisfy.
This file is the specification. It says nothing about how a protocol works inside:
an implementation (Zook is one) supplies an `IOP` and a proof of `Fulfils`.

The definitions are those of Chiesa–Yogev, *Building Cryptographic Proofs from Hash Functions*
(snargsbook.org), with the book's notation and numbering. Rounds are numbered `1, …, k`.

| here | book |
|---|---|
| `IOP`, `Query` | public-coin IOP, §23.1, Def. 23.1.3 |
| `Complete` | perfect completeness, Def. 23.1.1 |
| `View`, `ZeroKnowledge` | Defs. 23.1.7, 23.1.8 |
| `StateFunction` | Def. 31.1.1 |
| `KnowledgeSound` | round-by-round knowledge soundness, Def. 31.1.6 |
| `QueryComplexity` | efficiency measures, §23.1 |

A probabilistic algorithm is a function with an extra argument drawn uniformly from a finite type
(its random bits). Everything here is computable; probabilities are exact rationals.

Randomness spaces used by the security predicates are finite AND nonempty.
In particular an extractor/simulator cannot use Empty as its coin space.
Conditional probability for a zero-probability conditioning event remains zero.

Where this file cannot follow the book:

* Running time is not expressible. The book asks for a polynomial-time extractor and a
  polynomial-time simulator; here they are arbitrary functions.
* The relation `R` must be decidable, so that events mentioning it can be counted.
-/

namespace IOPContract

/-- `Pr[event]` when `ω` is drawn uniformly from a finite type. -/
def prob {Ω : Type} [Fintype Ω] (event : Ω → Bool) : ℚ :=
  ((Finset.univ.filter fun ω => event ω).card : ℚ) / Fintype.card Ω

/-- `Pr[event | cond]` when `ω` is drawn uniformly from a finite type. -/
def condProb {Ω : Type} [Fintype Ω] (event cond : Ω → Bool) : ℚ :=
  ((Finset.univ.filter fun ω => event ω && cond ω).card : ℚ) /
    (Finset.univ.filter fun ω => cond ω).card

/-! ## Sequences `(aⱼ)_{j ∈ [i]}` -/

/-- `(a₁, …, aᵢ)` with `aⱼ : α j`. -/
abbrev Seq (α : ℕ → Type) (i : ℕ) : Type := (j : Fin i) → α (j.val + 1)

namespace Seq

variable {α : ℕ → Type} {i n : ℕ}

/-- `(a₁, …, aᵢ)` from `(a₁, …, aₙ)`, for `i ≤ n`. -/
def take (s : Seq α n) (i : ℕ) (h : i ≤ n) : Seq α i :=
  fun j => s ⟨j.val, lt_of_lt_of_le j.isLt h⟩

/-- `(a₁, …, aᵢ, a)`. -/
def snoc (s : Seq α i) (a : α (i + 1)) : Seq α (i + 1) :=
  Fin.snoc (α := fun j : Fin (i + 1) => α (j.val + 1)) s a

/-- `(a₁, …, aₙ)` from `(a₁, …, aᵢ)` and `(aᵢ₊₁, …, aₙ)`. -/
def glue (s : Seq α i) (rest : (j : Fin n) → i ≤ j.val → α (j.val + 1)) : Seq α n :=
  fun j => if h : j.val < i then s ⟨j.val, h⟩ else rest j (Nat.le_of_not_lt h)

end Seq

/-! ## 1. The interface (book §23.1) -/

/-- A proof string `Πⱼ ∈ Σⱼ^{lⱼ}`. -/
abbrev ProofString (Sym : ℕ → Type) (len : ℕ → ℕ) (j : ℕ) : Type := Fin (len j) → Sym j

/-- The verifier's query phase: query one location of one proof string, look at the answer, decide
what to do next, and eventually output the decision bit. -/
inductive Query (Sym : ℕ → Type) (len : ℕ → ℕ) (k : ℕ) where
  | done (bit : Bool)
  | read (j : Fin k) (pos : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k)

/-- Queries and answers `(Qⱼ ⊆ [lⱼ])_{j ∈ [k]}`, `(aⱼ ∈ Σⱼ^{Qⱼ})_{j ∈ [k]}`: for each proof string, the
answer at each queried location and `none` elsewhere. -/
abbrev QueryAnswers (Sym : ℕ → Type) (len : ℕ → ℕ) (k : ℕ) : Type :=
  (j : Fin k) → Fin (len (j.val + 1)) → Option (Sym (j.val + 1))

/-- Run a query phase with query access to `(Πⱼ)_{j ∈ [k]}`: the decision bit, and the queries
with their answers. -/
def Query.run {Sym : ℕ → Type} {len : ℕ → ℕ} {k : ℕ} (pf : Seq (ProofString Sym len) k) :
    Query Sym len k → Bool × QueryAnswers Sym len k
  | .done b => (b, fun _ _ => none)
  | .read j p next =>
    let r := (next (pf j p)).run pf
    (r.1, Function.update r.2 j (Function.update (r.2 j) p (some (pf j p))))

/-- A public-coin IOP `(P, V)` (§23.1, Def. 23.1.3).

* `Stmt`, `Wit`: instances `x` and witnesses `w`.
* `Sym j`, `len j`: the alphabet `Σⱼ` and proof length `lⱼ` of round `j`.
* `Rand j`: the randomness set `Rⱼ`. The verifier's message `ρⱼ` is a random element of `Rⱼ`, and the
  verifier has no other randomness.
* `Coins`: the random bits of the (probabilistic) honest prover.

In each round `j ∈ [k]` the prover sends a proof string `Πⱼ` and then the verifier sends `ρⱼ`. After
the interaction the verifier queries the proof strings and outputs a decision bit, a function only
of the instance, the verifier randomness, and the answers to its queries. -/
structure IOP (Stmt Wit : Type) (Sym : ℕ → Type) (len : ℕ → ℕ) (Rand : ℕ → Type)
    (Coins : Type) where
  /-- round complexity `k` -/
  rounds : ℕ
  /-- `P`: the proof string `Πᵢ₊₁`, given `(ρ₁, …, ρᵢ)` -/
  prover : Stmt → Wit → Coins → (i : ℕ) → Seq Rand i → ProofString Sym len (i + 1)
  /-- `V`: the query phase, given `x` and `(ρⱼ)_{j ∈ [k]}` -/
  verifier : Stmt → Seq Rand rounds → Query Sym len rounds

/-- The verifier's view `(x, (ρⱼ)_{j ∈ [k]}, (Qⱼ)_{j ∈ [k]}, (aⱼ)_{j ∈ [k]})` (Def. 23.1.7). -/
abbrev View (Stmt : Type) (Sym : ℕ → Type) (len : ℕ → ℕ) (Rand : ℕ → Type) (k : ℕ) : Type :=
  Stmt × Seq Rand k × QueryAnswers Sym len k

namespace IOP

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
  (π : IOP Stmt Wit Sym len Rand Coins)

/-- The decision bit `V^{(Πⱼ)}(x, (ρⱼ))`. -/
def decision (x : Stmt) (pf : Seq (ProofString Sym len) π.rounds) (ρ : Seq Rand π.rounds) : Bool :=
  ((π.verifier x ρ).run pf).1

/-- The proof strings `(Πⱼ)_{j ∈ [k]}` sent by `P(x, w)` with random bits `c` against `(ρⱼ)`. -/
def honest (x : Stmt) (w : Wit) (c : Coins) (ρ : Seq Rand π.rounds) :
    Seq (ProofString Sym len) π.rounds :=
  fun j => π.prover x w c j.val (ρ.take j.val (le_of_lt j.isLt))

/-- `View(P, V, x, w)` for prover random bits `c` and verifier randomness `ρ` (Def. 23.1.7). -/
def view (x : Stmt) (w : Wit) (c : Coins) (ρ : Seq Rand π.rounds) :
    View Stmt Sym len Rand π.rounds :=
  (x, ρ, ((π.verifier x ρ).run (π.honest x w c ρ)).2)

/-! ## 2. Completeness -/

/-- **Perfect completeness (Def. 23.1.1).** For every `(x, w) ∈ R`,
`Pr[⟨P(x, w), V(x)⟩ = 1] = 1`. -/
def Complete [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] (R : Stmt → Wit → Prop) : Prop :=
  ∀ x w, R x w →
    prob (fun cρ : Coins × Seq Rand π.rounds => π.decision x (π.honest x w cρ.1 cρ.2) cρ.2) = 1

/-! ## 3. Knowledge soundness -/

/-- **State function (Def. 31.1.1).** `RBRState` takes an instance and a transcript and outputs
a bit. A transcript is either `(Π₁, ρ₁, …, Πᵢ, ρᵢ)` (`afterVerifier`) or
`(Π₁, ρ₁, …, Πᵢ, ρᵢ, Πᵢ₊₁)` (`afterProver`). -/
structure StateFunction where
  afterVerifier : Stmt → (i : ℕ) → Seq (ProofString Sym len) i → Seq Rand i → Bool
  afterProver : Stmt → (i : ℕ) → Seq (ProofString Sym len) (i + 1) → Seq Rand i → Bool
  /-- Empty transcript: `RBRState(x, ∅) = 0`. -/
  empty : ∀ x pf ρ, afterVerifier x 0 pf ρ = false
  /-- Prover moves: if `RBRState(x, trc) = 0` for `i < k` rounds then, for every `Πᵢ₊₁`,
  `RBRState(x, trc‖Πᵢ₊₁) = 0`. -/
  proverMoves : ∀ x i pf ρ, i < π.rounds → afterVerifier x i pf ρ = false →
    ∀ s, afterProver x i (pf.snoc s) ρ = false
  /-- Full transcript: if `RBRState(x, trc) = 0` then the verifier's decision bit is 0. -/
  full : ∀ x pf ρ, afterVerifier x π.rounds pf ρ = false → π.decision x pf ρ = false

/-- **Round-by-round knowledge soundness with errors `(κᵢ)_{i ∈ [k]}` (Def. 31.1.6).**

There exist an extractor `E` (with random bits `C`) and a state function such that for every
instance `x`, round `i = n + 1 ∈ [k]` and malicious prover `P̃` (with random bits `T`):

* `P̃` outputs `((Πⱼ)_{j ∈ [i]}, (ρⱼ)_{j ∈ [i-1]}, aux)`;
* `ρᵢ ← Rᵢ`;
* `P̃(aux, ρᵢ)` outputs `(Πⱼ)_{j ∈ {i+1, …, k}}`;
* `w ← E(x, (Πⱼ)_{j ∈ [k]})`;

and then

`Pr[(x, w) ∉ R ∧ RBRState(x, (Π₁, ρ₁, …, Πᵢ, ρᵢ)) = 1 | RBRState(x, (Π₁, ρ₁, …, Πᵢ)) = 0] ≤ κᵢ(x)`. -/
def KnowledgeSound [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (κ : ℕ → Stmt → ℚ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C)
    (E : Stmt → Seq (ProofString Sym len) π.rounds → C → Wit)
    (RBRState : StateFunction π),
    ∀ (x : Stmt) (n : ℕ), n < π.rounds →
    ∀ (T : Type) [Fintype T] [Nonempty T] (Aux : Type)
      (P₁ : T → Seq (ProofString Sym len) (n + 1) × Seq Rand n × Aux)
      (P₂ : Aux → Rand (n + 1) → (j : Fin π.rounds) → n + 1 ≤ j.val →
        ProofString Sym len (j.val + 1)),
      condProb (Ω := T × Rand (n + 1) × C)
        (fun ω =>
          !decide (R x (E x ((P₁ ω.1).1.glue (P₂ (P₁ ω.1).2.2 ω.2.1)) ω.2.2)) &&
            RBRState.afterVerifier x (n + 1) (P₁ ω.1).1 ((P₁ ω.1).2.1.snoc ω.2.1))
        (fun ω => !RBRState.afterProver x n (P₁ ω.1).1 (P₁ ω.1).2.1)
        ≤ κ (n + 1) x

/-! ## 4. Zero-knowledge -/

/-- **Honest-verifier zero-knowledge with error `ζ` (Def. 23.1.8).**

There exists a probabilistic simulator `S` (with random bits `C`) such that for every
`(x, w) ∈ R` the random variables `View(P, V, x, w)` and `S(x)` are `ζ(x)`-close in statistical
distance: for every test, the probabilities of passing it differ by at most `ζ(x)`. -/
def ZeroKnowledge [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] (R : Stmt → Wit → Prop)
    (ζ : Stmt → ℚ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C) (S : Stmt → C → View Stmt Sym len Rand π.rounds),
    ∀ x w, R x w → ∀ test : View Stmt Sym len Rand π.rounds → Bool,
      |prob (fun cρ : Coins × Seq Rand π.rounds => test (π.view x w cρ.1 cρ.2)) -
        prob (fun c : C => test (S x c))| ≤ ζ x

/-! ## 5. Efficiency (§23.1) -/

/-- **Query complexities `(qⱼ)_{j ∈ [k]}`.** The verifier reads at most `qⱼ(x)` locations of the
proof string `Πⱼ`. (Round complexity, alphabets, proof lengths and randomness sets are `rounds`,
`Sym`, `len`, `Rand`.) -/
def QueryComplexity (q : ℕ → Stmt → ℕ) : Prop :=
  ∀ x (ρ : Seq Rand π.rounds) (pf : Seq (ProofString Sym len) π.rounds) (j : Fin π.rounds),
    (Finset.univ.filter fun p => (((π.verifier x ρ).run pf).2 j p).isSome).card ≤ q (j.val + 1) x

/-! ## The contract -/

/-- **The contract.** `π` is a public-coin IOP for `R` with perfect completeness, round-by-round
knowledge soundness errors `κ`, honest-verifier zero-knowledge error `ζ`, and query
complexities `q`. -/
structure Fulfils [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)]
    (R : Stmt → Wit → Prop) [∀ x w, Decidable (R x w)]
    (κ : ℕ → Stmt → ℚ) (ζ : Stmt → ℚ) (q : ℕ → Stmt → ℕ) : Prop where
  complete : π.Complete R
  knowledgeSound : π.KnowledgeSound R κ
  zeroKnowledge : π.ZeroKnowledge R ζ
  queryComplexity : π.QueryComplexity q

end IOP
end IOPContract
