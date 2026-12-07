import IOPKnowledge.Contract
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card

namespace IOPContract

/-- An encoding of a relation `R'` on `(X', W')` into a relation `R` on `(X, W)`: a map on
instances, and witness maps in both directions that preserve the relations. -/
structure Encoding {X W X' W' : Type} (R : X → W → Prop) (R' : X' → W' → Prop) where
  /-- the instance of `R` that stands for an instance of `R'` -/
  stmt : X' → X
  /-- forward witness compiler, used by the honest prover -/
  encode : X' → W' → W
  /-- witness decoder, used after the extractor -/
  decode : X' → W → W'
  complete : ∀ x w, R' x w → R (stmt x) (encode x w)
  sound : ∀ x z, R (stmt x) z → R' x (decode x z)

end IOPContract

namespace IOPContract

namespace Encoding

variable {X W X' W' X'' W'' : Type} {R : X → W → Prop} {R' : X' → W' → Prop}
  {R'' : X'' → W'' → Prop}

/-- Encodings compose: `R''` into `R'` into `R`. -/
def comp (e : Encoding R R') (e' : Encoding R' R'') : Encoding R R'' where
  stmt x := e.stmt (e'.stmt x)
  encode x w := e.encode (e'.stmt x) (e'.encode x w)
  decode x z := e'.decode x (e.decode (e'.stmt x) z)
  complete x w h := e.complete _ _ (e'.complete x w h)
  sound x z h := e'.sound x _ (e.sound _ z h)

/-- An encoding preserves the existence of witnesses in both directions. -/
theorem exists_iff (e : Encoding R R') (x : X') : (∃ w, R' x w) ↔ ∃ z, R (e.stmt x) z :=
  ⟨fun ⟨w, h⟩ => ⟨e.encode x w, e.complete x w h⟩, fun ⟨z, h⟩ => ⟨e.decode x z, e.sound x z h⟩⟩

end Encoding

/-- **Relation-encoding contract.** `R'`, the relation of an encoded (padded, reindexed or
homogenised) instance, decides `R` on the decoded witness for EVERY witness `w'` of the encoded
instance (no honest-encoding assumption); the statement map is injective, so the original public
input is bound by the encoded one; `dec` inverts honest encoding. -/
structure BindingEncoding {S W S' W' : Type} (R : S → W → Prop) (R' : S' → W' → Prop) where
  stmt : S → S'
  enc : W → W'
  dec : W' → W
  stmt_inj : Function.Injective stmt
  dec_enc : ∀ w, dec (enc w) = w
  iff : ∀ x w', R' (stmt x) w' ↔ R x (dec w')

namespace BindingEncoding

variable {S W S' W' : Type} {R : S → W → Prop} {R' : S' → W' → Prop} (e : BindingEncoding R R')

/-- Honest direction. -/
theorem of_rel {x : S} {w : W} (h : R x w) : R' (e.stmt x) (e.enc w) :=
  (e.iff x _).2 (by rwa [e.dec_enc])

/-- Extraction direction: ANY witness of the encoded instance decodes to a witness of the original
one for the SAME public input. -/
theorem dec_rel {x : S} {w' : W'} (h : R' (e.stmt x) w') : R x (e.dec w') :=
  (e.iff x w').1 h

/-- A bound statement and total witness decoder instantiate the protocol pullback. -/
def toEncoding : Encoding R' R where
  stmt := e.stmt
  encode _ := e.enc
  decode _ := e.dec
  complete _ _ := e.of_rel
  sound _ _ := e.dec_rel

theorem exists_iff (x : S) : (∃ w, R x w) ↔ ∃ w', R' (e.stmt x) w' :=
  e.toEncoding.exists_iff x

end BindingEncoding

/-- A conditional probability does not decrease when the event is enlarged. -/
theorem condProb_mono {Ω : Type} [Fintype Ω] {event event' cond : Ω → Bool}
    (h : ∀ ω, event ω = true → event' ω = true) : condProb event cond ≤ condProb event' cond := by
  unfold condProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hω ⊢
  exact ⟨h ω hω.1, hω.2⟩

namespace IOP

variable {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ} {Rand : ℕ → Type}
  {X' W' : Type}

/-- The same protocol, run on the encoded instance and the encoded witness. -/
def pullback (π : IOP Stmt Wit Sym len Rand Coins) (stmt : X' → Stmt) (encode : X' → W' → Wit) :
    IOP X' W' Sym len Rand Coins where
  rounds := π.rounds
  prover x w := π.prover (stmt x) (encode x w)
  verifier x := π.verifier (stmt x)

variable (π : IOP Stmt Wit Sym len Rand Coins) {R : Stmt → Wit → Prop} {R' : X' → W' → Prop}

theorem Complete.pullback [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] (h : π.Complete R)
    (e : Encoding R R') : (π.pullback e.stmt e.encode).Complete R' :=
  fun x w hR => h (e.stmt x) (e.encode x w) (e.complete x w hR)

theorem QueryComplexity.pullback {q : ℕ → Stmt → ℕ} (h : π.QueryComplexity q)
    (stmt : X' → Stmt) (encode : X' → W' → Wit) :
    (π.pullback stmt encode).QueryComplexity fun j x => q j (stmt x) :=
  fun x ρ pf j => h (stmt x) ρ pf j

/-- The simulator for `x` runs the simulator for the encoded instance and relabels the instance. -/
theorem ZeroKnowledge.pullback [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] {ζ : Stmt → ℚ}
    (h : π.ZeroKnowledge R ζ) (e : Encoding R R') :
    (π.pullback e.stmt e.encode).ZeroKnowledge R' fun x => ζ (e.stmt x) := by
  obtain ⟨C, hC, hNE, S, hS⟩ := h
  refine ⟨C, hC, hNE, fun x c => (x, (S (e.stmt x) c).2.1, (S (e.stmt x) c).2.2), ?_⟩
  intro x w hR test
  exact hS (e.stmt x) (e.encode x w) (e.complete x w hR) fun v => test (x, v.2.1, v.2.2)

/-- The extractor for `x` runs the extractor for the encoded instance and decodes its output.
The state function is the one for the encoded instance. -/
theorem KnowledgeSound.pullback [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] [∀ x w, Decidable (R x w)]
    [∀ x w, Decidable (R' x w)] {κ : ℕ → Stmt → ℚ} (h : π.KnowledgeSound R κ)
    (e : Encoding R R') :
    (π.pullback e.stmt e.encode).KnowledgeSound R' fun i x => κ i (e.stmt x) := by
  obtain ⟨C, hC, hNE, E, st, hE⟩ := h
  refine ⟨C, hC, hNE, fun x pf c => e.decode x (E (e.stmt x) pf c),
    { afterVerifier := fun x i pf ρ => st.afterVerifier (e.stmt x) i pf ρ
      afterProver := fun x i pf ρ => st.afterProver (e.stmt x) i pf ρ
      empty := fun x pf ρ => st.empty (e.stmt x) pf ρ
      proverMoves := fun x i pf ρ hi h0 s => st.proverMoves (e.stmt x) i pf ρ hi h0 s
      full := fun x pf ρ h0 => st.full (e.stmt x) pf ρ h0 }, ?_⟩
  intro x n hn T _ _ Aux P₁ P₂
  refine le_trans (condProb_mono fun ω hω => ?_) (hE (e.stmt x) n hn T Aux P₁ P₂)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hω ⊢
  exact ⟨fun hR => hω.1 (e.sound x _ hR), hω.2⟩

/-- **Relation lifting.** If `π` fulfils the contract for `R`, and `R'` is encoded into `R`, then
the same protocol on encoded inputs fulfils the contract for `R'`, with every bound read at the
encoded instance. -/
theorem Fulfils.pullback [Fintype Coins] [Nonempty Coins] [∀ j, Fintype (Rand j)] [∀ j, Nonempty (Rand j)] [∀ x w, Decidable (R x w)]
    [∀ x w, Decidable (R' x w)] {κ : ℕ → Stmt → ℚ} {ζ : Stmt → ℚ} {q : ℕ → Stmt → ℕ}
    (h : π.Fulfils R κ ζ q) (e : Encoding R R') :
    (π.pullback e.stmt e.encode).Fulfils R' (fun i x => κ i (e.stmt x)) (fun x => ζ (e.stmt x))
      (fun j x => q j (e.stmt x)) where
  complete := Complete.pullback π h.complete e
  knowledgeSound := KnowledgeSound.pullback π h.knowledgeSound e
  zeroKnowledge := ZeroKnowledge.pullback π h.zeroKnowledge e
  queryComplexity := QueryComplexity.pullback π h.queryComplexity e.stmt e.encode

end IOP
end IOPContract
