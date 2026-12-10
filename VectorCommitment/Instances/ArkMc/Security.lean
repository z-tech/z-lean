import VectorCommitment.Instances.ArkMc.BasedContract
import VectorCommitment.Instances.ArkMc.Encoding
import VectorCommitment.Instances.ArkMc.Placement

/-! # The book's security statements for ark-mc

The random-oracle instantiation and the games (extraction, equivocation) used
by the book's security statements, with the deterministic honest-binding core.
The random-oracle bounds are proved in `BindingRom.lean`, `Extract.lean`,
`Privacy.lean` and `Equivocation.lean`; notes below say where each one is.

The random-oracle instantiation: digests are `κ`-bit strings, the oracle is
`byteOracle κ` (one query per hashed byte string), and children are written
into the hashed bytes by an injective fixed-width encoding, as in
`Encoding.lean`.
-/
namespace ArkMc

open VCContract VectorCommitment
open scoped ENNReal

/-! ## Binding of an honest commitment (deterministic core) -/

/-- **Binding of an honest commitment** (book, Lemma "binding of an honest
commitment"), deterministic form: an accepted opening of an honestly computed
commitment either claims the message's values or determines a collision of a
level hasher. -/
theorem honest_binding {α : Type} [DecidableEq α] (c : Config α) (msg : List α)
    {qs : List Nat} {vs : List α} {pf : List (List α)}
    (h : verify c (commit c msg).1 msg.length qs vs pf = true) :
    vs = values msg qs ∨ ∃ L ∈ c.levels, Collides c msg.length L := by
  by_cases he : vs = values msg qs
  · exact Or.inl he
  right
  have h' := h
  simp only [verify, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h'
  obtain ⟨⟨⟨⟨⟨hv, hne⟩, hs⟩, hr⟩, hl⟩, _⟩ := h'
  have hhon := complete c msg qs hv hne hs hr
  have hvl := values_length msg qs hr
  -- a position where the claimed and the honest values differ
  obtain ⟨k, hk, hdiff⟩ : ∃ k, ∃ hk : k < qs.length,
      vs[k]'(by omega) ≠ (values msg qs)[k]'(by omega) := by
    by_contra hall
    apply he
    apply List.ext_getElem (by omega)
    intro k h1 h2
    by_contra hne'
    exact hall ⟨k, by omega, hne'⟩
  exact colliding_paths c _ msg.length h hhon (i := qs[k])
    (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩)
    (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩) hdiff

/-! ## The random-oracle instantiation -/

variable {κ : Nat}

abbrev Digest (κ : Nat) := List.Vector Bool κ

/-- A level hashing `separator ‖ children ‖ zero padding` with the oracle `H`. -/
def romLevel (enc : Digest κ → List UInt8) (w : Nat) (H : List UInt8 → Digest κ) (a : Nat) :
    Level (Digest κ) :=
  ⟨a, fun s cs => H (s.bytes ++ (cs.map enc).flatten ++ List.replicate ((a - cs.length) * w) 0)⟩

/-- A configuration whose every level hashes with the oracle. -/
structure RomConfig (κ : Nat) where
  pid : Id
  sid : Id
  arities : List Nat
  capWidth : Nat
  carry : Nat → List Bool
  enc : Digest κ → List UInt8
  width : Nat
  enc_length : ∀ x, (enc x).length = width
  enc_injective : Function.Injective enc

def RomConfig.at (r : RomConfig κ) (H : List UInt8 → Digest κ) : Config (Digest κ) :=
  ⟨r.pid, r.sid, r.arities.map (romLevel r.enc r.width H), r.capWidth, r.carry⟩

/-! The random-oracle binding bound is proved in `BindingRom.lean` as
`binding_rom_canonical`, for the canonical verifier (`RomVerify.lean`: each level
hash is one oracle query of exactly the hashed bytes). A general faithful
verifier fixes its verdict under every oracle but not which points it queries,
and the proof reads the hashed inputs from the query log; whether the bound
holds for every faithful verifier is open. -/

/-! ## Extractability -/

section Extraction

variable {V : Type} [VectorCommitment V]

/-- The straightline extraction game (book, §"Extraction for one commitment").
The adversary commits; the extractor `E` reads the commitment-time query log
and the commitment and outputs a message; the adversary then opens, in the
same oracle. The adversary wins if the opening is accepted and contradicts the
extracted message at an opened position. -/
noncomputable def extractionGame {I : Instance V} {σ : OracleSpec} (vm : VerifierModel I σ)
    {S : Type} (commitPhase : AdaptiveComp σ (Commitment V × S))
    (openPhase : S → AdaptiveComp σ (Claim I))
    (E : QueryLog σ → Commitment V → Message I) : PMF Bool := by
  classical
  exact (commitPhase.run QueryLog.empty).bind fun p =>
    ((openPhase p.1.2 >>= fun claim => vm.verify p.1.1 claim >>= fun ok =>
        pure (ok && decide (∃ ix ∈ claim.qs.val.zip claim.answers.toList,
          ix.2 ≠ (E p.2 p.1.1).get ix.1))).run p.2).map Prod.fst

/-- Straightline extractability with error `ε` against experiments of at most
`q` distinct oracle inputs. -/
def Extractable {I : Instance V} {σ : OracleSpec} (vm : VerifierModel I σ) (q : Nat) (ε : ℝ≥0∞) :
    Prop :=
  ∃ E : QueryLog σ → Commitment V → Message I,
    ∀ (S : Type) (commitPhase : AdaptiveComp σ (Commitment V × S)) (openPhase : S → AdaptiveComp σ (Claim I)),
      VectorCommitment.Probability.AdaptiveComp.QueryBudget
        (commitPhase >>= fun p => openPhase p.2 >>= fun claim => vm.verify p.1 claim) q →
      extractionGame vm commitPhase openPhase E true ≤ ε

end Extraction

/-- The largest arity. -/
def RomConfig.maxArity (r : RomConfig κ) : Nat := r.arities.foldr max 0

/-! Extractability is proved in `Extract.lean` (`extractable_rom_canonical`,
with this bound, and `extractable_rom_canonical_tight`), for the canonical
verifier, for the reason given for binding above. -/

theorem bind_assoc' {σ : OracleSpec} {α β γ : Type} (c : AdaptiveComp σ α)
    (f : α → AdaptiveComp σ β) (g : β → AdaptiveComp σ γ) :
    (c.bind f).bind g = c.bind (fun x => (f x).bind g) := by
  induction c with
  | ret a => rfl
  | call d k ih => simp only [AdaptiveComp.bind, ih]

/-- **Multi-extractability** (book, Lemmas "MT is multi-extractable" and
"… across configurations"), for two instances (the inductive step of the
general case): an adversary that commits to both and then opens each has
total extraction error at most the sum. The book's proof is a union bound over
the single-commitment statements, and so is this one; the single statements
already allow the adversary to work on other commitments in the same oracle.
Distinct `(pid, sid)` are what make the single statements hold for a shared
log (`Sep.bytes_inj`: disjoint query domains); here they enter only through
`h₁` and `h₂`. -/
theorem multi_extractable_rom (r₁ r₂ : RomConfig κ) (n₁ n₂ : Nat) {H₀ : List UInt8 → Digest κ}
    (vm₁ : VerifierModel (instanceFor (r₁.at H₀) n₁) (VectorCommitment.Probability.byteOracle κ))
    (vm₂ : VerifierModel (instanceFor (r₂.at H₀) n₂) (VectorCommitment.Probability.byteOracle κ))
    (q : Nat) (ε₁ ε₂ : ℝ≥0∞) (h₁ : Extractable vm₁ q ε₁) (h₂ : Extractable vm₂ q ε₂) :
    ∃ E₁ E₂, ∀ (S : Type) (commitPhase : AdaptiveComp (VectorCommitment.Probability.byteOracle κ) ((List (Digest κ) × List (Digest κ)) × S))
      (openPhase₁ : S → AdaptiveComp (VectorCommitment.Probability.byteOracle κ) (Claim (instanceFor (r₁.at H₀) n₁)))
      (openPhase₂ : S → AdaptiveComp (VectorCommitment.Probability.byteOracle κ) (Claim (instanceFor (r₂.at H₀) n₂))),
      VectorCommitment.Probability.AdaptiveComp.QueryBudget
        (commitPhase >>= fun p => openPhase₁ p.2 >>= fun cl => vm₁.verify p.1.1 cl) q →
      VectorCommitment.Probability.AdaptiveComp.QueryBudget
        (commitPhase >>= fun p => openPhase₂ p.2 >>= fun cl => vm₂.verify p.1.2 cl) q →
      extractionGame vm₁ (commitPhase.bind fun p => .ret (p.1.1, p.2)) openPhase₁ E₁ true +
        extractionGame vm₂ (commitPhase.bind fun p => .ret (p.1.2, p.2)) openPhase₂ E₂ true ≤ ε₁ + ε₂ := by
  obtain ⟨E₁, hE₁⟩ := h₁
  obtain ⟨E₂, hE₂⟩ := h₂
  refine ⟨E₁, E₂, fun S cp o₁ o₂ b₁ b₂ => add_le_add (hE₁ S _ o₁ ?_) (hE₂ S _ o₂ ?_)⟩
  · change VectorCommitment.Probability.AdaptiveComp.QueryBudget
      ((cp.bind fun p => .ret (p.1.1, p.2)).bind fun p => (o₁ p.2).bind fun cl => vm₁.verify p.1 cl) q
    rw [bind_assoc']
    exact b₁
  · change VectorCommitment.Probability.AdaptiveComp.QueryBudget
      ((cp.bind fun p => .ret (p.1.2, p.2)).bind fun p => (o₂ p.2).bind fun cl => vm₂.verify p.1 cl) q
    rw [bind_assoc']
    exact b₂

/-! ## Hiding (based construction) -/

/-- Salted leaves of the random-oracle instantiation: `separator ‖ salt ‖ symbol`. -/
def romLeaf {m s : Nat} (H : List UInt8 → Digest κ) (saltBytes : List.Vector Bool s → List UInt8) :
    LeafHash (Digest κ) (Vector UInt8 m) (List.Vector Bool s) :=
  fun sep x r => H (sep.bytes ++ saltBytes r ++ x.toList)

/-- The number of internal vertices of the shape for `n` symbols. -/
def Config.vertexCount {α : Type} (c : Config α) (n : Nat) : Nat :=
  ((c.plan (c.carry n)).foldl (fun (acc : Nat × Nat) e =>
    (nextWidth e.2.1.arity e.2.2 acc.1,
      (split e.2.1.arity e.2.2 (List.replicate acc.1 ())).1.length + acc.2)) (n, 0)).2

/-! Hiding of the cap and the opening is proved in `Privacy.lean` as
`privacy_rom'`. The statement without its hypotheses `hcoins` (the prover's
coins do not depend on the oracle) and `hfit` (`n < 2^64`, fewer than `2^16`
levels, so separators do not wrap) is false; see that file. -/

/-! ## Equivocation (based construction) -/

section Equivocation

variable {W : Type} [HidingVectorCommitment W]

/-- Equivocation (book, §"Equivocation"): a two-stage simulator, possibly
inefficient, first produces a commitment with no knowledge of the message and
later an opening to any values at any batch; for every message and batch, the
joint view is `ε`-close to an honest commitment and opening for observers of
at most `q` oracle calls. -/
def Equivocation {I : Instance W} {σ : OracleSpec} {vm : VerifierModel I σ}
    (pm : ProverModel I vm) (q : Nat) (ε : ℝ≥0∞) : Prop :=
  ∃ (S : Type) (simCommit : PMF (AdaptiveComp σ (Commitment W × S)))
    (simOpen : S → Batch I.length → List (Alphabet W) → AdaptiveComp σ (Proof W)),
    ∀ (msg : Message I) (qs : Batch I.length) (observe : View W → AdaptiveComp σ Bool),
      (∀ v, Within q (observe v)) →
      let real := pm.honestCoins.bind fun c =>
        AdaptiveComp.simulateQ ((pm.honest msg c qs).bind observe)
      let ideal := simCommit.bind fun prog => AdaptiveComp.simulateQ
        ((prog.bind fun p => (simOpen p.2 qs (VCContract.values msg qs)).bind fun pf =>
          AdaptiveComp.ret (p.1, pf)).bind observe)
      real true ≤ ideal true + ε ∧ ideal true ≤ real true + ε

end Equivocation

/-! Equivocation as defined above (a simulator that cannot program the oracle)
is false for the based construction: `Equiv.equivocation_rom_false` in
`Equivocation.lean`. The book's proof programs the oracle; the programmable form
`ProgEquivocation` is proved there with the book's error
(`equivocation_prom_tight`) and with `n·q/2^s` alone (`Equiv.progEquivocation_tight`). -/

end ArkMc
