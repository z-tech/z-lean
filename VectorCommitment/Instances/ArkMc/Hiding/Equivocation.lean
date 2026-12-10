import VectorCommitment.Instances.ArkMc.Counterexamples.EquivocationCounter

/-! # Equivocation of the based construction

The counterexample `equivocation_rom_false` is in `EquivocationCounter.lean`.

## The corrected statement: programmable random oracle

`ProgEquivocation` gives the simulator, at opening time, a query log that the
observer's oracle answers from (`simulateQFrom`), with fresh answers
elsewhere. The equivocator works as follows (`simCommit`, `simOpen₂`):

* Commit: sample honest coins and a table on a finite set covering every
  honest run and every leaf input (`eqDset`). Commit honestly to an all-zero
  dummy message.
* Open at `qs` with values `vs`: let `msg'` be the dummy updated at `qs` with
  `vs`. Rename the table by the involution `sig` that exchanges the leaf
  inputs of the dummy with those of `msg'` (same salts). Output the honest
  opening of `msg'` and the renamed table, with every leaf input of an
  unopened position (`unopPts`) erased from it.

Renaming fixes every internal-vertex input (`leafPt_ne_internal`, which needs
`depth < 2^16`). It moves leaf inputs of distinct positions apart
(`leafPt_index`, which needs `n < 2^64`). It also preserves the uniform table
(`presample_rename_inv`). So the cap is unchanged (`view_relabel`), and the
ideal world is a pre-sampled table run on `msg'` (`ideal_eq_table`). The
hypotheses are those of `privacy_rom'`:

* `hcoins`: the coins are the salts under every oracle. Without it,
  `coinsAt` may depend on the oracle and the salts need not be uniform.
* `hfit`: the separators fit their byte widths.

**The error** (`progEquivocation_tight`). After a second relabelling
(`ideal_tau`), the ideal world is the honest world of `msg` with the unopened
leaf entries erased. The real world keeps only the entries its honest run
reads (`hidPts`), so the two worlds agree until the observer queries `hidPts`
(`LazyOracle.untilBad_bind`); lazy and eager sampling agree (`eager`). A third
relabelling moves the unopened salts to `fixed` (`hit_rho`), so the view no
longer depends on them, and `LazyOracle.hit_guess_salted` bounds that event by
`q·(#unopened)/2^s ≤ n·q/2^s`. `equivocation_prom_tight` states the book's
bound `n·q/2^s + V·q/2^κ`, with no privacy hypothesis.
-/

namespace ArkMc

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

end ArkMc

namespace ArkMc.Equiv

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

/-! ## The programmable equivocator for the based construction -/

section Equivocator

variable {κ m s : Nat} {rc : RomConfig κ} {n : Nat} {sb : List.Vector Bool s → List UInt8}
  {fixed : List.Vector Bool s} {H₀ : List UInt8 → Digest κ}
  {vm : VerifierModel (basedInstance (BK (m := m) rc n sb fixed H₀)) (byteOracle κ)}

set_option hygiene false in
local notation "BI" => basedInstance (BK (m := m) rc n sb fixed H₀)

set_option hygiene false in
local notation "Coins" => HidingVectorCommitment.Randomness (basedInstance (BK (m := m) rc n sb fixed H₀)).ck

variable (pm : ProverModel BI vm)

omit pm in
@[instance_reducible] noncomputable def fintypeSym : Fintype (Vector UInt8 m) :=
  @Fintype.ofFinite _ (@finite_vector UInt8 finite_uint8 m)

omit pm in
@[instance_reducible] noncomputable def fintypeMsg : Fintype (Message BI) :=
  @Fintype.ofFinite _ (@finite_vector (Vector UInt8 m) (@Finite.of_fintype _ fintypeSym) n)

omit pm in
@[instance_reducible] noncomputable def fintypeCoins : Fintype Coins :=
  @Fintype.ofFinite _ (finite_vector (List.Vector Bool s) n)

@[instance_reducible] noncomputable def fintypeBatch (k : Nat) : Fintype (Batch k) := @Fintype.ofFinite _ (finite_batch k)

attribute [local instance] fintypeSym fintypeMsg fintypeCoins fintypeBatch

/-- The points the equivocator pre-samples: every point any honest run could
query, and every leaf input. -/
noncomputable def eqDset : Finset (List UInt8) :=
  (Finset.univ.biUnion fun t : Message BI × Coins × Batch n =>
      (points (pm.honest t.1 t.2.1 t.2.2) : Finset (List UInt8))) ∪
    Finset.univ.image fun t : Fin n × List.Vector Bool s × Vector UInt8 m =>
      leafPt rc n sb t.1 t.2.1 t.2.2

theorem mem_eqDset_points (msg : Message BI) (c : Coins) (qs : Batch n) (x : List UInt8)
    (hx : x ∈ points (pm.honest msg c qs)) : x ∈ eqDset pm := by
  unfold eqDset
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(msg, c, qs), Finset.mem_univ _, hx⟩)

omit pm in
theorem mem_eqDset_leaf (pm : ProverModel BI vm) (i : Nat) (hi : i < n) (r : List.Vector Bool s)
    (x : Vector UInt8 m) : leafPt rc n sb i r x ∈ eqDset pm := by
  unfold eqDset
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(⟨i, hi⟩, r, x), Finset.mem_univ _, rfl⟩)

/-- The all-zero symbol. -/
def zeroSym : Vector UInt8 m := Vector.replicate m 0

omit pm in
/-- The dummy message the equivocator commits to. -/
def msgStar : Message BI := (Vector.replicate n zeroSym : Vector (Vector UInt8 m) n)

omit pm in
/-- The dummy message with the opened positions set to the opened values. -/
def update (qs : Batch n) (vals : List (Vector UInt8 m)) : Message BI :=
  (Vector.ofFn fun i : Fin n => ((qs.val.zip vals).lookup i).getD zeroSym : Vector (Vector UInt8 m) n)

theorem lookup_zip_map {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) :
    ∀ (l : List α) (i : α), i ∈ l → (l.zip (l.map f)).lookup i = some (f i)
  | [], _, h => by simp at h
  | j :: l, i, h => by
    by_cases e : i = j
    · subst e; simp
    · have : i ∈ l := by simpa [e] using h
      have hb : (i == j) = false := by simp [e]
      simp only [List.map_cons, List.zip_cons_cons, List.lookup, hb, lookup_zip_map f l i this]

omit pm in
/-- The leaf inputs of the updated message (to be relabelled). -/
def ptA (c : Coins) (qs : Batch n) (vals : List (Vector UInt8 m)) (i : Nat) : List UInt8 :=
  leafPt rc n sb i (c.toList.getD i fixed)
    ((update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs vals).toList.getD i zeroSym)

omit pm in
/-- The leaf inputs of the dummy message. -/
def ptB (c : Coins) (i : Nat) : List UInt8 :=
  leafPt rc n sb i (c.toList.getD i fixed)
    ((msgStar (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m)).toList.getD i zeroSym)

omit pm in
theorem ptAB_inj (hn : n < 256 ^ 8) (c : Coins) (qs : Batch n) (vals : List (Vector UInt8 m)) :
    ∀ i j, i < n → j < n → (ptA c qs vals i = ptA c qs vals j ∨ ptB c i = ptB c j ∨
      ptA c qs vals i = ptB c j) → i = j := by
  rintro i j hi hj (h | h | h) <;> exact leafPt_index rc n sb h (by omega) (by omega)

omit pm in
/-- The relabelling: exchange the leaf inputs of the dummy and the updated message. -/
noncomputable def sig (hn : n < 256 ^ 8) (c : Coins) (qs : Batch n) (vals : List (Vector UInt8 m)) :
    _root_.Equiv.Perm (List UInt8) :=
  Function.Involutive.toPerm _ (swapFn_invol (ptAB_inj (rc := rc) (sb := sb) (fixed := fixed)
    (H₀ := H₀) hn c qs vals))

/-- The empty batch. -/
def qsE : Batch n := ⟨[], List.Pairwise.nil⟩

/-- Commitment stage: commit honestly to the dummy message under a pre-sampled table. -/
noncomputable def simCommit : PMF (List (Digest κ) × (Coins × QueryLog (byteOracle κ))) :=
  pm.honestCoins.bind fun c => (presample (eqDset pm).toList []).map fun T =>
    ((evalAt (tableFn T) (pm.honest msgStar c qsE)).1, (c, T))

/-- Opening stage, with a post-processing `post` of the handed-out log:
relabel the opened leaves and open the updated message. -/
noncomputable def simOpenP (post : Batch n → QueryLog (byteOracle κ) → QueryLog (byteOracle κ))
    (hn : n < 256 ^ 8) (st : Coins × QueryLog (byteOracle κ)) (qs : Batch n)
    (vals : List (Vector UInt8 m)) :
    PMF ((List (List.Vector Bool s) × List (List (Digest κ))) × QueryLog (byteOracle κ)) :=
  PMF.pure ((evalAt (tableFn (rename (sig hn st.1 qs vals) st.2))
      (pm.honest (update qs vals) st.1 qs)).2, post qs (rename (sig hn st.1 qs vals) st.2))

theorem tableFn_rename (τ : _root_.Equiv.Perm (List UInt8)) (hτ : τ.symm = τ)
    (T : QueryLog (byteOracle κ)) : tableFn (rename τ T) = tableFn T ∘ τ := by
  funext x
  simp only [tableFn, Function.comp]
  erw [lookup_rename (σ := byteOracle κ) τ T x, hτ]
  rfl

theorem cap_indep (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList) (H : (byteOracle κ).Domain → (byteOracle κ).Range)
    (msg : Message BI) (c : Coins) (qs qs' : Batch n) :
    (evalAt H (pm.honest msg c qs)).1 = (evalAt H (pm.honest msg c qs')).1 := by
  erw [view_eq pm hck hcoins H msg c qs, view_eq pm hck hcoins H msg c qs']

/-- **The ideal world as a pre-sampled table**, for any lookup-respecting
post-processing of the handed-out log. -/
theorem ideal_eq_table (post : Batch n → QueryLog (byteOracle κ) → QueryLog (byteOracle κ))
    (hpost : ∀ qs (L₁ L₂ : QueryLog (byteOracle κ)), L₁.lookup = L₂.lookup →
      (post qs L₁).lookup = (post qs L₂).lookup)
    (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (qs : Batch n) (obs : View (BasedScheme (BK (m := m) rc n sb fixed H₀)) →
      AdaptiveComp (byteOracle κ) Bool) :
    ((simCommit pm).bind fun p => (simOpenP pm post hfit.1 p.2 qs (VCContract.values msg qs)).bind fun o =>
        AdaptiveComp.simulateQFrom (obs (p.1, o.1)) o.2) =
      pm.honestCoins.bind fun c => (presample (eqDset pm).toList []).bind fun T =>
        AdaptiveComp.simulateQFrom
          (obs (evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs))) (post qs T) := by
  unfold simCommit
  rw [PMF.bind_bind]
  congr 1; funext c
  rw [PMF.bind_map]
  set vals := VCContract.values msg qs
  set msg' : Message BI := update qs vals
  set τ := sig (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) hfit.1 c qs vals
  set D := (eqDset pm).toList
  have hτsymm : τ.symm = τ := Function.Involutive.toPerm_symm _
  have hτapp : ∀ x, τ x = swapFn n (ptA (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) c qs vals)
      (ptB (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m) c) x := fun _ => rfl
  have hinj := ptAB_inj (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) hfit.1 c qs vals
  have hlen₁ : msg'.toList.length = n := Vector.length_toList
  have hlen₂ : (msgStar (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m)).toList.length = n :=
    Vector.length_toList
  -- the relabelled view
  have hrel : ∀ T : QueryLog (byteOracle κ),
      evalAt (tableFn T ∘ τ) (pm.honest msg' c qs) = evalAt (tableFn T) (pm.honest msgStar c qs) := by
    intro T
    refine view_relabel pm hck hcoins (tableFn T) τ msg' msgStar c ?_ ?_ qs
    · intro i h1 h2 h3
      have hi : i < n := by omega
      have e := swapFn_a hinj i hi
      have h1' : i < (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs vals).toList.length := by
        rw [Vector.length_toList]; exact hi
      simp only [ptA, ptB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1',
        List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some] at e
      rw [hτapp]; exact e
    · intro t ht bs
      rw [hτapp]
      refine swapFn_other _ fun i _ => ⟨?_, ?_⟩
      · exact leafPt_ne_internal rc n sb hfit.2 t ht bs i _ _
      · exact leafPt_ne_internal rc n sb hfit.2 t ht bs i _ _
  set F : QueryLog (byteOracle κ) → PMF Bool := fun L =>
    AdaptiveComp.simulateQFrom (obs (evalAt (tableFn L) (pm.honest msg' c qs))) (post qs L)
  have hstep : ∀ T : QueryLog (byteOracle κ),
      (simOpenP pm post hfit.1 (c, T) qs vals).bind (fun o =>
        AdaptiveComp.simulateQFrom (obs ((evalAt (tableFn T) (pm.honest msgStar c qsE)).1, o.1)) o.2) =
      F (rename τ T) := by
    intro T
    have hv : ((evalAt (tableFn T) (pm.honest msgStar c qsE)).1,
        (evalAt (tableFn (rename τ T)) (pm.honest msg' c qs)).2) =
        evalAt (tableFn (rename τ T)) (pm.honest msg' c qs) := by
      refine Prod.ext ?_ rfl
      rw [tableFn_rename τ hτsymm]
      show (evalAt (tableFn T) (pm.honest msgStar c qsE)).1 = (evalAt (tableFn T ∘ τ) (pm.honest msg' c qs)).1
      rw [hrel, cap_indep pm hck hcoins (tableFn T) msgStar c qs qsE]
      rfl
    simp only [simOpenP, PMF.pure_bind]
    exact congrArg (fun v => AdaptiveComp.simulateQFrom (obs v) (post qs (rename τ T))) hv
  have hF : LookupInv F := by
    intro L₁ L₂ h
    have : tableFn L₁ = tableFn L₂ := funext fun x => by simp only [tableFn, h]
    simp only [F, this]
    exact simulateQFrom_lookupInv _ _ _ (hpost qs L₁ L₂ h)
  have hτD : ∀ x, τ x ∈ D ↔ x ∈ D := by
    have hA : ∀ i, i < n → ptA (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) c qs vals i ∈ D :=
      fun i hi => Finset.mem_toList.mpr (mem_eqDset_leaf pm i hi _ _)
    have hB : ∀ i, i < n → ptB (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m) c i ∈ D :=
      fun i hi => Finset.mem_toList.mpr (mem_eqDset_leaf pm i hi _ _)
    intro x
    rw [hτapp]
    by_cases ha : ∃ i, i < n ∧ x = ptA (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) c qs vals i
    · obtain ⟨i, hi, rfl⟩ := ha
      rw [swapFn_a hinj i hi]; exact ⟨fun _ => hA i hi, fun _ => hB i hi⟩
    by_cases hb : ∃ i, i < n ∧ x = ptB (rc := rc) (n := n) (sb := sb) (fixed := fixed) (H₀ := H₀) (m := m) c i
    · obtain ⟨i, hi, rfl⟩ := hb
      rw [swapFn_b hinj i hi]; exact ⟨fun _ => hB i hi, fun _ => hA i hi⟩
    rw [swapFn_other x fun i hi => ⟨fun e => ha ⟨i, hi, e⟩, fun e => hb ⟨i, hi, e⟩⟩]
  calc ((presample D []).bind fun T => (simOpenP pm post hfit.1 (c, T) qs vals).bind fun o =>
          AdaptiveComp.simulateQFrom (obs ((evalAt (tableFn T) (pm.honest msgStar c qsE)).1, o.1)) o.2)
      = (presample D []).bind fun T => F (rename τ T) := by simp only [hstep]
    _ = (presample D []).bind F :=
        presample_rename_inv τ D (Finset.nodup_toList _) hτD hF

/-! ### The equivocation error

The equivocator `simOpen₂` hands out the relabelled table with every leaf input
of an unopened position erased. Its ideal world is then the honest world of
`msg` with those entries erased, except the ones the honest run reads
(`hidPts`): the two worlds agree until the observer queries `hidPts`. After
relabelling the unopened salts to `fixed`, the view no longer depends on them,
and the guessing bound gives `q·(#unopened)/2^s`. -/

omit pm in
/-- Every leaf input of an unopened position (any salt, any symbol). -/
def unopPts (qs : Batch n) : Set (List UInt8) :=
  {y | ∃ i, i < n ∧ i ∉ qs.val.map Fin.val ∧ ∃ (r : List.Vector Bool s) (x : Vector UInt8 m),
    y = leafPt rc n sb i r x}

/-- The unopened positions. -/
abbrev Unop (qs : Batch n) := {i : Fin n // i.val ∉ qs.val.map Fin.val}

omit pm in
/-- The leaf inputs that the honest run of `msg` queries at unopened positions. -/
def hidPts (msg : Message BI) (c : Coins) (qs : Batch n) : Set (List UInt8) :=
  {y | ∃ j : Unop qs, leafPt rc n sb j.1.val ((show Vector (List.Vector Bool s) n from c)[j.1])
    ((show Vector (Vector UInt8 m) n from msg).get j.1) = y}

omit pm in
/-- The coins with every unopened salt replaced by `fixed`. -/
def hideC (qs : Batch n) (c : Coins) : Coins :=
  (Vector.ofFn fun i : Fin n => if i.val ∈ qs.val.map Fin.val then (show Vector (List.Vector Bool s) n from c)[i]
    else fixed : Vector (List.Vector Bool s) n)

/-- Opening stage of the tight equivocator: erase the unopened leaf inputs. -/
noncomputable def simOpen₂ (hn : n < 256 ^ 8) (st : Coins × QueryLog (byteOracle κ)) (qs : Batch n)
    (vals : List (Vector UInt8 m)) :
    PMF ((List (List.Vector Bool s) × List (List (Digest κ))) × QueryLog (byteOracle κ)) :=
  simOpenP pm (fun qs L => eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L) hn st qs vals

omit pm in
theorem leafSwap_inj (hn : n < 256 ^ 8) (r₁ r₂ : Nat → List.Vector Bool s) (x₁ x₂ : Nat → Vector UInt8 m) :
    ∀ i j, i < n → j < n →
      (leafPt rc n sb i (r₁ i) (x₁ i) = leafPt rc n sb j (r₁ j) (x₁ j) ∨
        leafPt rc n sb i (r₂ i) (x₂ i) = leafPt rc n sb j (r₂ j) (x₂ j) ∨
        leafPt rc n sb i (r₁ i) (x₁ i) = leafPt rc n sb j (r₂ j) (x₂ j)) → i = j := by
  rintro i j hi hj (h | h | h) <;> exact leafPt_index rc n sb h (by omega) (by omega)

omit pm in
/-- Exchange two families of leaf inputs, position by position. -/
noncomputable def leafSwap (hn : n < 256 ^ 8) (r₁ r₂ : Nat → List.Vector Bool s)
    (x₁ x₂ : Nat → Vector UInt8 m) : _root_.Equiv.Perm (List UInt8) :=
  Function.Involutive.toPerm _ (swapFn_invol (leafSwap_inj (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂))

section LeafSwap

variable (hn : n < 256 ^ 8) (r₁ r₂ : Nat → List.Vector Bool s) (x₁ x₂ : Nat → Vector UInt8 m)

omit pm in
theorem leafSwap_symm : (leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂).symm =
    leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ :=
  Function.Involutive.toPerm_symm _

omit pm in
theorem leafSwap_a (i : Nat) (hi : i < n) :
    leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ (leafPt rc n sb i (r₁ i) (x₁ i)) =
      leafPt rc n sb i (r₂ i) (x₂ i) :=
  swapFn_a (leafSwap_inj (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂) i hi

omit pm in
theorem leafSwap_int (hd : rc.arities.length < 256 ^ 2) (t : Sep) (ht : t.level < rc.arities.length)
    (bs : List UInt8) : leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ (t.bytes ++ bs) = t.bytes ++ bs :=
  swapFn_other _ fun i _ => ⟨leafPt_ne_internal rc n sb hd t ht bs i _ _,
    leafPt_ne_internal rc n sb hd t ht bs i _ _⟩

omit pm in
theorem leafSwap_fix (qs : Batch n)
    (hopen : ∀ i, i < n → i ∈ qs.val.map Fin.val → r₁ i = r₂ i ∧ x₁ i = x₂ i)
    (x : List UInt8) (hx : x ∉ unopPts (rc := rc) (sb := sb) (m := m) qs) :
    leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ x = x := by
  have hinj := leafSwap_inj (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂
  have key : ∀ i, i < n → ∀ (r : List.Vector Bool s) (y : Vector UInt8 m), x = leafPt rc n sb i r y → i ∈ qs.val.map Fin.val := by
    intro i hi r y e
    by_contra hni
    exact hx ⟨i, hi, hni, r, y, e⟩
  show swapFn n _ _ x = x
  by_cases ha : ∃ i, i < n ∧ x = leafPt rc n sb i (r₁ i) (x₁ i)
  · obtain ⟨i, hi, rfl⟩ := ha
    rw [swapFn_a hinj i hi]
    obtain ⟨h1, h2⟩ := hopen i hi (key i hi _ _ rfl)
    rw [h1, h2]
  by_cases hb : ∃ i, i < n ∧ x = leafPt rc n sb i (r₂ i) (x₂ i)
  · obtain ⟨i, hi, rfl⟩ := hb
    rw [swapFn_b hinj i hi]
    obtain ⟨h1, h2⟩ := hopen i hi (key i hi _ _ rfl)
    rw [h1, h2]
  exact swapFn_other x fun i hi => ⟨fun e => ha ⟨i, hi, e⟩, fun e => hb ⟨i, hi, e⟩⟩

theorem leafSwap_D (x : List UInt8) :
    leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂ x ∈ (eqDset pm).toList ↔ x ∈ (eqDset pm).toList := by
  have hinj := leafSwap_inj (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂
  have hL : ∀ i, i < n → ∀ (r : List.Vector Bool s) (y : Vector UInt8 m), leafPt rc n sb i r y ∈ (eqDset pm).toList :=
    fun i hi r y => Finset.mem_toList.mpr (mem_eqDset_leaf pm i hi r y)
  show swapFn n _ _ x ∈ _ ↔ _
  by_cases ha : ∃ i, i < n ∧ x = leafPt rc n sb i (r₁ i) (x₁ i)
  · obtain ⟨i, hi, rfl⟩ := ha
    rw [swapFn_a hinj i hi]; exact ⟨fun _ => hL _ hi _ _, fun _ => hL _ hi _ _⟩
  by_cases hb : ∃ i, i < n ∧ x = leafPt rc n sb i (r₂ i) (x₂ i)
  · obtain ⟨i, hi, rfl⟩ := hb
    rw [swapFn_b hinj i hi]; exact ⟨fun _ => hL _ hi _ _, fun _ => hL _ hi _ _⟩
  rw [swapFn_other x fun i hi => ⟨fun e => ha ⟨i, hi, e⟩, fun e => hb ⟨i, hi, e⟩⟩]

omit pm in
theorem eraseL_leafSwap (qs : Batch n)
    (hopen : ∀ i, i < n → i ∈ qs.val.map Fin.val → r₁ i = r₂ i ∧ x₁ i = x₂ i)
    (L : QueryLog (byteOracle κ)) :
    (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs)
      (rename (leafSwap (rc := rc) (sb := sb) hn r₁ r₂ x₁ x₂) L)).lookup =
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L).lookup := by
  funext x
  erw [lookup_eraseL (σ := byteOracle κ), lookup_eraseL (σ := byteOracle κ)]
  split_ifs with hx
  · rfl
  · erw [lookup_rename (σ := byteOracle κ), leafSwap_symm, leafSwap_fix hn r₁ r₂ x₁ x₂ qs hopen x hx]

end LeafSwap

omit pm in
theorem update_getD (msg : Message BI) (qs : Batch n) (i : Nat) (hi : i < n)
    (ho : i ∈ qs.val.map Fin.val) :
    (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
      (VCContract.values msg qs)).toList.getD i zeroSym = msg.toList.getD i zeroSym := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi),
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi),
    Option.getD_some, Option.getD_some, Vector.getElem_toList, Vector.getElem_toList]
  show (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs (VCContract.values msg qs)).get j =
    (msg : Vector (Vector UInt8 m) n).get j
  simp only [update]
  erw [Vector.get_ofFn]
  erw [lookup_zip_map _ _ _ hj]
  rfl

theorem view_out (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (c : Coins) (qs : Batch n) (L L' : QueryLog (byteOracle κ))
    (h : ∀ x ∉ unopPts (rc := rc) (sb := sb) (m := m) qs \ hidPts msg c qs, L.lookup x = L'.lookup x) :
    evalAt (tableFn L) (pm.honest msg c qs) = evalAt (tableFn L') (pm.honest msg c qs) := by
  refine view_gen pm hck hcoins _ _ msg msg c c qs ?_ ?_ (fun _ _ => rfl)
  · intro i h1 _ h3 _
    have hi : i < n := by rw [Vector.length_toList] at h1; exact h1
    simp only [tableFn]
    rw [h]
    rintro ⟨⟨i', hi', hni, r, y, e⟩, hnh⟩
    have hii := leafPt_index rc n sb e (by omega) (by omega)
    subst hii
    refine hnh ⟨⟨⟨i, hi⟩, hni⟩, ?_⟩
    simp only [Vector.getElem_toList]
    rfl
  · intro t ht bs
    have hx : (t.bytes ++ bs) ∉ unopPts (rc := rc) (sb := sb) (m := m) qs \ hidPts msg c qs := by
      rintro ⟨⟨i', _, _, r, y, e⟩, _⟩
      exact leafPt_ne_internal rc n sb hfit.2 t ht bs i' r y e
    simp only [tableFn]
    exact congrArg (fun o => Option.getD o default) (h _ hx)

theorem ideal_tau (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (qs : Batch n) (obs : View (BasedScheme (BK (m := m) rc n sb fixed H₀)) →
      AdaptiveComp (byteOracle κ) Bool) (c : Coins) :
    ((presample (eqDset pm).toList []).bind fun T => AdaptiveComp.simulateQFrom
        (obs (evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs)))
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T)) =
      (presample (eqDset pm).toList []).bind fun T => AdaptiveComp.simulateQFrom
        (obs (evalAt (tableFn T) (pm.honest msg c qs)))
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T) := by
  have hopen : ∀ i, i < n → i ∈ qs.val.map Fin.val →
      (c.toList.getD i fixed = c.toList.getD i fixed) ∧
      msg.toList.getD i zeroSym = (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
        (VCContract.values msg qs)).toList.getD i zeroSym :=
    fun i hi ho => ⟨rfl, (update_getD msg qs i hi ho).symm⟩
  let τ := leafSwap (rc := rc) (sb := sb) hfit.1 (fun i => c.toList.getD i fixed)
    (fun i => c.toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
    (fun i => (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
      (VCContract.values msg qs)).toList.getD i zeroSym)
  let G : QueryLog (byteOracle κ) → PMF Bool := fun L => AdaptiveComp.simulateQFrom
    (obs (evalAt (tableFn L) (pm.honest msg c qs))) (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L)
  have hG : LookupInv G := by
    intro L₁ L₂ h
    have : tableFn L₁ = tableFn L₂ := funext fun x => by simp only [tableFn, h]
    simp only [G, this]
    exact simulateQFrom_lookupInv _ _ _ (eraseL_congr _ h)
  have hstep : ∀ T : QueryLog (byteOracle κ), AdaptiveComp.simulateQFrom
      (obs (evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs)))
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T) = G (rename τ T) := by
    intro T
    have hv : evalAt (tableFn (rename τ T)) (pm.honest msg c qs) =
        evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs) := by
      rw [tableFn_rename τ (leafSwap_symm _ _ _ _ _)]
      refine view_relabel pm hck hcoins (tableFn T) τ msg _ c ?_ ?_ qs
      · intro i h1 h2 h3
        have hi : i < n := by rw [Vector.length_toList] at h1; exact h1
        have e := leafSwap_a (rc := rc) (sb := sb) hfit.1 (fun i => c.toList.getD i fixed)
          (fun i => c.toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
          (fun i => (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
            (VCContract.values msg qs)).toList.getD i zeroSym) i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, Option.getD_some] at e
        exact e
      · exact leafSwap_int hfit.1 _ _ _ _ hfit.2
    show AdaptiveComp.simulateQFrom _ _ = AdaptiveComp.simulateQFrom
      (obs (evalAt (tableFn (rename τ T)) (pm.honest msg c qs)))
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) (rename τ T))
    rw [hv]
    exact simulateQFrom_lookupInv _ _ _ (eraseL_leafSwap hfit.1 _ _ _ _ qs hopen T).symm
  refine (congrArg (fun f => (presample (eqDset pm).toList []).bind f) (funext hstep)).trans ?_
  have hτD : ∀ x, τ x ∈ (eqDset pm).toList ↔ x ∈ (eqDset pm).toList :=
    leafSwap_D pm hfit.1 (fun i => c.toList.getD i fixed)
      (fun i => c.toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
      (fun i => (update (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs
        (VCContract.values msg qs)).toList.getD i zeroSym)
  exact presample_rename_inv (F := G) τ (eqDset pm).toList (Finset.nodup_toList _) hτD hG

omit pm in
theorem hideC_getElem (qs : Batch n) (c : Coins) (i : Nat) (hi : i < n) (ho : i ∈ qs.val.map Fin.val) :
    ((hideC (fixed := fixed) qs c).toList : List (List.Vector Bool s))[i]? =
      (c.toList : List (List.Vector Bool s))[i]? := by
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi),
    List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hi)]
  simp only [hideC]
  erw [Vector.getElem_toList, Vector.getElem_ofFn]
  split_ifs with h
  · erw [Vector.getElem_toList]
  · exact absurd ho h

theorem hit_rho (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2)
    (msg : Message BI) (qs : Batch n) (obs : View (BasedScheme (BK (m := m) rc n sb fixed H₀)) →
      AdaptiveComp (byteOracle κ) Bool) (c : Coins) :
    ((presample (eqDset pm).toList []).bind fun T => LazyOracle.hit (hidPts msg c qs)
        (obs (evalAt (tableFn T) (pm.honest msg c qs)))
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T)) =
      (presample (eqDset pm).toList []).bind fun T => LazyOracle.hit (hidPts msg c qs)
        (obs (evalAt (tableFn T) (pm.honest msg (hideC qs c) qs)))
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T) := by
  have hopen : ∀ i, i < n → i ∈ qs.val.map Fin.val →
      (c.toList.getD i fixed = (hideC (fixed := fixed) qs c).toList.getD i fixed) ∧
      msg.toList.getD i zeroSym = msg.toList.getD i zeroSym := by
    intro i hi ho
    refine ⟨?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hideC_getElem qs c i hi ho]
  let ρ := leafSwap (rc := rc) (sb := sb) hfit.1 (fun i => c.toList.getD i fixed)
    (fun i => (hideC (fixed := fixed) qs c).toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
    (fun i => msg.toList.getD i zeroSym)
  let K : QueryLog (byteOracle κ) → PMF Bool := fun L => LazyOracle.hit (hidPts msg c qs)
    (obs (evalAt (tableFn L) (pm.honest msg c qs))) (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L)
  have hK : LookupInv K := by
    intro L₁ L₂ h
    have : tableFn L₁ = tableFn L₂ := funext fun x => by simp only [tableFn, h]
    simp only [K, this]
    exact hit_congr _ _ (eraseL_congr _ h)
  have hstep : ∀ T : QueryLog (byteOracle κ), LazyOracle.hit (hidPts msg c qs)
      (obs (evalAt (tableFn T) (pm.honest msg (hideC qs c) qs)))
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) T) = K (rename ρ T) := by
    intro T
    have hv : evalAt (tableFn (rename ρ T)) (pm.honest msg c qs) =
        evalAt (tableFn T) (pm.honest msg (hideC qs c) qs) := by
      rw [tableFn_rename ρ (leafSwap_symm _ _ _ _ _)]
      refine view_gen pm hck hcoins _ _ msg msg c (hideC qs c) qs ?_ ?_ ?_
      · intro i h1 _ h3 h4
        have hi : i < n := by rw [Vector.length_toList] at h1; exact h1
        have e := leafSwap_a (rc := rc) (sb := sb) hfit.1 (fun i => c.toList.getD i fixed)
          (fun i => (hideC (fixed := fixed) qs c).toList.getD i fixed)
          (fun i => msg.toList.getD i zeroSym) (fun i => msg.toList.getD i zeroSym) i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h4, Option.getD_some] at e
        exact congrArg (tableFn T) e
      · intro t ht bs
        exact congrArg (tableFn T) (leafSwap_int hfit.1 _ _ _ _ hfit.2 t ht bs)
      · intro j hj
        exact (hideC_getElem qs c j.val j.isLt (List.mem_map_of_mem hj)).symm
    show _ = LazyOracle.hit (hidPts msg c qs) (obs (evalAt (tableFn (rename ρ T)) (pm.honest msg c qs)))
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) (rename ρ T))
    rw [hv]
    exact hit_congr _ _ (eraseL_leafSwap hfit.1 _ _ _ _ qs hopen T).symm
  refine Eq.trans ?_ (congrArg (fun f => (presample (eqDset pm).toList []).bind f) (funext hstep)).symm
  have hρD : ∀ x, ρ x ∈ (eqDset pm).toList ↔ x ∈ (eqDset pm).toList :=
    leafSwap_D pm hfit.1 (fun i => c.toList.getD i fixed)
      (fun i => (hideC (fixed := fixed) qs c).toList.getD i fixed) (fun i => msg.toList.getD i zeroSym)
      (fun i => msg.toList.getD i zeroSym)
  exact (presample_rename_inv (F := K) ρ (eqDset pm).toList (Finset.nodup_toList _) hρD hK).symm

/-- **Programmable equivocation with the salt-guessing error alone.** The
tight equivocator (`simCommit`, `simOpen₂`) is `n·q/2^s`-close to the honest
world, with no detour through a privacy simulator. -/
theorem progEquivocation_tight (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ rc.arities.length < 256 ^ 2) (hsalt : Function.Injective sb)
    (huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat) :
    ProgEquivocation pm q ((n * q : ℝ≥0∞) / 2 ^ s) := by
  classical
  refine ⟨Coins × QueryLog (byteOracle κ), simCommit pm, simOpen₂ pm hfit.1, fun msg qs obs hw => ?_⟩
  dsimp only
  have hpost : ∀ (qs : Batch n) (L₁ L₂ : QueryLog (byteOracle κ)), L₁.lookup = L₂.lookup →
      (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L₁).lookup =
        (eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L₂).lookup :=
    fun qs _ _ h => eraseL_congr _ h
  erw [ideal_eq_table pm (fun qs L => eraseL (unopPts (rc := rc) (sb := sb) (m := m) qs) L) hpost
    hck hcoins hfit msg qs obs]
  set D := (eqDset pm).toList with hD
  set U := unopPts (rc := rc) (sb := sb) (m := m) qs with hU
  have hDnd : D.Nodup := Finset.nodup_toList _
  let E : Coins → Set (List UInt8) := fun c => U \ hidPts msg c qs
  let D1 : Coins → List (List UInt8) := fun c =>
    D.filter fun x => !(@decide (x ∈ E c) (Classical.propDecidable _))
  let v : Coins → QueryLog (byteOracle κ) → View (BasedScheme (BK (m := m) rc n sb fixed H₀)) :=
    fun c L => evalAt (tableFn L) (pm.honest msg c qs)
  let ν : PMF (Coins × QueryLog (byteOracle κ)) :=
    pm.honestCoins.bind fun c => (presample (D1 c) []).map fun T => (c, T)
  have hν : ∀ f : Coins × QueryLog (byteOracle κ) → PMF Bool,
      ν.bind f = pm.honestCoins.bind fun c => (presample (D1 c) []).bind fun T => f (c, T) := by
    intro f; simp only [ν, PMF.bind_bind, PMF.bind_map]; rfl
  have hEU : ∀ c x, x ∈ E c → x ∈ U := fun _ _ h => h.1
  -- the inner part of a split table agrees with the outer part off `E c`
  have hview : ∀ c (T T₁ : QueryLog (byteOracle κ)),
      (∀ x ∉ E c, T.lookup x = T₁.lookup x) → v c T = v c T₁ :=
    fun c T T₁ h => view_out pm hck hcoins hfit msg c qs T T₁ h
  have hvinv : ∀ c (L₁ L₂ : QueryLog (byteOracle κ)), L₁.lookup = L₂.lookup → v c L₁ = v c L₂ := by
    intro c L₁ L₂ h
    have : tableFn L₁ = tableFn L₂ := funext fun x => by simp only [tableFn, h]
    simp only [v, this]
  have hEr : ∀ c (T T₁ : QueryLog (byteOracle κ)), (∀ x ∉ E c, T.lookup x = T₁.lookup x) →
      (eraseL U T).lookup = (eraseL U T₁).lookup := by
    intro c T T₁ h
    funext x
    erw [lookup_eraseL (σ := byteOracle κ), lookup_eraseL (σ := byteOracle κ)]
    split_ifs with hx
    · rfl
    · exact h x fun h' => hx h'.1
  -- the real world
  have hreal : (pm.honestCoins.bind fun c => AdaptiveComp.simulateQ ((pm.honest msg c qs).bind obs)) =
      ν.bind fun w => AdaptiveComp.simulateQFrom (obs (v w.1 w.2)) (eraseL (E w.1) w.2) := by
    rw [hν]
    congr 1; funext c
    rw [eager _ obs D hDnd fun x hx => Finset.mem_toList.mpr (mem_eqDset_points pm msg c qs x hx)]
    refine presample_split_eq (σ := byteOracle κ)
      (K := fun T => AdaptiveComp.simulateQFrom (obs (v c T)) T)
      (K' := fun T => AdaptiveComp.simulateQFrom (obs (v c T)) (eraseL (E c) T)) D (E c) ?_ ?_
    · intro L₁ L₂ h
      show AdaptiveComp.simulateQFrom (obs (v c L₁)) L₁ = AdaptiveComp.simulateQFrom (obs (v c L₂)) L₂
      rw [hvinv c L₁ L₂ h]
      exact simulateQFrom_lookupInv _ _ _ h
    · intro T₁ hT₁
      have hout := split_out (σ := byteOracle κ) D (E c) hT₁
      rw [LazyOracle.bind_congr_support (g := fun T => AdaptiveComp.simulateQFrom (obs (v c T₁)) T) _
        fun T hT => by
          show AdaptiveComp.simulateQFrom (obs (v c T)) T = _
          rw [hview c T T₁ (split_agree (σ := byteOracle κ) D (E c) hT)]]
      rw [presample_simulateQFrom _ _ _ (hDnd.filter _) fun d hd =>
        hout d (of_decide_eq_true (List.mem_filter.mp hd).2)]
      refine simulateQFrom_lookupInv _ _ _ (funext fun x => ?_)
      erw [lookup_eraseL (σ := byteOracle κ)]
      split_ifs with hx
      · exact hout x hx
      · rfl
  -- the ideal world
  have hideal : (pm.honestCoins.bind fun c => (presample D []).bind fun T =>
        AdaptiveComp.simulateQFrom
          (obs (evalAt (tableFn T) (pm.honest (update qs (VCContract.values msg qs)) c qs))) (eraseL U T)) =
      ν.bind fun w => AdaptiveComp.simulateQFrom (obs (v w.1 w.2)) (eraseL U w.2) := by
    rw [hν]
    congr 1; funext c
    refine (ideal_tau pm hck hcoins hfit msg qs obs c).trans ?_
    refine presample_split_eq (σ := byteOracle κ)
      (K := fun T => AdaptiveComp.simulateQFrom (obs (v c T)) (eraseL U T))
      (K' := fun T => AdaptiveComp.simulateQFrom (obs (v c T)) (eraseL U T)) D (E c) ?_ ?_
    · intro L₁ L₂ h
      show AdaptiveComp.simulateQFrom (obs (v c L₁)) (eraseL U L₁) =
        AdaptiveComp.simulateQFrom (obs (v c L₂)) (eraseL U L₂)
      rw [hvinv c L₁ L₂ h]
      exact simulateQFrom_lookupInv _ _ _ (eraseL_congr _ h)
    · intro T₁ _
      refine presample_bind_const _ _ _ fun T hT => ?_
      have hag := split_agree (σ := byteOracle κ) D (E c) hT
      show AdaptiveComp.simulateQFrom (obs (v c T)) (eraseL U T) =
        AdaptiveComp.simulateQFrom (obs (v c T₁)) (eraseL U T₁)
      rw [hview c T T₁ hag]
      exact simulateQFrom_lookupInv _ _ _ (hEr c T T₁ hag)
  -- the bad event
  have hhit : ∀ c, ((presample (D1 c) []).bind fun T =>
        LazyOracle.hit (hidPts msg c qs) (obs (v c T)) (eraseL U T)) =
      (presample D []).bind fun T =>
        LazyOracle.hit (hidPts msg c qs) (obs (evalAt (tableFn T) (pm.honest msg (hideC qs c) qs)))
          (eraseL U T) := by
    intro c
    refine Eq.trans ?_ (hit_rho pm hck hcoins hfit msg qs obs c)
    refine (presample_split_eq (σ := byteOracle κ)
      (K := fun T => LazyOracle.hit (hidPts msg c qs) (obs (v c T)) (eraseL U T))
      (K' := fun T => LazyOracle.hit (hidPts msg c qs) (obs (v c T)) (eraseL U T)) D (E c) ?_ ?_).symm
    · intro L₁ L₂ h
      show LazyOracle.hit _ (obs (v c L₁)) (eraseL U L₁) = LazyOracle.hit _ (obs (v c L₂)) (eraseL U L₂)
      rw [hvinv c L₁ L₂ h]
      exact hit_congr _ _ (eraseL_congr _ h)
    · intro T₁ _
      refine presample_bind_const _ _ _ fun T hT => ?_
      have hag := split_agree (σ := byteOracle κ) D (E c) hT
      show LazyOracle.hit _ (obs (v c T)) (eraseL U T) = LazyOracle.hit _ (obs (v c T₁)) (eraseL U T₁)
      rw [hview c T T₁ hag]
      exact hit_congr _ _ (hEr c T T₁ hag)
  have hA : Fintype.card (List.Vector Bool s) = 2 ^ s := by simp [card_vector]
  have hε : (ν.bind fun w => LazyOracle.hit (hidPts msg w.1 qs) (obs (v w.1 w.2)) (eraseL U w.2)) true ≤
      (n * q : ℝ≥0∞) / 2 ^ s := by
    rw [hν]
    rw [show (fun c => (presample (D1 c) []).bind fun T =>
        LazyOracle.hit (hidPts msg (c, T).1 qs) (obs (v (c, T).1 (c, T).2)) (eraseL U (c, T).2)) =
      fun c => (presample D []).bind fun T =>
        LazyOracle.hit (hidPts msg c qs) (obs (evalAt (tableFn T) (pm.honest msg (hideC qs c) qs)))
          (eraseL U T) from funext hhit]
    rw [PMF.bind_comm]
    refine LazyOracle.bind_apply_le _ fun T => ?_
    have henc : ∀ j : Unop qs, Function.Injective fun b : List.Vector Bool s =>
        leafPt rc n sb j.1.val b ((show Vector (Vector UInt8 m) n from msg).get j.1) := by
      intro j b b' h
      simp only [leafPt] at h
      exact hsalt (List.append_cancel_left (List.append_cancel_right h))
    have hvw : ∀ (j : Unop qs) (t : Vector (List.Vector Bool s) n) (b : List.Vector Bool s),
        hideC (m := m) (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs (t.set j.1.val b j.1.isLt) =
          hideC (m := m) (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs t := by
      intro j t b
      simp only [hideC]
      congr 1; funext k
      split_ifs with hk
      · refine Vector.getElem_set_ne _ _ fun e => j.2 ?_
        rw [e]; exact hk
      · rfl
    refine (LazyOracle.hit_guess_salted (σ := byteOracle κ) (A := List.Vector Bool s) (ι := Unop qs)
      pm.honestCoins huniform (hideC (m := m) (rc := rc) (sb := sb) (fixed := fixed) (H₀ := H₀) qs) Subtype.val
      (fun j b => leafPt rc n sb j.1.val b ((show Vector (Vector UInt8 m) n from msg).get j.1))
      henc hvw (fun c' => obs (evalAt (tableFn T) (pm.honest msg c' qs))) (fun _ => eraseL U T)
      (fun _ => hw _)).trans ?_
    have hι : Fintype.card (Unop qs) ≤ n :=
      (Fintype.card_le_of_injective _ Subtype.val_injective).trans (Fintype.card_fin n).le
    rw [hA]
    calc (q : ℝ≥0∞) * ((Fintype.card (Unop qs) : ℝ≥0∞) * (((2 ^ s : ℕ) : ℝ≥0∞))⁻¹)
        ≤ (q : ℝ≥0∞) * ((n : ℝ≥0∞) * (((2 ^ s : ℕ) : ℝ≥0∞))⁻¹) := by
          gcongr
      _ = (n * q : ℝ≥0∞) / 2 ^ s := by
          rw [div_eq_mul_inv]; push_cast; ring
  have hL : ∀ w : Coins × QueryLog (byteOracle κ), ∀ x ∉ hidPts msg w.1 qs,
      (eraseL (E w.1) w.2).lookup x = (eraseL U w.2).lookup x := by
    intro w x hx
    erw [lookup_eraseL (σ := byteOracle κ), lookup_eraseL (σ := byteOracle κ)]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, hx⟩ h1
    · rfl
  rw [hreal]
  erw [hideal]
  exact LazyOracle.untilBad_bind (σ := byteOracle κ) ν (fun w => hidPts msg w.1 qs)
    (fun w => obs (v w.1 w.2)) (fun w => obs (v w.1 w.2)) (fun w => eraseL (E w.1) w.2)
    (fun w => eraseL U w.2) (fun w => LazyOracle.SameUntil.refl _ _) (fun w x hx => hL w x hx) true hε

end Equivocator

end ArkMc.Equiv

namespace ArkMc

open VCContract VectorCommitment LazyOracle
open scoped ENNReal

variable {κ : Nat}

/-- **Equivocation with the book's error** (book, Lemma "equivocation"), in
the programmable random-oracle model: error `n·q/2^s + V·q/2^κ`, the hiding
error of `privacy_rom'` itself (in fact `n·q/2^s` suffices,
`Equiv.progEquivocation_tight`). Closed: no privacy hypothesis. -/
theorem equivocation_prom_tight {m s : Nat} (r : RomConfig κ) (n : Nat)
    (saltBytes : List.Vector Bool s → List UInt8)
    (hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) {H₀ : List UInt8 → Digest κ}
    (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
      BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (VectorCommitment.Probability.byteOracle κ))
    (_hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat) :
    ProgEquivocation pm q
      ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ) :=
  ProgEquivocation.mono le_self_add
    (Equiv.progEquivocation_tight pm hck hcoins hfit hsalt huniform q)

end ArkMc
