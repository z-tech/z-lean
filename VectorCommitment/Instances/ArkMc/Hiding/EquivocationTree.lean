import VectorCommitment.Instances.ArkMc.Rom.Security
import VectorCommitment.Instances.ArkMc.Hiding.Privacy
import VectorCommitment.Oracle
import Batteries.Data.Vector.Lemmas

/-! # Equivocation of the based construction: tree and relabelling lemmas

Shared material for `Equivocation.lean`: hash agreement for the tree, the
separator bytes, relabelling the leaves of the based construction, and the
swap of two disjoint families of points.
-/

namespace ArkMc.Equiv

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

variable {σ : OracleSpec} {α : Type}

/-! ## Hash agreement for the tree -/

section TreeCongr

variable {γ β : Type}

theorem hashBlocks_congr (L L' : Level γ) (sep : Nat → Nat → Sep)
    (h : ∀ i k cs, L.hash (sep i k) cs = L'.hash (sep i k) cs) :
    ∀ i bs, hashBlocks L sep i bs = hashBlocks L' sep i bs
  | _, [] => rfl
  | i, b :: bs => by simp only [hashBlocks, h, hashBlocks_congr L L' sep h (i + 1) bs]

theorem openBlocks_congr (L L' : Level γ) (sep : Nat → Nat → Sep)
    (h : ∀ i k cs, L.hash (sep i k) cs = L'.hash (sep i k) cs) :
    ∀ i bs, openBlocks L sep i bs = openBlocks L' sep i bs
  | _, [] => rfl
  | i, b :: bs => by simp only [openBlocks, h, openBlocks_congr L L' sep h (i + 1) bs]

/-- Two plans that agree on numbers, carries and arities, and whose hashers
agree at every separator of their level. -/
def PlanAgree (c : Config γ) (n : Nat) (e e' : Nat × Level γ × Bool) : Prop :=
  e.1 = e'.1 ∧ e.2.2 = e'.2.2 ∧ e.2.1.arity = e'.2.1.arity ∧
    ∀ i k cs, e.2.1.hash (c.sep n e.1 i k) cs = e'.2.1.hash (c.sep n e.1 i k) cs

theorem commitUp_congr (c c' : Config γ) (hs : c.sep = c'.sep) (n : Nat) (f₁ f₂ : β → Nat × Level γ × Bool) :
    ∀ (base : List β), (∀ e ∈ base, PlanAgree c n (f₁ e) (f₂ e)) →
      ∀ xs, commitUp c n (base.map f₁) xs = commitUp c' n (base.map f₂) xs := by
  intro base
  induction base with
  | nil => intro _ xs; rfl
  | cons e base ih =>
    intro h xs
    obtain ⟨h1, h2, h3, h4⟩ := h e (by simp)
    simp only [List.map_cons]
    rcases hf₁ : f₁ e with ⟨j, L, b⟩
    rcases hf₂ : f₂ e with ⟨j', L', b'⟩
    rw [hf₁, hf₂] at h1 h2 h3
    rw [hf₁, hf₂] at h4
    simp only at h1 h2 h3 h4
    subst h1 h2
    simp only [commitUp]
    rw [ih (fun e' he' => h e' (by simp [he'])), ← hs]
    simp only [stepCommit, h3, hashBlocks_congr L L' (c.sep n j) h4]

theorem openUp_congr (c c' : Config γ) (hs : c.sep = c'.sep) (n : Nat) (f₁ f₂ : β → Nat × Level γ × Bool) :
    ∀ (base : List β), (∀ e ∈ base, PlanAgree c n (f₁ e) (f₂ e)) →
      ∀ ps, openUp c n (base.map f₁) ps = openUp c' n (base.map f₂) ps := by
  intro base
  induction base with
  | nil => intro _ ps; rfl
  | cons e base ih =>
    intro h ps
    obtain ⟨h1, h2, h3, h4⟩ := h e (by simp)
    simp only [List.map_cons]
    rcases hf₁ : f₁ e with ⟨j, L, b⟩
    rcases hf₂ : f₂ e with ⟨j', L', b'⟩
    rw [hf₁, hf₂] at h1 h2 h3
    rw [hf₁, hf₂] at h4
    simp only at h1 h2 h3 h4
    subst h1 h2
    simp only [openUp]
    rw [← hs]
    have hst : stepOpen L (c.sep n j) b ps = stepOpen L' (c.sep n j) b ps := by
      simp only [stepOpen, h3, openBlocks_congr L L' (c.sep n j) h4]
    rw [hst, ih (fun e' he' => h e' (by simp [he']))]

theorem rom_plan {κ : Nat} (rc : RomConfig κ) (H : List UInt8 → Digest κ) (cs : List Bool) :
    (rc.at H).plan cs = (((List.range rc.arities.length).zip (rc.arities.zip cs)).reverse).map
      fun e => (e.1, romLevel rc.enc rc.width H e.2.1, e.2.2) := by
  simp only [Config.plan, Config.depth, RomConfig.at, List.length_map, List.map_reverse]
  congr 1
  rw [List.zip_map_left, List.zip_map_right]
  rfl

/-- The commitment and every opening only use the level hashers at separators
of the internal levels. -/
theorem rom_congr {κ : Nat} (rc : RomConfig κ) (H H' : List UInt8 → Digest κ)
    (h : ∀ s : Sep, s.level < rc.arities.length → ∀ bs, H (s.bytes ++ bs) = H' (s.bytes ++ bs))
    (xs : List (Digest κ)) :
    commit (rc.at H) xs = commit (rc.at H') xs ∧ ∀ qs, openProof (rc.at H) xs qs = openProof (rc.at H') xs qs := by
  have hagree : ∀ e ∈ ((List.range rc.arities.length).zip (rc.arities.zip (rc.carry xs.length))).reverse,
      PlanAgree (rc.at H) xs.length (e.1, romLevel rc.enc rc.width H e.2.1, e.2.2)
        (e.1, romLevel rc.enc rc.width H' e.2.1, e.2.2) := by
    intro e he
    refine ⟨rfl, rfl, rfl, fun i k cs => ?_⟩
    have hlt : e.1 < rc.arities.length := by
      have := List.of_mem_zip (List.mem_reverse.mp he)
      simpa using this.1
    simp only [romLevel, List.append_assoc]
    exact h _ hlt _
  have hs : (rc.at H).sep = (rc.at H').sep := rfl
  refine ⟨?_, fun qs => ?_⟩
  · simp only [commit]
    rw [show (rc.at H).carry = rc.carry from rfl, show (rc.at H').carry = rc.carry from rfl,
      rom_plan, rom_plan, commitUp_congr (rc.at H) (rc.at H') hs _ _ _ _ hagree]
  · simp only [openProof]
    rw [show (rc.at H).carry = rc.carry from rfl, show (rc.at H').carry = rc.carry from rfl,
      rom_plan, rom_plan, openUp_congr (rc.at H) (rc.at H') hs _ _ _ _ hagree]

end TreeCongr

/-! ## Separator bytes -/

theorem sep_bytes_parts {s t : Sep} (h : s.bytes = t.bytes) :
    le 2 s.level = le 2 t.level ∧ le 8 s.index = le 8 t.index := by
  obtain ⟨pid, sid, n, j, i, k⟩ := s
  obtain ⟨pid', sid', n', j', i', k'⟩ := t
  simp only [Sep.bytes, List.append_assoc] at h
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨h4, h⟩ := List.append_inj h (by simp)
  obtain ⟨h5, _⟩ := List.append_inj h (by simp)
  exact ⟨h4, h5⟩

theorem sep_prefix {s t : Sep} {a b : List UInt8} (h : s.bytes ++ a = t.bytes ++ b) : s.bytes = t.bytes :=
  (List.append_inj h (by simp)).1

/-! ## The based construction: relabelling leaves -/

section Based

variable {κ m s : Nat} (rc : RomConfig κ) (n : Nat) (sb : List.Vector Bool s → List UInt8)
  (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ)

/-- The public key of the based instance. -/
abbrev BK : BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s) :=
  ⟨rc.at H₀, romLeaf (m := m) H₀ sb, n, fixed⟩

/-- The oracle input of leaf `i` with salt `r` and symbol `x`. -/
def leafPt (i : Nat) (r : List.Vector Bool s) (x : Vector UInt8 m) : List UInt8 :=
  (Sep.mk rc.pid rc.sid n rc.arities.length i 1).bytes ++ sb r ++ x.toList

variable {rc n sb fixed H₀}

/-- The honest view as a function of the oracle. -/
theorem view_eq {vm : VerifierModel (basedInstance (BK (m := m) rc n sb fixed H₀)) (byteOracle κ)}
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : pm.ObliviousCoins) (H : (byteOracle κ).Domain → (byteOracle κ).Range)
    (msg : Message (basedInstance (BK (m := m) rc n sb fixed H₀)))
    (c : HidingVectorCommitment.Randomness (basedInstance (BK (m := m) rc n sb fixed H₀)).ck)
    (qs : Batch (basedInstance (BK (m := m) rc n sb fixed H₀)).length) :
    evalAt H (pm.honest msg c qs) =
      ((commitBased (rc.at H) (romLeaf H sb) msg.toList c.toList).1,
        openBased (rc.at H) (romLeaf H sb) msg.toList c.toList
          (indices (basedInstance (BK (m := m) rc n sb fixed H₀)) qs)) := by
  have hcoins' :=
    coins_toList_of_oblivious pm (fun H => (congrArg BasedKey.n (hck H)).trans rfl) hcoins
  rw [pm.faithful]
  change ((commitBased (pm.ckAt H).cfg (pm.ckAt H).leaf msg.toList (pm.coinsAt H c).toList).1,
    openBased (pm.ckAt H).cfg (pm.ckAt H).leaf msg.toList
      (commitBased (pm.ckAt H).cfg (pm.ckAt H).leaf msg.toList (pm.coinsAt H c).toList).2.1
      (indices (basedInstance (BK (m := m) rc n sb fixed H₀)) qs)) = _
  rw [hcoins', hck]
  rfl

theorem leafDigests_relabel (H : List UInt8 → Digest κ) (τ : List UInt8 → List UInt8)
    (l₁ l₂ : List (Vector UInt8 m)) (cs : List (List.Vector Bool s)) (hl : l₁.length = l₂.length)
    (h : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length) (h3 : i < cs.length),
      τ (leafPt rc n sb i cs[i] l₁[i]) = leafPt rc n sb i cs[i] l₂[i]) :
    leafDigests (rc.at (H ∘ τ)) (romLeaf (H ∘ τ) sb) n l₁ cs =
      leafDigests (rc.at H) (romLeaf H sb) n l₂ cs := by
  unfold leafDigests
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.length_map, List.length_zipIdx, List.length_zip] at h1
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, romLeaf, Function.comp,
    Config.sep, Config.depth, RomConfig.at, List.length_map, Nat.zero_add]
  rw [show ∀ x : Vector UInt8 m, ∀ r, (Sep.mk rc.pid rc.sid n rc.arities.length i 1).bytes ++ sb r ++ x.toList
    = leafPt rc n sb i r x from fun _ _ => rfl]
  rw [h i (by omega) (by omega) (by omega)]
  rfl

/-- **Relabelling.** If `τ` sends the leaf inputs of `msg₁` to those of `msg₂`
(same salts) and fixes every internal-vertex input, then the honest view of
`msg₁` under `H ∘ τ` is the honest view of `msg₂` under `H`. -/
theorem view_relabel {vm : VerifierModel (basedInstance (BK (m := m) rc n sb fixed H₀)) (byteOracle κ)}
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : pm.ObliviousCoins) (H : (byteOracle κ).Domain → (byteOracle κ).Range)
    (τ : List UInt8 → List UInt8)
    (msg₁ msg₂ : Message (basedInstance (BK (m := m) rc n sb fixed H₀)))
    (c : HidingVectorCommitment.Randomness (basedInstance (BK (m := m) rc n sb fixed H₀)).ck)
    (h_leaf : ∀ i (h1 : i < msg₁.toList.length) (h2 : i < msg₂.toList.length)
      (h3 : i < (c.toList : List (List.Vector Bool s)).length),
      τ (leafPt rc n sb i c.toList[i] msg₁.toList[i]) = leafPt rc n sb i c.toList[i] msg₂.toList[i])
    (h_int : ∀ t : Sep, t.level < rc.arities.length → ∀ bs, τ (t.bytes ++ bs) = t.bytes ++ bs)
    (qs : Batch (basedInstance (BK (m := m) rc n sb fixed H₀)).length) :
    evalAt (H ∘ τ) (pm.honest msg₁ c qs) = evalAt H (pm.honest msg₂ c qs) := by
  rw [view_eq pm hck hcoins, view_eq pm hck hcoins]
  have hl₁ : msg₁.toList.length = n := Vector.length_toList
  have hl₂ : msg₂.toList.length = n := Vector.length_toList
  have hleaf := leafDigests_relabel (rc := rc) (n := n) (sb := sb) H τ msg₁.toList msg₂.toList c.toList
    (hl₁.trans hl₂.symm) h_leaf
  have hcong := rom_congr rc (H ∘ τ) H (fun t ht bs => by
    show H (τ _) = _; rw [h_int t ht bs])
  simp only [commitBased, openBased, hl₁, hl₂]
  erw [hleaf, (hcong _).1, (hcong _).2]

theorem leafDigests_gen (H₁ H₂ : List UInt8 → Digest κ)
    (l₁ l₂ : List (Vector UInt8 m)) (cs₁ cs₂ : List (List.Vector Bool s)) (hl : l₁.length = l₂.length)
    (hc : cs₁.length = cs₂.length)
    (h : ∀ i (h1 : i < l₁.length) (h2 : i < l₂.length) (h3 : i < cs₁.length) (h4 : i < cs₂.length),
      H₁ (leafPt rc n sb i cs₁[i] l₁[i]) = H₂ (leafPt rc n sb i cs₂[i] l₂[i])) :
    leafDigests (rc.at H₁) (romLeaf H₁ sb) n l₁ cs₁ =
      leafDigests (rc.at H₂) (romLeaf H₂ sb) n l₂ cs₂ := by
  unfold leafDigests
  apply List.ext_getElem (by simp [hl, hc])
  intro i h1 h2
  simp only [List.length_map, List.length_zipIdx, List.length_zip] at h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, romLeaf,
    Config.sep, Config.depth, RomConfig.at, List.length_map, Nat.zero_add]
  rw [show ∀ x : Vector UInt8 m, ∀ r, (Sep.mk rc.pid rc.sid n rc.arities.length i 1).bytes ++ sb r ++ x.toList
    = leafPt rc n sb i r x from fun _ _ => rfl]
  exact h i (by omega) (by omega) (by omega) (by omega)

/-- **General relabelling.** Two honest views agree when the two oracles agree
on internal-vertex inputs, map leaf inputs to leaf inputs pointwise, and the
salts agree at the opened positions. -/
theorem view_gen {vm : VerifierModel (basedInstance (BK (m := m) rc n sb fixed H₀)) (byteOracle κ)}
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨rc.at H, romLeaf H sb, n, fixed⟩)
    (hcoins : pm.ObliviousCoins)
    (H₁ H₂ : (byteOracle κ).Domain → (byteOracle κ).Range)
    (msg₁ msg₂ : Message (basedInstance (BK (m := m) rc n sb fixed H₀)))
    (c₁ c₂ : HidingVectorCommitment.Randomness (basedInstance (BK (m := m) rc n sb fixed H₀)).ck)
    (qs : Batch (basedInstance (BK (m := m) rc n sb fixed H₀)).length)
    (h_leaf : ∀ i (h1 : i < msg₁.toList.length) (h2 : i < msg₂.toList.length)
      (h3 : i < (c₁.toList : List (List.Vector Bool s)).length)
      (h4 : i < (c₂.toList : List (List.Vector Bool s)).length),
      H₁ (leafPt rc n sb i c₁.toList[i] msg₁.toList[i]) = H₂ (leafPt rc n sb i c₂.toList[i] msg₂.toList[i]))
    (h_int : ∀ t : Sep, t.level < rc.arities.length → ∀ bs, H₁ (t.bytes ++ bs) = H₂ (t.bytes ++ bs))
    (h_salt : ∀ j ∈ qs.val,
      (c₁.toList : List (List.Vector Bool s))[j.val]? = (c₂.toList : List (List.Vector Bool s))[j.val]?) :
    evalAt H₁ (pm.honest msg₁ c₁ qs) = evalAt H₂ (pm.honest msg₂ c₂ qs) := by
  rw [view_eq pm hck hcoins, view_eq pm hck hcoins]
  have hl₁ : msg₁.toList.length = n := Vector.length_toList
  have hl₂ : msg₂.toList.length = n := Vector.length_toList
  have hc₁ : (c₁.toList : List (List.Vector Bool s)).length = n := Vector.length_toList
  have hc₂ : (c₂.toList : List (List.Vector Bool s)).length = n := Vector.length_toList
  have hleaf := leafDigests_gen (rc := rc) (n := n) (sb := sb) H₁ H₂ msg₁.toList msg₂.toList
    c₁.toList c₂.toList (hl₁.trans hl₂.symm) (hc₁.trans hc₂.symm) h_leaf
  have hcong := rom_congr rc H₁ H₂ h_int
  have hval : ArkMc.values (c₁.toList : List (List.Vector Bool s))
      (indices (basedInstance (BK (m := m) rc n sb fixed H₀)) qs) =
      ArkMc.values (c₂.toList : List (List.Vector Bool s))
      (indices (basedInstance (BK (m := m) rc n sb fixed H₀)) qs) := by
    unfold ArkMc.values indices
    erw [List.filterMap_map, List.filterMap_map]
    exact List.filterMap_congr fun j hj => h_salt j hj
  simp only [commitBased, openBased, hl₁, hl₂]
  erw [hleaf, (hcong _).1, (hcong _).2, hval]

end Based

/-! ## A swap of two disjoint families of points -/

section Swap

variable {X : Type} (k : Nat) (a b : Nat → X)

/-- Exchange `a i` and `b i` for every `i < k`. -/
noncomputable def swapFn (x : X) : X := by
  classical
  exact if h : ∃ i, i < k ∧ x = a i then b h.choose
    else if h' : ∃ i, i < k ∧ x = b i then a h'.choose else x

variable {k a b}

theorem swapFn_a (hinj : ∀ i j, i < k → j < k → (a i = a j ∨ b i = b j ∨ a i = b j) → i = j)
    (i : Nat) (hi : i < k) : swapFn k a b (a i) = b i := by
  have h : ∃ j, j < k ∧ a i = a j := ⟨i, hi, rfl⟩
  unfold swapFn
  rw [dite_eq_left h]
  have := h.choose_spec
  rw [hinj _ _ this.1 hi (Or.inl this.2.symm)]

theorem swapFn_b (hinj : ∀ i j, i < k → j < k → (a i = a j ∨ b i = b j ∨ a i = b j) → i = j)
    (i : Nat) (hi : i < k) : swapFn k a b (b i) = a i := by
  unfold swapFn
  by_cases h : ∃ j, j < k ∧ b i = a j
  · rw [dite_eq_left h]
    have := h.choose_spec
    have e := hinj _ _ this.1 hi (Or.inr (Or.inr this.2.symm))
    rw [e]; rw [e] at this; exact this.2
  · rw [dite_eq_right h]
    have h' : ∃ j, j < k ∧ b i = b j := ⟨i, hi, rfl⟩
    rw [dite_eq_left h']
    have := h'.choose_spec
    rw [hinj _ _ this.1 hi (Or.inr (Or.inl this.2.symm))]

theorem swapFn_other (x : X) (h : ∀ i, i < k → x ≠ a i ∧ x ≠ b i) : swapFn k a b x = x := by
  unfold swapFn
  rw [dite_eq_right (fun ⟨i, hi, e⟩ => (h i hi).1 e), dite_eq_right (fun ⟨i, hi, e⟩ => (h i hi).2 e)]

theorem swapFn_invol (hinj : ∀ i j, i < k → j < k → (a i = a j ∨ b i = b j ∨ a i = b j) → i = j) :
    Function.Involutive (swapFn k a b) := by
  intro x
  by_cases ha : ∃ i, i < k ∧ x = a i
  · obtain ⟨i, hi, rfl⟩ := ha; rw [swapFn_a hinj i hi, swapFn_b hinj i hi]
  by_cases hb : ∃ i, i < k ∧ x = b i
  · obtain ⟨i, hi, rfl⟩ := hb; rw [swapFn_b hinj i hi, swapFn_a hinj i hi]
  have h : ∀ i, i < k → x ≠ a i ∧ x ≠ b i := fun i hi => ⟨fun e => ha ⟨i, hi, e⟩, fun e => hb ⟨i, hi, e⟩⟩
  rw [swapFn_other x h, swapFn_other x h]

end Swap

theorem leafPt_index {κ m s : Nat} (rc : RomConfig κ) (n : Nat) (sb : List.Vector Bool s → List UInt8)
    {i j : Nat} {r r' : List.Vector Bool s} {x x' : Vector UInt8 m}
    (h : leafPt rc n sb i r x = leafPt rc n sb j r' x') (hi : i < 256 ^ 8) (hj : j < 256 ^ 8) : i = j := by
  unfold leafPt at h
  simp only [List.append_assoc] at h
  exact le_inj hi hj (sep_bytes_parts (sep_prefix h)).2

theorem leafPt_ne_internal {κ m s : Nat} (rc : RomConfig κ) (n : Nat) (sb : List.Vector Bool s → List UInt8)
    (hd : rc.arities.length < 256 ^ 2) (t : Sep) (ht : t.level < rc.arities.length) (bs : List UInt8)
    (i : Nat) (r : List.Vector Bool s) (x : Vector UInt8 m) : t.bytes ++ bs ≠ leafPt rc n sb i r x := by
  intro h
  unfold leafPt at h
  simp only [List.append_assoc] at h
  have h2 : t.level = rc.arities.length := le_inj (by omega) hd (sep_bytes_parts (sep_prefix h)).1
  omega

end ArkMc.Equiv
