import VectorCommitment.Instances.ArkMc.Hiding.EquivocationTree

/-! # Equivocation of the based construction

## `equivocation_rom` is false

`Equivocation` (Security.lean) uses the lazy random oracle with **no
programming**. The simulator is a distribution over oracle programs. It may
query the oracle as much as it likes but cannot choose answers, and the
observer then queries the same oracle. The simulator must fix the cap `C`
before it learns the values. To open to a value `x` it needs salts and
siblings that verify against `C`. With no internal level (the leaf digests
are the cap) that means some salt `r` with `H(sep ‖ r ‖ x) = C`, and nothing
else is free.

Take two values `x₀ ≠ x₁`. Pre-sample the `2·2^s` leaf points (`presample`).
For every table, the commitment stage is the same program in both
experiments, and opening `xᵢ` is accepted only if `C ∈ {H(sep‖r‖xᵢ)}`. These
two sets are disjoint unless two pre-sampled points collide. So the two
acceptance probabilities sum to at most `1 + 2^{2s}/2^κ`
(`two_openings_le`), however much the simulator searches. The honest opening
is always accepted. Equivocation with error `ε` would therefore force
`2 - 2ε ≤ 1 + 2^{2s}/2^κ`.

`Counter` instantiates this with one symbol, no internal level, `s = 2`,
`κ = 8` and a one-call observer that recomputes the opened leaf and compares
it with the cap. The book's error is `n·q/2^s + V·q/2^κ = 1/4 + 0`, while the
two experiments sum to `≤ 1 + 1/16`. Then `2 - 1/2 ≤ 17/16` is false:
`Counter.not_equivocation`, and `equivocation_rom_false` refutes the
universally quantified statement, even with the extra hypotheses of
`privacy_rom'`.

The same argument works for any parameters with `ε < 1/2 - 2^{2s-κ-1}`, so it
covers every realistic choice. With internal levels the free sibling digests
help the simulator but do not save the statement. For example, a batch that
opens every position leaves no free sibling, and only `2^{sn}` salt choices
remain against the fixed `κ`-bit cap.

The book's proof conditions "the hidden labels" on the cap. That is oracle
programming.
-/

namespace ArkMc.Equiv

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

variable {σ : OracleSpec} {α : Type}

/-! ## The counterexample -/

namespace Counter

/-- Bits as bytes, one byte per bit. -/
def bitBytes {k : Nat} (v : List.Vector Bool k) : List UInt8 := v.toList.map fun b => if b then 1 else 0

theorem bitBytes_length {k : Nat} (v : List.Vector Bool k) : (bitBytes v).length = k := by
  simp [bitBytes]

theorem bitBytes_injective {k : Nat} : Function.Injective (bitBytes (k := k)) := by
  intro u v h
  apply List.Vector.toList_injective
  refine (List.map_injective_iff.mpr ?_) h
  intro a b hab; cases a <;> cases b <;> simp_all

def zeroId : Id := Vector.replicate 32 0

/-- One leaf, no internal level (the leaf digest is the cap), `κ = 8`. -/
def rEx : RomConfig 8 where
  pid := zeroId
  sid := zeroId
  arities := []
  capWidth := 1
  carry := fun _ => []
  enc := bitBytes
  width := 8
  enc_length := bitBytes_length
  enc_injective := bitBytes_injective

abbrev Salt := List.Vector Bool 2
abbrev Sym := Vector UInt8 1

def fixedEx : Salt := List.Vector.replicate 2 false
def H₀ : List UInt8 → Digest 8 := fun _ => List.Vector.replicate 8 false

abbrev keyAt (H : List UInt8 → Digest 8) : BasedKey (Digest 8) Sym Salt :=
  ⟨rEx.at H, romLeaf H bitBytes, 1, fixedEx⟩

abbrev IEx := basedInstance (keyAt H₀)

theorem at_eq (H H' : List UInt8 → Digest 8) : rEx.at H = rEx.at H' := rfl

/-- The leaf input of position `i`. -/
def leafIn (i : Nat) (x : Sym) (r : Salt) : List UInt8 :=
  ((rEx.at H₀).sep 1 0 i 1).bytes ++ bitBytes r ++ x.toList

noncomputable def vmEx : VerifierModel IEx (byteOracle 8) where
  vkAt H := keyAt H
  reference := H₀
  reference_eq := rfl
  verify cm claim :=
    (queryList (((indices IEx claim.qs).zip (claim.answers.toList.zip claim.proof.1)).map
      fun p => leafIn p.1 p.2.1 p.2.2)).bind fun hs =>
      AdaptiveComp.ret (if (indices IEx claim.qs).isEmpty then claim.answers.toList.isEmpty else
        (claim.answers.toList.length == (indices IEx claim.qs).length &&
          claim.proof.1.length == (indices IEx claim.qs).length &&
          verify (rEx.at H₀) cm 1 (indices IEx claim.qs) hs claim.proof.2))
  faithful H cm claim := by
    rw [evalAt_bind', evalAt_queryList]
    change _ = checkBased (keyAt H) cm _ _ _
    simp only [checkBased, verifyBased, queriedLeaves, evalAt]
    rw [at_eq H₀ H]
    erw [List.map_map]
    rfl

def coinsV (c : HidingVectorCommitment.Randomness IEx.ck) : Vector Salt 1 := c

noncomputable def pmEx : ProverModel IEx vmEx where
  ckAt H := keyAt H
  reference_eq := rfl
  coinsAt _ c := c
  coins_reference _ := rfl
  honestCoins := (uniformAnswer Salt).map fun r => #v[r]
  honest msg coins qs := AdaptiveComp.call (leafIn 0 msg[0] (coinsV coins)[0]) fun h =>
    AdaptiveComp.ret ([h], (ArkMc.values (coinsV coins).toList (indices IEx qs), []))
  faithful H msg coins qs := by
    change _ = ((commitBased (rEx.at H) (romLeaf H bitBytes) msg.toList (coinsV coins).toList).1,
      openBased (rEx.at H) (romLeaf H bitBytes) msg.toList (coinsV coins).toList (indices IEx qs))
    obtain ⟨⟨lm⟩, hlm⟩ := msg
    obtain ⟨⟨lc⟩, hlc⟩ := coins
    obtain ⟨x, rfl⟩ : ∃ x, lm = [x] := List.length_eq_one_iff.mp hlm
    obtain ⟨r, rfl⟩ : ∃ r, lc = [r] := List.length_eq_one_iff.mp hlc
    simp [coinsV, evalAt, commitBased, openBased, commit, commitUp, openProof, openUp, leafDigests, Config.plan,
      Config.depth, RomConfig.at, rEx, romLeaf, leafIn, Config.sep]
    rfl

theorem honestCoins_apply (a : HidingVectorCommitment.Randomness IEx.ck) :
    pmEx.honestCoins a = (Fintype.card Salt : ℝ≥0∞)⁻¹ := by
  change ((uniformAnswer Salt).map fun r => (#v[r] : Vector Salt 1)) (coinsV a) = _
  rw [PMF.map_apply, tsum_eq_single (coinsV a)[0]]
  · have : coinsV a = #v[(coinsV a)[0]] := by
      obtain ⟨⟨l⟩, hl⟩ := coinsV a
      obtain ⟨x, rfl⟩ : ∃ x, l = [x] := List.length_eq_one_iff.mp hl
      rfl
    rw [ite_eq_left this, uniformAnswer_apply]
  · intro r hr
    rw [ite_eq_right]
    rintro h
    apply hr
    rw [h]; rfl

theorem huniformEx : ∀ a b, pmEx.honestCoins a = pmEx.honestCoins b := fun a b => by
  rw [honestCoins_apply, honestCoins_apply]

/-- The observer: recompute the opened leaf from the revealed salt and compare
with the cap (the leaf part of verification; one oracle call). -/
def obs (x : Sym) (v : View (BasedScheme (keyAt H₀))) : AdaptiveComp (byteOracle 8) Bool :=
  AdaptiveComp.call (leafIn 0 x (v.2.1.headD fixedEx)) fun (h : Digest 8) =>
    AdaptiveComp.ret (decide (v.1.head? = some h))

theorem within_obs (x : Sym) (v : View (BasedScheme (keyAt H₀))) : Within 1 (obs x v) :=
  fun _ => trivial

def qs0 : Batch IEx.length := ⟨[⟨0, show 0 < 1 from Nat.one_pos⟩], List.pairwise_singleton _ _⟩

def msgOf (x : Sym) : Message IEx := #v[x]

/-- The honest commitment and opening always pass the observer. -/
theorem real_eq_one (x : Sym) :
    (pmEx.honestCoins.bind fun c =>
      AdaptiveComp.simulateQ ((pmEx.honest (msgOf x) c qs0).bind (obs x))) true = 1 := by
  have : ∀ c, AdaptiveComp.simulateQ ((pmEx.honest (msgOf x) c qs0).bind (obs x)) = PMF.pure true := by
    intro c
    have e : (pmEx.honest (msgOf x) c qs0).bind (obs x) =
        AdaptiveComp.call (leafIn 0 x (coinsV c)[0]) fun (h : Digest 8) =>
          AdaptiveComp.call (leafIn 0 x (coinsV c)[0]) fun (h' : Digest 8) =>
            AdaptiveComp.ret (decide (some h = some h')) := by
      obtain ⟨⟨lc⟩, hlc⟩ := c
      obtain ⟨r, rfl⟩ : ∃ r, lc = [r] := List.length_eq_one_iff.mp hlc
      rfl
    rw [e]
    refine (simulateQ_call_call (σ := byteOracle 8) _ (fun (h h' : Digest 8) => decide (some h = some h'))).trans ?_
    simp only [decide_true]
    exact PMF.map_const _ _
  simp only [this, PMF.bind_const, PMF.pure_apply, ite_true]

theorem card_salt : Fintype.card Salt = 4 := by simp [card_vector]
theorem card_range : Fintype.card (byteOracle 8).Range = 256 := by
  change Fintype.card (List.Vector Bool 8) = 256
  simp [card_vector]

def x₀ : Sym := #v[0]
def x₁ : Sym := #v[1]

theorem leafIn_ne (r r' : Salt) : leafIn 0 x₀ r ≠ leafIn 0 x₁ r' := by
  intro h
  have := (List.append_inj' h (by simp [x₀, x₁])).2
  simp [x₀, x₁] at this

theorem leafIn_injective (x : Sym) : Function.Injective (leafIn 0 x) := by
  intro r r' h
  have h1 := (List.append_inj' h rfl).1
  exact bitBytes_injective (List.append_cancel_left h1)

/-- **The counterexample.** For one leaf, no internal level, `s = 2`, `κ = 8`,
`q = 1`, no simulator achieves the claimed equivocation error
`n·q/2^s + V·q/2^κ = 1/4 + 1/256`. -/
theorem not_equivocation :
    ¬ Equivocation pmEx 1 (((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 +
      ((rEx.at H₀).vertexCount 1 * (1 : Nat) : ℝ≥0∞) / 2 ^ 8) := by
  rintro ⟨S, sc, so, h⟩
  have hV : (rEx.at H₀).vertexCount 1 = 0 := by
    simp [Config.vertexCount, Config.plan, Config.depth, RomConfig.at, rEx]
  rw [hV] at h
  have h0 := h (msgOf x₀) qs0 (obs x₀) (within_obs x₀)
  have h1 := h (msgOf x₁) qs0 (obs x₁) (within_obs x₁)
  dsimp only at h0 h1
  rw [real_eq_one] at h0 h1
  obtain ⟨h0, -⟩ := h0
  obtain ⟨h1, -⟩ := h1
  set ds : List (List UInt8) :=
    (Finset.univ.toList.map (leafIn 0 x₀)) ++ (Finset.univ.toList.map (leafIn 0 x₁))
  have hnd : ds.Nodup := by
    refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map (leafIn_injective _),
      (Finset.nodup_toList _).map (leafIn_injective _), ?_⟩
    intro a ha b hb
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r', -, rfl⟩ := List.mem_map.mp hb
    exact leafIn_ne r r'
  have hsum := fun prog => two_openings_le (σ := byteOracle 8) (leafIn 0 x₀) (leafIn 0 x₁) ds hnd
    (fun r => List.mem_append_left _ (List.mem_map.mpr ⟨r, by simp, rfl⟩))
    (fun r => List.mem_append_right _ (List.mem_map.mpr ⟨r, by simp, rfl⟩))
    leafIn_ne (fun (cap : List (Digest 8)) (h : Digest 8) => decide (cap.head? = some h))
    (fun c a b ha hb => by simp at ha hb; exact Option.some.inj (ha.symm.trans hb)) (fun pf : Proof (BasedScheme (keyAt H₀)) => pf.1.headD fixedEx) prog
    (fun st => so st qs0 (VCContract.values (msgOf x₀) qs0)) (fun st => so st qs0 (VCContract.values (msgOf x₁) qs0))
  rw [card_salt, card_range] at hsum
  have htot : (sc.bind fun prog => AdaptiveComp.simulateQ
        ((prog.bind fun p => (so p.2 qs0 (VCContract.values (msgOf x₀) qs0)).bind fun pf =>
          AdaptiveComp.ret (p.1, pf)).bind (obs x₀))) true +
      (sc.bind fun prog => AdaptiveComp.simulateQ
        ((prog.bind fun p => (so p.2 qs0 (VCContract.values (msgOf x₁) qs0)).bind fun pf =>
          AdaptiveComp.ret (p.1, pf)).bind (obs x₁))) true ≤
      1 + ((4 : Nat) : ℝ≥0∞) ^ 2 * ((256 : Nat) : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
    calc _ ≤ ∑' prog, sc prog * (1 + ((4 : Nat) : ℝ≥0∞) ^ 2 * ((256 : Nat) : ℝ≥0∞)⁻¹) :=
          ENNReal.tsum_le_tsum fun prog => by
            rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ zero_le; exact hsum prog
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h2 := add_le_add h0 h1
  rw [add_add_add_comm] at h2
  have h3 := h2.trans (add_le_add htot le_rfl)
  have e : (1 + ((4 : Nat) : ℝ≥0∞) ^ 2 * ((256 : Nat) : ℝ≥0∞)⁻¹ +
      ((((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 + ((0 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 8) +
       (((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 + ((0 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 8))) =
      ((1 + 4^2 * 256⁻¹ + 2 * (1/2^2) : NNReal) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul,
      ENNReal.coe_div (by norm_num), ENNReal.coe_inv (by norm_num)]
    norm_num
    ring
  rw [e, show (1 : ℝ≥0∞) + 1 = ((2:NNReal):ℝ≥0∞) by norm_num, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at h3
  norm_num at h3

end Counter

/-- **`equivocation_rom` is false**, even with the extra hypotheses `hcoins`
and `hfit` of `privacy_rom'`: its statement, universally quantified, fails at
the instance of `Counter` (`κ = 8`, `m = 1`, `s = 2`, `n = 1`, no internal
level, `q = 1`). -/
theorem equivocation_rom_false :
    ¬ (∀ (κ m s : Nat) (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
      (_hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ)
      (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
        BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (byteOracle κ))
      (_hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
      (pm : ProverModel _ vm) (_hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
      (_hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
      (_hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
      (_huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat),
      Equivocation pm q ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ)) :=
  fun h => Counter.not_equivocation (h 8 1 2 Counter.rEx 1 Counter.bitBytes Counter.bitBytes_injective
    Counter.fixedEx Counter.H₀ Counter.vmEx (fun _ => rfl) Counter.pmEx (fun _ => rfl) (fun _ _ => rfl)
    ⟨by norm_num, by norm_num [Counter.rEx]⟩ Counter.huniformEx 1)

end ArkMc.Equiv
