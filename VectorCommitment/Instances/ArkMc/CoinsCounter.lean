import VectorCommitment.Instances.ArkMc.Security
import VectorCommitment.Properties.Probability.LazyOracle

/-! # `privacy_rom'` needs `hcoins`

`ProverModel.coinsAt H` must agree with the coins only at the reference oracle
`H₀`; elsewhere it is unconstrained. Without `hcoins` the following model is
faithful: `coinsAt H c := if H z = H₀ z then c else fixedSalts` for a point
`z` that is no leaf input. Its honest program queries `z` and commits with the
resulting salts. Under the lazy oracle `H z ≠ H₀ z` with probability
`1 - 2^-κ`, and then the salts are the public `fixedSalts`.

The instance (the one of `Equiv.Counter` in `Equivocation.lean`, rebuilt here so
that this file depends on `Security.lean` only): one symbol (`n = 1`, `m = 1`),
no internal level (the leaf digest is the cap, so `vertexCount = 0`), cap width
1, `s = 2`, `κ = 8`. It satisfies every other hypothesis of `privacy_rom'`,
`hfit` included. The batch is empty, so the simulator sees nothing and its
output is the same for every message. The observer (`q = 1`) queries the leaf
input of `x₀` with the fixed salt and compares the answer with the cap:

* for the message `x₀` it accepts with probability `≥ 1 - 2^-8`;
* for `x₁` its query is fresh, so it accepts with probability `2^-8`.

The claimed error is `n·q/2^s + V·q/2^κ = 1/4`, but privacy would give
`1 - 2^-8 ≤ 2^-8 + 2·(1/4)`. -/

namespace ArkMc.CoinsCounter

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

/-! ## The instance -/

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

/-- Query a list of points, in order. -/
def queryList : List (byteOracle 8).Domain → AdaptiveComp (byteOracle 8) (List (byteOracle 8).Range)
  | [] => AdaptiveComp.ret []
  | d :: ds => AdaptiveComp.call d fun h => (queryList ds).bind fun hs => AdaptiveComp.ret (h :: hs)

theorem evalAt_bind' {β γ : Type} (H : (byteOracle 8).Domain → (byteOracle 8).Range)
    (c : AdaptiveComp (byteOracle 8) β) (f : β → AdaptiveComp (byteOracle 8) γ) :
    evalAt H (c.bind f) = evalAt H (f (evalAt H c)) :=
  evalAt_bind H c f

theorem evalAt_queryList (H : (byteOracle 8).Domain → (byteOracle 8).Range) :
    ∀ ds : List (byteOracle 8).Domain, evalAt H (queryList ds) = ds.map H
  | [] => rfl
  | d :: ds => by
    change evalAt H ((queryList ds).bind fun hs => AdaptiveComp.ret (H d :: hs)) = _
    rw [evalAt_bind', evalAt_queryList H ds]
    rfl

/-- The canonical verifier: query the opened leaves, then verify. -/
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

/-- The honest model with oracle-independent coins (it satisfies `hcoins`). -/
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
    simp [coinsV, evalAt, commitBased, openBased, commit, commitUp, openProof, openUp, leafDigests,
      Config.plan, Config.depth, RomConfig.at, rEx, romLeaf, leafIn, Config.sep]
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

/-! ## The oracle-dependent coins -/

/-- The point the honest program queries first; no leaf input. -/
def zPt : List UInt8 := []

/-- The fixed salts as a coin vector. -/
def fixC : HidingVectorCommitment.Randomness IEx.ck := (#v[fixedEx] : Vector Salt 1)

/-- The coins under an oracle answering `h` at `zPt`. -/
def sel (h : Digest 8) (c : HidingVectorCommitment.Randomness IEx.ck) :
    HidingVectorCommitment.Randomness IEx.ck :=
  if h = H₀ zPt then c else fixC

/-- **The counterexample model.** Faithful, with uniform honest coins and the
right keys, but `coinsAt H c = fixC` unless `H zPt = H₀ zPt`. -/
noncomputable def pmCoins : ProverModel IEx vmEx where
  ckAt H := keyAt H
  reference_eq := rfl
  coinsAt H c := sel (H zPt) c
  coins_reference _ := if_pos rfl
  honestCoins := pmEx.honestCoins
  honest msg coins qs := AdaptiveComp.call zPt fun h => pmEx.honest msg (sel h coins) qs
  faithful H msg coins qs := pmEx.faithful H msg (sel (H zPt) coins) qs

theorem huniform : ∀ a b, pmCoins.honestCoins a = pmCoins.honestCoins b := fun a b => by
  change pmEx.honestCoins a = pmEx.honestCoins b
  rw [honestCoins_apply, honestCoins_apply]

/-- `hcoins` indeed fails. -/
theorem not_hcoins : ¬ ∀ H c, (pmCoins.coinsAt H c).toList = c.toList := by
  intro h
  let c0 : HidingVectorCommitment.Randomness IEx.ck := (#v[List.Vector.replicate 2 true] : Vector Salt 1)
  have key := h (fun _ => List.Vector.replicate 8 true) c0
  have hne : (List.Vector.replicate 8 true : Digest 8) ≠ List.Vector.replicate 8 false := by
    intro e; have := congrArg List.Vector.head e; simp at this
  have hne2 : (List.Vector.replicate 2 false : Salt) ≠ List.Vector.replicate 2 true := by
    intro e; have := congrArg List.Vector.head e; simp at this
  have hs : pmCoins.coinsAt (fun _ => List.Vector.replicate 8 true) c0 = fixC :=
    if_neg (c := (List.Vector.replicate 8 true : Digest 8) = List.Vector.replicate 8 false) (t := c0) hne
  rw [hs] at key
  have := congrArg List.head? key
  change some fixedEx = some (List.Vector.replicate 2 true) at this
  exact hne2 (Option.some.inj this)

/-! ## The experiment -/

/-- The observer: recompute the leaf of `x₀` under the fixed salt and compare
with the cap (one oracle call). -/
def obs (v : View (BasedScheme (keyAt H₀))) : AdaptiveComp (byteOracle 8) Bool :=
  AdaptiveComp.call (leafIn 0 #v[0] fixedEx) fun (h : Digest 8) =>
    AdaptiveComp.ret (decide (v.1.head? = some h))

theorem within_obs (v : View (BasedScheme (keyAt H₀))) : Within 1 (obs v) :=
  fun _ => trivial

def qsE : Batch IEx.length := ⟨[], List.Pairwise.nil⟩

def msgOf (x : Sym) : Message IEx := #v[x]

def x₀ : Sym := #v[0]
def x₁ : Sym := #v[1]

theorem card_salt : Fintype.card Salt = 4 := by simp [card_vector]
theorem card_range : Fintype.card (byteOracle 8).Range = 256 := by
  change Fintype.card (List.Vector Bool 8) = 256
  simp [card_vector]

section Generic

variable {σ : OracleSpec}

theorem lookup_append (L : QueryLog σ) (d : σ.Domain) (r : σ.Range) (x : σ.Domain) :
    (L.append d r).lookup x = if d = x then some r else L.lookup x := by
  by_cases h : d = x
  · subst h; simp [QueryLog.lookup, QueryLog.append]
  · simp [QueryLog.lookup, QueryLog.append, h]

theorem run_call_of_some {α : Type} {d : σ.Domain} {k : σ.Range → AdaptiveComp σ α}
    {L : QueryLog σ} {r : σ.Range} (h : L.lookup d = some r) : (call d k).run L = (k r).run L := by
  rw [run, h]

theorem run_call_of_none {α : Type} {d : σ.Domain} {k : σ.Range → AdaptiveComp σ α}
    {L : QueryLog σ} (h : L.lookup d = none) :
    (call d k).run L = (uniformAnswer σ.Range).bind fun r => (k r).run (L.append d r) := by
  rw [run, h]

/-- Two queries `P`, `Q` fresh in `L`; accept iff the answers agree (`f` decides equality). -/
theorem two_step (f : σ.Range → σ.Range → Bool) (hf : ∀ a b, f a b = true ↔ a = b)
    (L : QueryLog σ) (P Q : σ.Domain) (hP : L.lookup P = none) (hQ : L.lookup Q = none) :
    ((AdaptiveComp.call P fun (d : σ.Range) =>
      AdaptiveComp.call Q fun (h' : σ.Range) => AdaptiveComp.ret (f d h')).run L).map
        Prod.fst true = if P = Q then 1 else (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
  rw [run_call_of_none hP, PMF.map_bind, PMF.bind_apply]
  by_cases hPQ : P = Q
  · subst hPQ
    rw [if_pos rfl]
    have : ∀ d : σ.Range, ((AdaptiveComp.run (AdaptiveComp.call P
        fun (h' : σ.Range) => AdaptiveComp.ret (f d h')) (L.append P d)).map
          Prod.fst) true = 1 := by
      intro d
      rw [run_call_of_some (show (L.append P d).lookup P = some d by
        rw [lookup_append, if_pos rfl])]
      simp [PMF.pure_map, (hf d d).mpr rfl]
    simp_rw [this, mul_one]
    exact (uniformAnswer _).tsum_coe
  · rw [if_neg hPQ]
    have : ∀ d : σ.Range, ((AdaptiveComp.run (AdaptiveComp.call Q
        fun (h' : σ.Range) => AdaptiveComp.ret (f d h')) (L.append P d)).map
          Prod.fst) true = (Fintype.card σ.Range : ℝ≥0∞)⁻¹ := by
      intro d
      rw [run_call_of_none (show (L.append P d).lookup Q = none by
        rw [lookup_append, if_neg hPQ, hQ]), PMF.map_bind, PMF.bind_apply]
      simp only [AdaptiveComp.run_ret, PMF.pure_map, PMF.pure_apply]
      rw [tsum_eq_single d]
      · simp [(hf d d).mpr rfl, uniformAnswer_apply]
      · intro b hb
        have : f d b = false := by
          cases h : f d b
          · rfl
          · exact absurd ((hf d b).mp h).symm hb
        simp [this]
    simp_rw [this, ENNReal.tsum_mul_right, (uniformAnswer _).tsum_coe, one_mul]

/-- A first fresh query `z`, then the two-query test, with `P` depending on
the first answer and neither `P` nor `Q` equal to `z`. -/
theorem three_step (f : σ.Range → σ.Range → Bool) (hf : ∀ a b, f a b = true ↔ a = b)
    (z Q : σ.Domain) (P : σ.Range → σ.Domain) (hP : ∀ h, P h ≠ z) (hQ : Q ≠ z) :
    AdaptiveComp.simulateQ (AdaptiveComp.call z fun h => AdaptiveComp.call (P h)
        fun (d : σ.Range) => AdaptiveComp.call Q fun (h' : σ.Range) => AdaptiveComp.ret (f d h')) true =
      ∑' h, uniformAnswer σ.Range h *
        (if P h = Q then 1 else (Fintype.card σ.Range : ℝ≥0∞)⁻¹) := by
  unfold AdaptiveComp.simulateQ
  rw [run_call_of_none (QueryLog.lookup_empty _), PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun h => ?_
  congr 1
  refine two_step f hf _ _ _ ?_ ?_
  · rw [lookup_append, if_neg (Ne.symm (hP h))]; rfl
  · rw [lookup_append, if_neg (Ne.symm hQ)]; rfl

end Generic

theorem leafIn_ne_z (x : Sym) (r : Salt) : leafIn 0 x r ≠ zPt := by
  intro h
  have := congrArg List.length h
  simp [leafIn, zPt] at this

theorem leafIn_ne (r r' : Salt) : leafIn 0 x₀ r ≠ leafIn 0 x₁ r' := by
  intro h
  have := (List.append_inj' h (by simp [x₀, x₁])).2
  simp [x₀, x₁] at this

/-- The real experiment for one coin vector: the first query, then the leaf
query and the observer's query. -/
theorem real_coin (x : Sym) (c : HidingVectorCommitment.Randomness IEx.ck) :
    AdaptiveComp.simulateQ ((pmCoins.honest (msgOf x) c qsE).bind obs) true =
      ∑' h : Digest 8, uniformAnswer (Digest 8) h *
        (if leafIn 0 x (coinsV (sel h c))[0] = leafIn 0 x₀ fixedEx then 1 else (256 : ℝ≥0∞)⁻¹) := by
  have e : (pmCoins.honest (msgOf x) c qsE).bind obs =
      AdaptiveComp.call (spec := byteOracle 8) zPt fun h => AdaptiveComp.call (leafIn 0 x (coinsV (sel h c))[0])
        fun (d : Digest 8) => AdaptiveComp.call (leafIn 0 x₀ fixedEx) fun (h' : Digest 8) =>
          AdaptiveComp.ret (decide (some d = some h')) := rfl
  rw [e]
  have := three_step (σ := byteOracle 8) (fun (d h' : Digest 8) => decide (some d = some h'))
    (fun a b => by rw [decide_eq_true_iff]; exact Option.some_inj) zPt (leafIn 0 x₀ fixedEx) (fun h => leafIn 0 x (coinsV (sel h c))[0])
    (fun h => leafIn_ne_z _ _) (leafIn_ne_z _ _)
  rw [card_range] at this
  exact this

theorem real_x₁ :
    (pmCoins.honestCoins.bind fun c =>
      AdaptiveComp.simulateQ ((pmCoins.honest (msgOf x₁) c qsE).bind obs)) true = (256 : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply]
  have : ∀ c, AdaptiveComp.simulateQ ((pmCoins.honest (msgOf x₁) c qsE).bind obs) true =
      (256 : ℝ≥0∞)⁻¹ := by
    intro c
    rw [real_coin]
    simp_rw [if_neg (Ne.symm (leafIn_ne _ _)), ENNReal.tsum_mul_right, (uniformAnswer _).tsum_coe,
      one_mul]
  simp_rw [this, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem real_x₀ :
    1 ≤ (pmCoins.honestCoins.bind fun c =>
      AdaptiveComp.simulateQ ((pmCoins.honest (msgOf x₀) c qsE).bind obs)) true + (256 : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply]
  have hc : ∀ c, 1 ≤ AdaptiveComp.simulateQ ((pmCoins.honest (msgOf x₀) c qsE).bind obs) true +
      (256 : ℝ≥0∞)⁻¹ := by
    intro c
    rw [real_coin]
    have hu : (256 : ℝ≥0∞)⁻¹ = ∑' h : Digest 8, uniformAnswer (Digest 8) h *
        (if h = H₀ zPt then 1 else 0) := by
      rw [tsum_eq_single (H₀ zPt) (fun b hb => by rw [if_neg hb, mul_zero])]
      simp [uniformAnswer_apply]
    rw [hu, ← ENNReal.tsum_add]
    calc (1 : ℝ≥0∞) = ∑' h : Digest 8, uniformAnswer (Digest 8) h * 1 := by
          simp_rw [mul_one]; exact (uniformAnswer _).tsum_coe.symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun h => by
          rw [← mul_add]
          gcongr
          by_cases hh : h = H₀ zPt
          · rw [if_pos hh]; exact le_add_self
          · rw [if_neg hh, add_zero, if_pos]
            simp [sel, hh, coinsV, fixC, x₀]
  calc (1 : ℝ≥0∞) = ∑' c, pmCoins.honestCoins c * 1 := by
        simp_rw [mul_one]; exact pmCoins.honestCoins.tsum_coe.symm
    _ ≤ ∑' c, pmCoins.honestCoins c *
          (AdaptiveComp.simulateQ ((pmCoins.honest (msgOf x₀) c qsE).bind obs) true + (256 : ℝ≥0∞)⁻¹) :=
        ENNReal.tsum_le_tsum fun c => by gcongr; exact hc c
    _ = _ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem vertexCount_zero : (rEx.at H₀).vertexCount 1 = 0 := by
  simp [Config.vertexCount, Config.plan, Config.depth, RomConfig.at, rEx]

/-- **The counterexample.** For the model `pmCoins` (one symbol, no internal
level, `s = 2`, `κ = 8`), with `q = 1`, no simulator achieves the error
`n·q/2^s + V·q/2^κ = 1/4 + 0` of `privacy_rom'`. -/
theorem not_privacy :
    ¬ SelectiveOpeningPrivacy pmCoins 1 (((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 +
      ((rEx.at H₀).vertexCount 1 * (1 : Nat) : ℝ≥0∞) / 2 ^ 8) := by
  rintro ⟨sim, h⟩
  rw [vertexCount_zero] at h
  have h0 := (h (msgOf x₀) qsE obs within_obs).1
  have h1 := (h (msgOf x₁) qsE obs within_obs).2
  rw [real_x₁] at h1
  have hv : VCContract.values (msgOf x₁) qsE = VCContract.values (msgOf x₀) qsE := rfl
  rw [hv] at h1
  have h2 := real_x₀.trans (add_le_add (h0.trans (add_le_add h1 le_rfl)) (le_refl (256 : ℝ≥0∞)⁻¹))
  have e : (256 : ℝ≥0∞)⁻¹ + (((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 +
      ((0 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 8) + (((1 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 2 +
      ((0 : Nat) * (1 : Nat) : ℝ≥0∞) / 2 ^ 8) + (256 : ℝ≥0∞)⁻¹ =
      ((256⁻¹ + 1 / 2 ^ 2 + 1 / 2 ^ 2 + 256⁻¹ : NNReal) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_div (by norm_num),
      ENNReal.coe_inv (by norm_num)]
    norm_num
  rw [e, show (1 : ℝ≥0∞) = ((1 : NNReal) : ℝ≥0∞) from rfl, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at h2
  norm_num at h2

end ArkMc.CoinsCounter

namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

/-- **`privacy_rom'` without `hcoins` is false**: its statement with the
hypothesis `hcoins` removed (keeping `hfit` and everything else), universally
quantified, fails at the instance of `CoinsCounter` (`κ = 8`, `m = 1`, `s = 2`,
`n = 1`, no internal level, cap width 1, `q = 1`). -/
theorem privacy_rom_without_hcoins_false :
    ¬ (∀ (κ m s : Nat) (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
      (_hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ)
      (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
        BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (byteOracle κ))
      (_hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
      (pm : ProverModel _ vm) (_hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
      (_hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
      (_huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat),
      SelectiveOpeningPrivacy pm q
        ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ)) :=
  fun h => CoinsCounter.not_privacy (h 8 1 2 CoinsCounter.rEx 1 CoinsCounter.bitBytes
    CoinsCounter.bitBytes_injective CoinsCounter.fixedEx CoinsCounter.H₀ CoinsCounter.vmEx
    (fun _ => rfl) CoinsCounter.pmCoins (fun _ => rfl)
    ⟨by norm_num, by norm_num [CoinsCounter.rEx]⟩ CoinsCounter.huniform 1)

end ArkMc
