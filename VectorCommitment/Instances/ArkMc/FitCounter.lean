import VectorCommitment.Instances.ArkMc.Privacy
import VectorCommitment.Properties.Probability.LazyOracle

/-! # `privacy_rom'` needs `hfit`

`Sep.bytes` writes the vertex index in 8 bytes (`le 8`, i.e. modulo `2^64`) and
the level in 2. For `n ≥ 2^64 + 1` the leaves `0` and `2^64` therefore have the
same separator, and with equal salts and equal symbols the same oracle input,
hence the same digest. An observer with no oracle query compares the two leaf
digests: for a message with equal symbols there they are always equal, for a
message with different symbols there they are equal only when the oracle
collides. A simulator sees only the opened values, the same for both messages,
so it cannot match both; but the error of `privacy_rom'` at `q = 0` is `0`.

`FitCounter` instantiates this with `n = 2^64 + 1`, no internal level (the leaf
digests are the cap, as in `Equiv.Counter`), cap width `n`, salts of `s = 0`
bits (one salt value), `κ = 8`, the empty batch and `q = 0`. Every other
hypothesis of `privacy_rom'` holds, `hcoins` included. No vector of length
`2^64 + 1` is ever computed elementwise: only the entries `0` and `2^64` are
read, through `getElem?` lemmas.
-/

namespace ArkMc.FitCounter

open VCContract VectorCommitment AdaptiveComp VectorCommitment.Probability LazyOracle
open scoped ENNReal

/-! ## Oracle-program helpers -/

section Helpers

variable {σ : OracleSpec}

/-- Query a list of points, in order. -/
def queryList : List σ.Domain → AdaptiveComp σ (List σ.Range)
  | [] => AdaptiveComp.ret []
  | d :: ds => AdaptiveComp.call d fun h => (queryList ds).bind fun hs => AdaptiveComp.ret (h :: hs)

theorem evalAt_bind' {β γ : Type} (H : σ.Domain → σ.Range) (c : AdaptiveComp σ β)
    (f : β → AdaptiveComp σ γ) : evalAt H (c.bind f) = evalAt H (f (evalAt H c)) :=
  evalAt_bind H c f

theorem evalAt_queryList (H : σ.Domain → σ.Range) :
    ∀ ds : List σ.Domain, evalAt H (queryList ds) = ds.map H
  | [] => rfl
  | d :: ds => by
    change evalAt H ((queryList ds).bind fun hs => AdaptiveComp.ret (H d :: hs)) = _
    rw [evalAt_bind', evalAt_queryList H ds]
    rfl

/-- A program that is `true` under every fixed oracle is `true` with probability one. -/
theorem simulateQ_of_forall {c : AdaptiveComp σ Bool} (h : ∀ H, evalAt H c = true) :
    AdaptiveComp.simulateQ c = PMF.pure true := by
  rw [LazyOracle.simulateQ_congr (c' := AdaptiveComp.ret true) (fun H => h H)]
  simp [AdaptiveComp.simulateQ, PMF.pure_map]

/-- Two queries at distinct points, compared: `false` has positive probability. -/
theorem false_mem_support_call_call [DecidableEq σ.Range] {x y : σ.Domain} (hxy : x ≠ y)
    {u v : σ.Range} (huv : u ≠ v) :
    false ∈ (AdaptiveComp.simulateQ (AdaptiveComp.call x fun a =>
      AdaptiveComp.call y fun b => AdaptiveComp.ret (decide (a = b)))).support := by
  unfold AdaptiveComp.simulateQ
  rw [AdaptiveComp.run, QueryLog.lookup_empty]
  have hl : QueryLog.lookup (QueryLog.append QueryLog.empty x u) y = none := by
    simp [QueryLog.lookup, QueryLog.append, QueryLog.empty, hxy]
  rw [PMF.mem_support_map_iff]
  refine ⟨(false, QueryLog.append (QueryLog.append QueryLog.empty x u) y v), ?_, rfl⟩
  rw [PMF.mem_support_bind_iff]
  refine ⟨u, by simp, ?_⟩
  rw [AdaptiveComp.run, hl, PMF.mem_support_bind_iff]
  refine ⟨v, by simp, ?_⟩
  simp [AdaptiveComp.run, huv]

end Helpers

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

/-- The message length: one more than the index range of the separator. -/
abbrev N : Nat := 2 ^ 64 + 1

/-- `n = 2^64 + 1` leaves, no internal level (the leaf digests are the cap),
cap width `n`, `κ = 8`. -/
def rFit : RomConfig 8 where
  pid := zeroId
  sid := zeroId
  arities := []
  capWidth := N
  carry := fun _ => []
  enc := bitBytes
  width := 8
  enc_length := bitBytes_length
  enc_injective := bitBytes_injective

/-- Salts of `s = 0` bits: one salt value. -/
abbrev Salt := List.Vector Bool 0
abbrev Sym := Vector UInt8 1

def fixedF : Salt := List.Vector.nil
def H₀ : List UInt8 → Digest 8 := fun _ => List.Vector.replicate 8 false

abbrev keyAt (H : List UInt8 → Digest 8) : BasedKey (Digest 8) Sym Salt :=
  ⟨rFit.at H, romLeaf H bitBytes, N, fixedF⟩

abbrev IF := basedInstance (keyAt H₀)

instance : DecidableEq (byteOracle 8).Range := inferInstanceAs (DecidableEq (List.Vector Bool 8))

theorem at_eq (H H' : List UInt8 → Digest 8) : rFit.at H = rFit.at H' := rfl

/-- The leaf input of position `i`. -/
def leafIn (i : Nat) (x : Sym) (r : Salt) : (byteOracle 8).Domain :=
  ((rFit.at H₀).sep N 0 i 1).bytes ++ bitBytes r ++ x.toList

theorem salt_eq (a b : Salt) : a = b := by
  rw [List.Vector.eq_nil a, List.Vector.eq_nil b]

/-- **The wrap.** Leaves `0` and `2^64` have the same oracle input. -/
theorem leafIn_wrap (x : Sym) (r r' : Salt) : leafIn 0 x r = leafIn (2 ^ 64) x r' := by
  rw [salt_eq r r']
  show ((rFit.at H₀).sep N 0 0 1).bytes ++ bitBytes r' ++ x.toList =
    ((rFit.at H₀).sep N 0 (2 ^ 64) 1).bytes ++ bitBytes r' ++ x.toList
  simp only [Config.sep, Sep.bytes]
  rw [show le 8 (2 ^ 64) = le 8 0 by decide]

noncomputable def vmF : VerifierModel IF (byteOracle 8) where
  vkAt H := keyAt H
  reference := H₀
  reference_eq := rfl
  verify cm claim :=
    (queryList (((indices IF claim.qs).zip (claim.answers.toList.zip claim.proof.1)).map
      fun p => leafIn p.1 p.2.1 p.2.2)).bind fun hs =>
      AdaptiveComp.ret (if (indices IF claim.qs).isEmpty then claim.answers.toList.isEmpty else
        (claim.answers.toList.length == (indices IF claim.qs).length &&
          claim.proof.1.length == (indices IF claim.qs).length &&
          verify (rFit.at H₀) cm N (indices IF claim.qs) hs claim.proof.2))
  faithful H cm claim := by
    rw [evalAt_bind', evalAt_queryList]
    change _ = checkBased (keyAt H) cm _ _ _
    simp only [checkBased, verifyBased, queriedLeaves, evalAt]
    rw [at_eq H₀ H]
    erw [List.map_map]
    rfl

def coinsV (c : HidingVectorCommitment.Randomness IF.ck) : Vector Salt N := c

/-- The leaf inputs of a message under given salts. -/
def leafIns (msg : List Sym) (salts : List Salt) : List (byteOracle 8).Domain :=
  (msg.zip salts).zipIdx.map fun p => leafIn p.2 p.1.1 p.1.2

noncomputable def pmF : ProverModel IF vmF where
  ckAt H := keyAt H
  reference_eq := rfl
  coinsAt _ c := c
  coins_reference _ := rfl
  honestCoins := PMF.pure (Vector.replicate N fixedF)
  honest msg coins qs := (queryList (leafIns msg.toList (coinsV coins).toList)).bind fun hs =>
    AdaptiveComp.ret (hs, (ArkMc.values (coinsV coins).toList (indices IF qs), []))
  faithful H msg coins qs := by
    change _ = ((commitBased (rFit.at H) (romLeaf H bitBytes) msg.toList (coinsV coins).toList).1,
      openBased (rFit.at H) (romLeaf H bitBytes) msg.toList (coinsV coins).toList (indices IF qs))
    rw [evalAt_bind', evalAt_queryList]
    simp [evalAt, commitBased, openBased, commit, commitUp, openProof, openUp, leafDigests, leafIns,
      Config.plan, Config.depth, RomConfig.at, rFit, romLeaf, Config.sep]
    rfl

theorem hcoinsF : ∀ H c, (pmF.coinsAt H c).toList = c.toList := fun _ _ => rfl

theorem coins_eq (a b : HidingVectorCommitment.Randomness IF.ck) : a = b := by
  change Vector Salt N at a b
  exact Vector.ext fun i _ => salt_eq _ _

theorem huniformF : ∀ a b, pmF.honestCoins a = pmF.honestCoins b := fun a b => by
  rw [coins_eq a b]

/-! ## The distinguisher -/

/-- Are entries `0` and `2^64` equal? -/
def eqAt (l : List (byteOracle 8).Range) : Bool := decide (l[0]? = l[2 ^ 64]?)

/-- The query-free observer: are the cap entries `0` and `2^64` equal? -/
def obs (v : View (BasedScheme (keyAt H₀))) : AdaptiveComp (byteOracle 8) Bool :=
  AdaptiveComp.ret (eqAt v.1)

theorem within_obs (v : View (BasedScheme (keyAt H₀))) : Within 0 (obs v) := by simp only [obs, Within]

/-- The empty batch. -/
def qsE : Batch IF.length := ⟨[], List.Pairwise.nil⟩

def x₀ : Sym := #v[0]
def x₁ : Sym := #v[1]

/-- All symbols equal. -/
def msgA : Message IF := Vector.replicate N x₀
/-- Symbol `x₁` at position `0`, `x₀` elsewhere (in particular at `2^64`). -/
def msgB : Message IF := Vector.ofFn fun i => if i.val = 0 then x₁ else x₀

theorem msgA_getD (i : Nat) : msgA.toList.getD i x₀ = x₀ := by
  have e : msgA.toList = List.replicate N x₀ := Vector.toList_replicate
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem msgB_getD0 : msgB.toList.getD 0 x₀ = x₁ := by
  have h : 0 < IF.length := by show 0 < N; norm_num
  simp [msgB, List.getD_eq_getElem?_getD, h]

theorem msgB_getD1 : msgB.toList.getD (2 ^ 64) x₀ = x₀ := by
  have h : 18446744073709551616 < IF.length := by show 2 ^ 64 < N; norm_num
  simp [msgB, List.getD_eq_getElem?_getD, h]

theorem leafIns_getElem? (ms : List Sym) (cs : List Salt) (i : Nat) (h1 : i < ms.length)
    (h2 : i < cs.length) : (leafIns ms cs)[i]? = some (leafIn i (ms.getD i x₀) fixedF) := by
  have hl : i < (leafIns ms cs).length := by
    simp only [leafIns, List.length_map, List.length_zipIdx, List.length_zip]
    omega
  rw [List.getElem?_eq_getElem hl]
  simp only [leafIns, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, Nat.zero_add]
  rw [salt_eq cs[i] fixedF]

theorem evalAt_honest (H : (byteOracle 8).Domain → (byteOracle 8).Range) (msg : Message IF)
    (c : HidingVectorCommitment.Randomness IF.ck) (qs : Batch IF.length) :
    evalAt H (pmF.honest msg c qs) = (((leafIns msg.toList (coinsV c).toList).map H,
      (ArkMc.values (coinsV c).toList (indices IF qs), [])) : View (BasedScheme (keyAt H₀))) := by
  show evalAt H ((queryList _).bind _) = _
  rw [evalAt_bind', evalAt_queryList]
  rfl

theorem evalAt_real (H : (byteOracle 8).Domain → (byteOracle 8).Range) (msg : Message IF) (c : HidingVectorCommitment.Randomness IF.ck) :
    evalAt H ((pmF.honest msg c qsE).bind obs) =
      decide (H (leafIn 0 (msg.toList.getD 0 x₀) fixedF) =
        H (leafIn (2 ^ 64) (msg.toList.getD (2 ^ 64) x₀) fixedF)) := by
  have hm : msg.toList.length = N := Vector.length_toList
  have hc : (coinsV c).toList.length = N := Vector.length_toList
  refine (evalAt_bind' H _ obs).trans ?_
  refine (congrArg (fun v => evalAt H (obs v)) (evalAt_honest H msg c qsE)).trans ?_
  show eqAt ((leafIns msg.toList (coinsV c).toList).map H) = _
  unfold eqAt
  rw [List.getElem?_map, List.getElem?_map,
    leafIns_getElem? _ _ 0 (by rw [hm]; norm_num) (by rw [hc]; norm_num),
    leafIns_getElem? _ _ (2 ^ 64) (by rw [hm]; norm_num) (by rw [hc]; norm_num),
    Option.map_some, Option.map_some]
  exact decide_eq_decide.mpr Option.some_inj

theorem realA : (pmF.honestCoins.bind fun c =>
    AdaptiveComp.simulateQ ((pmF.honest msgA c qsE).bind obs)) true = 1 := by
  have : ∀ c, AdaptiveComp.simulateQ ((pmF.honest msgA c qsE).bind obs) = PMF.pure true := by
    intro c
    refine simulateQ_of_forall fun H => ?_
    rw [evalAt_real, msgA_getD, msgA_getD, leafIn_wrap x₀ fixedF fixedF]
    exact decide_eq_true rfl
  simp only [this, PMF.bind_const, PMF.pure_apply, ite_true]

theorem leafIn_ne (r r' : Salt) : leafIn 0 x₁ r ≠ leafIn (2 ^ 64) x₀ r' := by
  rw [← leafIn_wrap x₀ r' r', salt_eq r r']
  intro h
  change ((rFit.at H₀).sep N 0 0 1).bytes ++ bitBytes r' ++ x₁.toList =
    ((rFit.at H₀).sep N 0 0 1).bytes ++ bitBytes r' ++ x₀.toList at h
  have := (List.append_inj' h (by simp [x₀, x₁])).2
  simp [x₀, x₁] at this

theorem realB : (pmF.honestCoins.bind fun c =>
    AdaptiveComp.simulateQ ((pmF.honest msgB c qsE).bind obs)) true ≠ 1 := by
  set P := AdaptiveComp.simulateQ (AdaptiveComp.call (leafIn 0 x₁ fixedF)
    fun a => AdaptiveComp.call (leafIn (2 ^ 64) x₀ fixedF) fun b =>
      AdaptiveComp.ret (decide (a = b)))
  have : ∀ c, AdaptiveComp.simulateQ ((pmF.honest msgB c qsE).bind obs) = P := by
    intro c
    refine LazyOracle.simulateQ_congr fun H => ?_
    rw [evalAt_real, msgB_getD0, msgB_getD1]
    rfl
  simp only [this, PMF.bind_const]
  intro h1
  have hs := (PMF.apply_eq_one_iff P true).mp h1
  have hf := false_mem_support_call_call (leafIn_ne fixedF fixedF)
    (u := List.Vector.replicate 8 false) (v := List.Vector.replicate 8 true) (fun h => by
      have := congrArg List.Vector.toList h
      revert this; decide)
  rw [hs] at hf
  simp at hf

/-- **No simulator** achieves error `0` at `q = 0` for this instance. -/
theorem not_privacy : ¬ SelectiveOpeningPrivacy pmF 0 0 := by
  rintro ⟨sim, h⟩
  have hA := (h msgA qsE obs within_obs).1
  have hB := (h msgB qsE obs within_obs).2
  rw [realA, add_zero] at hA
  rw [add_zero] at hB
  have hv : VCContract.values msgA qsE = VCContract.values msgB qsE := by
    simp only [VCContract.values, qsE, List.map_nil]
  rw [hv] at hA
  exact realB (le_antisymm (PMF.coe_le_one _ _) (hA.trans hB))

/-- The same at the error `privacy_rom'` gives for `q = 0`. -/
theorem not_privacy_bound :
    ¬ SelectiveOpeningPrivacy pmF 0
      (((N : Nat) * (0 : Nat) : ℝ≥0∞) / 2 ^ 0 + ((rFit.at H₀).vertexCount N * (0 : Nat) : ℝ≥0∞) / 2 ^ 8) := by
  simp only [Nat.cast_zero, mul_zero, ENNReal.zero_div, add_zero]
  exact not_privacy

end ArkMc.FitCounter

namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

/-- **`privacy_rom'` without `hfit` is false.** Its statement with the
hypothesis `hfit : n < 256^8 ∧ r.arities.length < 256^2` removed, universally
quantified, fails at `FitCounter` (`κ = 8`, `m = 1`, `s = 0`, `n = 2^64 + 1`,
no internal level, `q = 0`): the leaves `0` and `2^64` share their separator. -/
theorem privacy_rom_without_hfit_false :
    ¬ (∀ (κ m s : Nat) (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
      (_hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ)
      (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
        BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (byteOracle κ))
      (_hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
      (pm : ProverModel _ vm) (_hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
      (_hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
      (_huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat),
      SelectiveOpeningPrivacy pm q
        ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ)) :=
  fun h => FitCounter.not_privacy_bound (h 8 1 0 FitCounter.rFit FitCounter.N FitCounter.bitBytes
    FitCounter.bitBytes_injective FitCounter.fixedF FitCounter.H₀ FitCounter.vmF (fun _ => rfl)
    FitCounter.pmF (fun _ => rfl) FitCounter.hcoinsF FitCounter.huniformF 0)

end ArkMc
