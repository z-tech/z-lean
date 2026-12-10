import VectorCommitment.Instances.ArkMc.Spec.Based

/-! # The based construction as a hiding vector commitment

The commitment randomness is the salt vector. The deterministic `commit` uses
one fixed salt everywhere (binding-only based mode, e.g. `Salt = Unit`).
-/
namespace ArkMc

open VCContract VectorCommitment

variable {α Sym Salt : Type} [DecidableEq α]

/-- Public parameters of a based instance. -/
structure BasedKey (α Sym Salt : Type) where
  cfg : Config α
  leaf : LeafHash α Sym Salt
  n : Nat
  fixed : Salt

def checkBased (k : BasedKey α Sym Salt) (cap : List α) (qs : List Nat) (xs : List Sym)
    (pf : List Salt × List (List α)) : Bool :=
  if qs.isEmpty then xs.isEmpty else verifyBased k.cfg k.leaf cap k.n qs xs pf.1 pf.2

inductive BasedScheme (k : BasedKey α Sym Salt) where | mk

instance {k : BasedKey α Sym Salt} : VectorCommitment (BasedScheme k) where
  Alphabet := Sym
  Index := Nat
  UniversalParams := BasedKey α Sym Salt
  CommitterKey := BasedKey α Sym Salt
  VerifierKey := BasedKey α Sym Salt
  Commitment := List α
  CommitmentState := List Salt × List (List α)
  Proof := List Salt × List (List α)
  setup _ _ _ := k
  trim pp _ _ := (pp, pp)
  commit k' msg := let r := commitBased k'.cfg k'.leaf msg (List.replicate msg.length k'.fixed); (r.1, r.2)
  «open» k' msg _ qs _ st := openBased k'.cfg k'.leaf msg st.1 qs
  check := checkBased

instance {k : BasedKey α Sym Salt} : HidingVectorCommitment (BasedScheme k) where
  Randomness k' := Vector Salt k'.n
  commit_hiding k' msg salts := let r := commitBased k'.cfg k'.leaf msg salts.toList; (r.1, r.2)

def basedInstance (k : BasedKey α Sym Salt) : Instance (BasedScheme k) where
  ck := k
  vk := k
  length := k.n
  index := Fin.val
  index_injective := Fin.val_injective

/-- **Completeness** of the based scheme for every salt vector, in the
contract's sense. -/
theorem hidingComplete (k : BasedKey α Sym Salt) (hv : k.cfg.valid k.n = true) :
    HidingComplete (basedInstance k) := by
  intro msg qs salts
  change checkBased k (commitBased k.cfg k.leaf msg.toList salts.toList).1 (qs.val.map Fin.val)
    (qs.val.map msg.get) (openBased k.cfg k.leaf msg.toList salts.toList (qs.val.map Fin.val)) = true
  have hlen : msg.toList.length = k.n := Vector.length_toList
  have hsl : salts.toList.length = k.n := Vector.length_toList
  unfold checkBased
  split_ifs with he
  · simp only [List.isEmpty_iff, List.map_eq_nil_iff] at he
    simp [he]
  · rw [values_map]
    have hne : qs.val.map Fin.val ≠ [] := by simpa using he
    have hs : (qs.val.map Fin.val).Pairwise (· < ·) := by
      rw [List.pairwise_map]; exact qs.property.imp fun h => h
    have hr : ∀ q ∈ qs.val.map Fin.val, q < msg.toList.length := by
      intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      rw [hlen]; exact i.isLt
    have h := complete_based k.cfg k.leaf msg.toList salts.toList (hlen.trans hsl.symm)
      (qs.val.map Fin.val) (by rw [hlen]; exact hv) hne hs hr
    rw [hlen] at h
    exact h

/-- Vectors related by `HEq` have equal lists once their lengths are equal. -/
theorem toList_eq_of_heq {β : Type} {a b : Nat} {x : Vector β a} {y : Vector β b}
    (hab : a = b) (h : HEq x y) : x.toList = y.toList := by
  subst hab; cases h; rfl

/-- For a based instance, oblivious coins keep the salt list: the key under
every oracle has the same length as the reference key by `hn`. -/
theorem coins_toList_of_oblivious {k : BasedKey α Sym Salt} {σ : OracleSpec}
    {vm : VerifierModel (basedInstance k) σ} (pm : ProverModel _ vm)
    (hn : ∀ H, (pm.ckAt H).n = k.n) (hcoins : pm.ObliviousCoins) :
    ∀ H c, (pm.coinsAt H c).toList = c.toList := fun H c =>
  toList_eq_of_heq (hn H) (hcoins H c)

end ArkMc
