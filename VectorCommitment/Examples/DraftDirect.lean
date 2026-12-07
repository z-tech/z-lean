import VectorCommitment.Src.Merkle.SeparatedForest
import VectorCommitment.Contract
import Mathlib.Data.List.Sort

/-! A one-level direct floorplan from the Merkle Commitment Draft. The symbols
are bytes, the adapter is identity, and the sole internal vertex hashes the real
children followed by zero padding. A nonempty query reveals every other real
child as auxiliary data. No privacy property is intended for this example. -/
namespace DraftDirect

structure Profile where
  pid : SeparatedForest.Id
  sid : SeparatedForest.Id
  arity : Nat
  n : Nat
  positive : 0 < n
  fits : n ≤ arity
  encodable : arity ≤ 255
  hash : List UInt8 → SeparatedForest.Bytes 32

abbrev Root := SeparatedForest.Bytes 32

/-- The public length determines the real-child count and padding. -/
def root (p : Profile) (xs : List UInt8) : Root :=
  p.hash (SeparatedForest.separator p.pid p.sid 0 1 p.n ++ xs ++ List.replicate (p.arity - p.n) 0)

def legal (p : Profile) (qs : List Nat) : Bool :=
  qs.Pairwise (· < ·) && qs.all (· < p.n)

private def flags (p : Profile) (qs : List Nat) := (List.range p.n).map qs.contains

/-- Split real children into revealed values and auxiliary siblings in slot order. -/
def separate : List Bool → List UInt8 → List UInt8 × List UInt8
  | true :: bs, x :: xs => let (yes, no) := separate bs xs; (x :: yes, no)
  | false :: bs, x :: xs => let (yes, no) := separate bs xs; (yes, x :: no)
  | _, _ => ([], [])

private def assemble : List Bool → List UInt8 → List UInt8 → Option (List UInt8)
  | [], [], [] => some []
  | true :: bs, x :: xs, ys => (assemble bs xs ys).map (x :: ·)
  | false :: bs, xs, y :: ys => (assemble bs xs ys).map (y :: ·)
  | _, _, _ => none

private theorem assemble_separate (bs : List Bool) (xs : List UInt8)
    (len : bs.length = xs.length) :
    assemble bs (separate bs xs).1 (separate bs xs).2 = some xs := by
  induction bs generalizing xs with
  | nil => cases xs <;> simp_all [separate, assemble]
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have h := ih xs (by simpa using len)
      cases b <;> simp [separate, assemble, h]

def values (p : Profile) (xs : List UInt8) (qs : List Nat) : List UInt8 :=
  (separate (flags p qs) xs).1

def opening (p : Profile) (xs : List UInt8) (qs : List Nat) : List UInt8 :=
  if qs.isEmpty then [] else (separate (flags p qs) xs).2

def verify (p : Profile) (rt : Root) (qs : List Nat) (ys aux : List UInt8) : Bool :=
  legal p qs && (if qs.isEmpty then ys.isEmpty && aux.isEmpty else
    match assemble (flags p qs) ys aux with
    | some xs => root p xs == rt
    | none => false)

private theorem separate_no (bs : List Bool) (xs : List UInt8)
    (h : ∀ b ∈ bs, b = false) : (separate bs xs).1 = [] := by
  induction bs generalizing xs with
  | nil => cases xs <;> rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    subst b
    cases xs with
    | nil => rfl
    | cons x xs => exact ih xs (by grind)

/-- For all public lengths and legal batches, reconstructing an honestly opened
root succeeds, including a partial last block and the vacuous empty batch. -/
theorem honestOpening (p : Profile) (xs : List UInt8) (qs : List Nat)
    (size : xs.length = p.n) (hq : legal p qs = true) :
    verify p (root p xs) qs (values p xs qs) (opening p xs qs) = true := by
  cases qs with
  | nil =>
    have hv : values p xs [] = [] := separate_no _ _ (by simp [flags])
    simp [verify, hq, hv, opening]
  | cons q qs =>
    have h := assemble_separate (flags p (q::qs)) xs (by simp [flags, size])
    simp [verify, values, opening, hq, h]

inductive Scheme (p : Profile) where | mk

instance (p : Profile) : VectorCommitment (Scheme p) where
  Alphabet := UInt8
  Index := Nat
  UniversalParams := Profile
  CommitterKey := Profile
  VerifierKey := Profile
  Commitment := Root
  CommitmentState := Unit
  Proof := List UInt8
  setup _ _ _ := p
  trim params _ _ := (params, params)
  commit ck xs := (root ck xs, ())
  «open» ck xs _ qs _ _ := opening ck xs qs
  check := verify

def instanceFor (p : Profile) : VCContract.Instance (Scheme p) where
  ck := p
  vk := p
  length := p.n
  index := Fin.val
  index_injective := Fin.val_injective

private theorem separate_map {α : Type} (xs : List α) (select : α → Bool) (f : α → UInt8) :
    (separate (xs.map select) (xs.map f)).1 = (xs.filter select).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases eq : select x <;> simp [separate, eq, ih]

private theorem values_agree (p : Profile) (msg : Vector UInt8 p.n) (qs : VCContract.Batch p.n) :
    values p msg.toList (qs.val.map Fin.val) = VCContract.values msg qs := by
  let fs := List.finRange p.n
  have items : fs.map msg.get = msg.toList := by
    apply List.ext_getElem <;> simp [fs, Vector.get]
  have fsVal : fs.map Fin.val = List.range p.n := by
    apply List.ext_getElem <;> simp [fs]
  let select := fun i : Fin p.n => (qs.val.map Fin.val).contains i.val
  have select_q (i : Fin p.n) : select i = true ↔ i ∈ qs.val := by
    simp [select, Fin.val_inj]
  have selected : fs.filter select = qs.val := by
    apply ((List.pairwise_lt_finRange p.n).filter _).eq_of_mem_iff qs.property
    intro i
    simp [select_q]
  unfold values flags
  rw [← fsVal, List.map_map, ← items]
  exact (separate_map fs select msg.get).trans (congrArg (List.map msg.get) selected)

/-- The one-level direct floorplan meets the generic honest-opening contract. -/
theorem complete (p : Profile) : VCContract.Complete (instanceFor p) := by
  intro msg qs
  change Vector UInt8 p.n at msg
  change VCContract.Batch p.n at qs
  change verify p (root p msg.toList) (qs.val.map Fin.val) (VCContract.values msg qs)
    (opening p msg.toList (qs.val.map Fin.val)) = true
  have hlegal : legal p (qs.val.map Fin.val) := by
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq, List.pairwise_map,
      List.all_eq_true, List.mem_map]
    exact ⟨qs.property, fun _ ⟨i, _, e⟩ => e ▸ i.isLt⟩
  rw [← values_agree p msg qs]
  exact honestOpening p msg.toList _ (by simp) hlegal

/-- A deliberately insecure one-row profile. The message has one real child
and one deterministic pad at the root. -/
def constantProfile : Profile where
  pid := Vector.replicate 32 1
  sid := Vector.replicate 32 2
  arity := 2
  n := 1
  positive := by decide
  fits := by decide
  encodable := by decide
  hash _ := Vector.replicate 32 0

private def honestSingleton (v : UInt8) : VCContract.Claim (instanceFor constantProfile) where
  qs := ⟨[⟨0, by decide⟩], by simp⟩
  answers := #v[v]
  proof := opening constantProfile [v] [0]

/-- The query at position zero opens to both 0 and 1 under the same constant
root. Both proofs are produced by the honest opener. This profile also satisfies
`complete`, illustrating why the contract needs a separate binding obligation. -/
theorem constantHash_break :
    ∃ b : VCContract.Break (instanceFor constantProfile),
      b.AcceptedAt (instanceFor constantProfile).vk := by
  refine ⟨⟨root constantProfile [0], honestSingleton 0, honestSingleton 1⟩, ?_⟩
  refine ⟨by decide, by decide, ?_⟩
  exact ⟨⟨0, by decide⟩, (0 : UInt8), (1 : UInt8), .head _, .head _, by change (0 : UInt8) ≠ 1; decide⟩

end DraftDirect
