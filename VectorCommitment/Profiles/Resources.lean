import VectorCommitment.Contract

/-! # Honest-execution resource contracts for vector commitments

A profile fixes the public instances, allowed worlds (for example fixed oracle
realizations), coin type, programs, trace semantics, event prices and wire codec.
The bounds are relative to that model. Instantiating this profile for a machine
requires connecting the traces to its instructions and syscalls.
-/
namespace VCContract.Resources

open VectorCommitment

variable {V : Type} [VectorCommitment V]

/-- The proof is the auxiliary opening payload. Both ends know the commitment,
public indices and opened symbols separately. Decoding makes the byte accounting
meaningful even when the codec exploits this public information. -/
structure Codec (I : Instance V) where
  encode : Commitment V → (qs : Batch I.length) → Vector (Alphabet V) qs.val.length →
    Proof V → ByteArray
  decode : Commitment V → (qs : Batch I.length) → Vector (Alphabet V) qs.val.length →
    ByteArray → Option (Proof V)
  roundTrip : ∀ cm qs vs proof, decode cm qs vs (encode cm qs vs proof) = some proof

/-- An optional public commitment codec at a named public instance. A fixed-width
requirement can cover multiple roots and need not be the width of one digest. -/
structure CommitmentCodec (I : Instance V) where
  encode : Commitment V → ByteArray
  decode : ByteArray → Option (Commitment V)
  valid : Commitment V → Prop
  roundTrip : ∀ cm, valid cm → decode (encode cm) = some cm

/-- Check one commitment independently of the auxiliary-opening bound. -/
def FixedCommitmentWidth {I : Instance V} (codec : CommitmentCodec I) (width : Nat)
    (cm : Commitment V) : Prop :=
  codec.valid cm ∧ (codec.encode cm).size = width

/-- Required width for every honest deterministic commitment. -/
def DirectWidth {I : Instance V} (codec : CommitmentCodec I) (width : Nat) : Prop :=
  ∀ msg : Message I,
    FixedCommitmentWidth codec width (VectorCommitment.commit I.ck msg.toList).1

/-- Required width for every honest commitment and every choice of private randomness. -/
def RandomizedWidth {T : Type} [HidingVectorCommitment T] {I : Instance T}
    (codec : CommitmentCodec I) (width : Nat) : Prop :=
  ∀ (msg : Message I) (coins : HidingVectorCommitment.Randomness I.ck),
    FixedCommitmentWidth codec width (HidingVectorCommitment.commit_hiding I.ck msg.toList coins).1

/-- A completed invocation and its execution trace. A failed invocation is
represented by `none` in the machine semantics below. -/
structure Run (Event Output : Type) where
  output : Output
  trace : List Event

/-- Fixed accounting semantics; each recorded primitive call counts, including repeats. -/
structure Accounting (Event : Type) where
  machineName : String
  costUnit : String
  cost : Event → Nat
  isPrimitiveCall : Event → Bool

def Accounting.totalCost {E : Type} (m : Accounting E) (trace : List E) :=
  (trace.map m.cost).sum

def Accounting.calls {E : Type} (m : Accounting E) (trace : List E) :=
  trace.countP m.isPrimitiveCall

/-- The commitment state actually returned by commit is passed to opening.
The produced proof bytes are passed to check. `World` includes each fixed
external oracle realization and any fixed machine configuration. -/
structure Machine {World : Type} (profile : World → Instance V)
    (Coins : World → Type) where
  Event : Type
  accounting : Accounting Event
  codec : ∀ w, Codec (profile w)
  commit : (w : World) → Message (profile w) → Coins w →
    Option (Run Event (Commitment V × CommitmentState V))
  openBatch : (w : World) → (msg : Message (profile w)) → Batch (profile w).length →
    Commitment V → CommitmentState V → Option (Run Event ByteArray)
  checkBatch : (w : World) → Commitment V → (qs : Batch (profile w).length) →
    Vector (Alphabet V) qs.val.length → ByteArray → Option (Run Event Bool)

/-- Primitive-call ceilings apply at every batch size. The separate cost and
byte ceilings apply to openings of exactly `batchSize` positions. -/
structure Limits where
  commitCalls : Nat
  openCalls : Nat → Nat
  checkCalls : Nat → Nat
  batchSize : Nat
  commitCost : Nat
  openingCost : Nat
  proofBytes : Nat

variable {W : Type} {I : W → Instance V} {Coins : W → Type}

/-- Check conformance with the specified commitment operation and the VC's own
opener and verifier, as well as successful honest machine executions, across
all worlds, messages, batches, and private coins. Proof length counts the
auxiliary bytes that actually pass to the verifier. -/
def Meets (machine : Machine I Coins) (limits : Limits)
    (commitRef : (w : W) → Message (I w) → Coins w → Commitment V × CommitmentState V) : Prop :=
  Nonempty W ∧ (∀ w, Nonempty (Coins w) ∧ limits.batchSize ≤ (I w).length) ∧
  ∀ (w : W) (msg : Message (I w)) (coins : Coins w) (qs : Batch (I w).length),
    let expected := commitRef w msg coins
    let opened := Vector.ofFn (fun j : Fin qs.val.length => msg.get qs.val[j])
    let proof := VectorCommitment.«open» (I w).ck msg.toList expected.1
      (indices (I w) qs) opened.toList expected.2
    ∃ c o v,
      machine.commit w msg coins = some c ∧ c.output = expected ∧
      machine.openBatch w msg qs c.output.1 c.output.2 = some o ∧
      o.output = (machine.codec w).encode c.output.1 qs opened proof ∧
      machine.checkBatch w c.output.1 qs opened o.output = some v ∧
      v.output = VectorCommitment.check (I w).vk c.output.1 (indices (I w) qs) opened.toList proof ∧
      v.output = true ∧
      machine.accounting.calls c.trace ≤ limits.commitCalls ∧
      machine.accounting.calls o.trace ≤ limits.openCalls qs.val.length ∧
      machine.accounting.calls v.trace ≤ limits.checkCalls qs.val.length ∧
      (qs.val.length = limits.batchSize →
        machine.accounting.totalCost c.trace ≤ limits.commitCost ∧
        machine.accounting.totalCost o.trace ≤ limits.openingCost ∧
        o.output.size ≤ limits.proofBytes)

/-- Resource certificate for the base commitment interface. -/
def DirectBounds (machine : Machine I (fun _ => Unit)) (limits : Limits) : Prop :=
  Meets machine limits (fun w msg _ => VectorCommitment.commit (I w).ck msg.toList)

section Hiding
variable {T : Type} [HidingVectorCommitment T] {J : W → Instance T}

/-- Resource certificate for the typed-randomness commitment interface; both
the size and cost of an honest opening are bounded for every salt choice. -/
def RandomizedBounds
    (machine : Machine J (fun w => HidingVectorCommitment.Randomness (J w).ck))
    (limits : Limits) : Prop :=
  Meets machine limits (fun w msg coins => HidingVectorCommitment.commit_hiding (J w).ck msg.toList coins)
end Hiding

end VCContract.Resources
