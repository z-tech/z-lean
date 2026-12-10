import Mathlib.Data.List.Basic
import Mathlib.Data.Vector.Basic

/-! # The ark-mc Merkle construction

The construction of ark-mc's construction document, as a pure specification:
per-level arity and hasher, any message length, a cap of several digests, and
a placement that either closes the leftover block of a level (zero-padded,
with its real-child count in the separator) or promotes its items unhashed to
the level above.

Levels are numbered `0` (the cap) to `d - 1` (the bottom internal level);
vertex indices within a level start at `0`, as in ark-mc's bytes.

Modelling choices, each satisfied by the hashers ark-mc ships:

* One item alphabet `α` at every level: adapters are folded into the level
  hashers. Promotion moves items between levels unchanged, so it needs this
  anyway.
* A level hasher receives the separator and the **real** children only. The
  zero padding of a ragged vertex is part of the hasher; `Encoding.lean` shows
  the padded byte layouts are injective.
-/
namespace ArkMc

abbrev Id := Vector UInt8 32

/-- `width` bytes, least significant first. -/
def le : Nat → Nat → List UInt8
  | 0, _ => []
  | w + 1, v => UInt8.ofNat v :: le w (v / 256)

/-- The separator of vertex `(level, index)` with `count` real children, for a
message of `n` symbols. -/
structure Sep where
  pid : Id
  sid : Id
  n : Nat
  level : Nat
  index : Nat
  count : Nat
  deriving DecidableEq

/-- ark-mc's 83 separator bytes: `pid ‖ sid ‖ n(8) ‖ level(2) ‖ index(8) ‖ count(1)`. -/
def Sep.bytes (s : Sep) : List UInt8 :=
  s.pid.toList ++ s.sid.toList ++ le 8 s.n ++ le 2 s.level ++ le 8 s.index ++ le 1 s.count

/-- One internal level: its arity and its hasher. -/
structure Level (α : Type) where
  arity : Nat
  hash : Sep → List α → α

/-- A public configuration. `levels[0]` is the top level. `carry n` is the
placement rule: one bit per level, top first, for messages of length `n`. -/
structure Config (α : Type) where
  pid : Id
  sid : Id
  levels : List (Level α)
  capWidth : Nat
  carry : Nat → List Bool

variable {α β γ : Type}

namespace Config
def depth (c : Config α) : Nat := c.levels.length
def capacity (c : Config α) : Nat := c.capWidth * (c.levels.map Level.arity).prod
def sep (c : Config α) (n j i k : Nat) : Sep := ⟨c.pid, c.sid, n, j, i, k⟩
/-- `(level number, level, carry bit)`, bottom level first. -/
def plan (c : Config α) (carry : List Bool) : List (Nat × Level α × Bool) :=
  ((List.range c.depth).zip (c.levels.zip carry)).reverse
end Config

/-! ## Blocks -/

/-- Consecutive blocks of `a` items; the last one may be shorter. -/
def chunks (a : Nat) (xs : List β) : List (List β) :=
  if h : 0 < a ∧ xs ≠ [] then xs.take a :: chunks a (xs.drop a) else []
termination_by xs.length
decreasing_by
  have := List.length_pos_of_ne_nil h.2
  simp only [List.length_drop]
  omega

/-- A level's items, split into the blocks it hashes and the items it promotes.
On a close every item is in a block; on a promote the leftover items are not. -/
def split (a : Nat) (carry : Bool) (xs : List β) : List (List β) × List β :=
  if carry then (chunks a (xs.take (xs.length / a * a)), xs.drop (xs.length / a * a))
  else (chunks a xs, [])

/-- The width of the level above, from the width of this one. -/
def nextWidth (a : Nat) (carry : Bool) (w : Nat) : Nat :=
  (split a carry (List.replicate w ())).1.length + (split a carry (List.replicate w ())).2.length

/-! ## Commit -/

/-- Hash blocks `i, i + 1, …`; each block's real-child count goes in its separator. -/
def hashBlocks (L : Level α) (sep : Nat → Nat → Sep) : Nat → List (List α) → List α
  | _, [] => []
  | i, b :: bs => L.hash (sep i b.length) b :: hashBlocks L sep (i + 1) bs

/-- The items of the level above: this level's digests, then the promoted items. -/
def stepCommit (L : Level α) (sep : Nat → Nat → Sep) (carry : Bool) (xs : List α) : List α :=
  hashBlocks L sep 0 (split L.arity carry xs).1 ++ (split L.arity carry xs).2

/-- Every layer, from the message up to the cap. -/
def commitUp (c : Config α) (n : Nat) : List (Nat × Level α × Bool) → List α → List (List α)
  | [], xs => [xs]
  | (j, L, b) :: rest, xs => xs :: commitUp c n rest (stepCommit L (c.sep n j) b xs)

def Config.topWidth (c : Config α) (n : Nat) : Nat :=
  (c.plan (c.carry n)).foldl (fun w e => nextWidth e.2.1.arity e.2.2 w) n

/-- A valid shape for `n` (the book's valid placement): nonempty, one carry bit
per level with the top closing, positive arities, and at most `capWidth` top
digests. -/
def Config.valid (c : Config α) (n : Nat) : Bool :=
  0 < n && (c.carry n).length == c.depth && (c.carry n).head? != some true &&
    c.levels.all (0 < ·.arity) && decide (c.topWidth n ≤ c.capWidth)

/-- `MT.Commit^direct`: the cap, and every layer (message first) as the trapdoor. -/
def commit (c : Config α) (msg : List α) : List α × List (List α) :=
  let ls := commitUp c msg.length (c.plan (c.carry msg.length)) msg
  (ls.getLast?.getD [], ls)

/-! ## Open

Items are paired with a flag: `true` if the verifier will know the item (an
opened value, or a digest it recomputes). -/

/-- What a touched block sends: its children the verifier will not know. -/
def emit (b : List (Bool × α)) : List α :=
  if b.any (·.1) then b.filterMap (fun p => if p.1 then none else some p.2) else []

def openBlocks (L : Level α) (sep : Nat → Nat → Sep) :
    Nat → List (List (Bool × α)) → List α × List (Bool × α)
  | _, [] => ([], [])
  | i, b :: bs =>
    let r := openBlocks L sep (i + 1) bs
    (emit b ++ r.1, (b.any (·.1), L.hash (sep i b.length) (b.map (·.2))) :: r.2)

/-- One level's siblings, and the flagged items of the level above. -/
def stepOpen (L : Level α) (sep : Nat → Nat → Sep) (carry : Bool) (ps : List (Bool × α)) :
    List α × List (Bool × α) :=
  let s := split L.arity carry ps
  let r := openBlocks L sep 0 s.1
  (r.1, r.2 ++ s.2)

def openUp (c : Config α) (n : Nat) :
    List (Nat × Level α × Bool) → List (Bool × α) → List (List α) × List (Bool × α)
  | [], ps => ([], ps)
  | (j, L, b) :: rest, ps =>
    let s := stepOpen L (c.sep n j) b ps
    let r := openUp c n rest s.2
    (s.1 :: r.1, r.2)

/-- The message with the queried positions flagged. -/
def marks (qs : List Nat) (msg : List α) : List (Bool × α) :=
  msg.zipIdx.map fun p => (qs.contains p.2, p.1)

/-- `MT.Open^direct`: the siblings of the paths of `qs`, one list per level,
bottom level first, each in increasing vertex and child order (ark-mc's
`Opening::coset`). -/
def openProof (c : Config α) (msg : List α) (qs : List Nat) : List (List α) :=
  (openUp c msg.length (c.plan (c.carry msg.length)) (marks qs msg)).1

/-! ## Verify -/

/-- Fill a block's unknown children from the front of the sibling stream. -/
def fill : List (Option α) → List α → Option (List α × List α)
  | [], s => some ([], s)
  | some x :: b, s => (fill b s).map fun r => (x :: r.1, r.2)
  | none :: b, y :: s => (fill b s).map fun r => (y :: r.1, r.2)
  | none :: _, [] => none

def verifyBlocks (L : Level α) (sep : Nat → Nat → Sep) :
    Nat → List (List (Option α)) → List α → Option (List (Option α) × List α)
  | _, [], s => some ([], s)
  | i, b :: bs, s =>
    if b.any Option.isSome then
      (fill b s).bind fun r =>
        (verifyBlocks L sep (i + 1) bs r.2).map fun t => (some (L.hash (sep i r.1.length) r.1) :: t.1, t.2)
    else (verifyBlocks L sep (i + 1) bs s).map fun t => (none :: t.1, t.2)

/-- Recompute the touched digests of the level above; the level's siblings must
be used exactly. -/
def stepVerify (L : Level α) (sep : Nat → Nat → Sep) (carry : Bool)
    (p : List (Option α)) (s : List α) : Option (List (Option α)) :=
  let sp := split L.arity carry p
  (verifyBlocks L sep 0 sp.1 s).bind fun r => if r.2 = [] then some (r.1 ++ sp.2) else none

def verifyUp (c : Config α) (n : Nat) :
    List (Nat × Level α × Bool) → List (Option α) → List (List α) → Option (List (Option α))
  | [], p, [] => some p
  | (j, L, b) :: rest, p, s :: ss =>
    (stepVerify L (c.sep n j) b p s).bind fun p' => verifyUp c n rest p' ss
  | _, _, _ => none

/-- The bottom layer as the verifier knows it. -/
def initial (n : Nat) (qs : List Nat) (vs : List α) : List (Option α) :=
  (List.range n).map fun i => (qs.zip vs).lookup i

/-- Every known top digest equals its cap entry, and the widths agree. -/
def capMatches [DecidableEq α] (top : List (Option α)) (cap : List α) : Bool :=
  top.length == cap.length && (top.zip cap).all fun p => p.1.all (· == p.2)

/-- `MT.Verify^direct`, as ark-mc implements it: the query set must be nonempty,
strictly increasing and in range. -/
def verify [DecidableEq α] (c : Config α) (cap : List α) (n : Nat) (qs : List Nat)
    (vs : List α) (proof : List (List α)) : Bool :=
  c.valid n && !qs.isEmpty && qs.Pairwise (· < ·) && qs.all (· < n) && vs.length == qs.length &&
    match verifyUp c n (c.plan (c.carry n)) (initial n qs vs) proof with
    | some top => capMatches top cap
    | none => false

end ArkMc
