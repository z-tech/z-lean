import VectorCommitment.Instances.ArkMc.Deterministic.Binding

/-! # The bytes ark-mc hashes

The book's Lemma "injective byte encoding", for ark-mc's 83-byte separator and
its SHA-256 and keyed-BLAKE3 layouts. A level hasher of the byte instantiation
is `fun s cs => H (encode s cs)`; injectivity of `encode` turns a collision of
the level hasher (`Collides`, the output of `colliding_paths`) into two
distinct byte strings with the same `H` output.
-/
namespace ArkMc

/-! ## Little-endian integers -/

def unle : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * unle bs

theorem unle_le (w v : Nat) : unle (le w v) = v % 256 ^ w := by
  induction w generalizing v with
  | zero => simp [le, unle, Nat.mod_one]
  | succ w ih =>
    have h8 : (UInt8.ofNat v).toNat = v % 256 := by simp
    simp only [le, unle, ih, h8, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]

@[simp] theorem le_length (w v : Nat) : (le w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [le, ih]

theorem le_inj {w v v' : Nat} (hv : v < 256 ^ w) (hv' : v' < 256 ^ w) (h : le w v = le w v') : v = v' := by
  have := congrArg unle h
  rwa [unle_le, unle_le, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv'] at this

/-! ## The separator -/

@[simp] theorem Sep.bytes_length (s : Sep) : s.bytes.length = 83 := by
  simp [Sep.bytes]

/-- The separator fields fit their widths: `n < 2⁶⁴`, fewer than `2¹⁶` levels,
indices below `2⁶⁴`, at most `255` children. -/
def Sep.Fits (s : Sep) : Prop :=
  s.n < 256 ^ 8 ∧ s.level < 256 ^ 2 ∧ s.index < 256 ^ 8 ∧ s.count < 256

theorem append_inj' {a b c d : List UInt8} (h : a ++ b = c ++ d) (hl : a.length = c.length) :
    a = c ∧ b = d := List.append_inj h hl

theorem Vector.toList_inj' {k : Nat} {u v : Vector UInt8 k} (h : u.toList = v.toList) : u = v :=
  Vector.toList_inj.mp h

/-- Distinct separators (whose fields fit) have distinct bytes. -/
theorem Sep.bytes_inj {s t : Sep} (hs : s.Fits) (ht : t.Fits) (h : s.bytes = t.bytes) : s = t := by
  obtain ⟨pid, sid, n, j, i, k⟩ := s
  obtain ⟨pid', sid', n', j', i', k'⟩ := t
  simp only [Sep.bytes, List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp)
  obtain ⟨h2, h⟩ := List.append_inj h (by simp)
  obtain ⟨h3, h⟩ := List.append_inj h (by simp)
  obtain ⟨h4, h⟩ := List.append_inj h (by simp)
  obtain ⟨h5, h6⟩ := List.append_inj h (by simp)
  obtain ⟨fn, fj, fi, fk⟩ := hs
  obtain ⟨fn', fj', fi', fk'⟩ := ht
  simp only at fn fj fi fk fn' fj' fi' fk'
  rw [Vector.toList_inj' h1, Vector.toList_inj' h2, le_inj fn fn' h3, le_inj fj fj' h4,
    le_inj fi fi' h5, le_inj (by simpa using fk) (by simpa using fk') h6]

/-! ## SHA-256 -/

/-- An internal vertex: `separator ‖ child₀ ‖ … ‖ child_{k-1} ‖ zero bytes up
to `a` children`, for `w`-byte children. -/
def sha256Vertex (w a : Nat) (s : Sep) (cs : List (Vector UInt8 w)) : List UInt8 :=
  s.bytes ++ (cs.map Vector.toList).flatten ++ List.replicate ((a - cs.length) * w) 0

/-- A leaf of a based tree: `separator ‖ salt ‖ symbol`. -/
def sha256Leaf {m t : Nat} (s : Sep) (symbol : Vector UInt8 m) (salt : Vector UInt8 t) : List UInt8 :=
  s.bytes ++ salt.toList ++ symbol.toList

theorem flatten_inj {w : Nat} : ∀ {cs ds : List (Vector UInt8 w)}, cs.length = ds.length →
    (cs.map Vector.toList).flatten = (ds.map Vector.toList).flatten → cs = ds
  | [], [], _, _ => rfl
  | c :: cs, d :: ds, hl, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    rw [Vector.toList_inj' h1, flatten_inj (by simpa using hl) h2]

theorem flatten_length {w : Nat} (cs : List (Vector UInt8 w)) :
    (cs.map Vector.toList).flatten.length = cs.length * w := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Under one separator, the vertex bytes determine the children (for a fixed
child count, which `colliding_paths` provides). -/
theorem sha256Vertex_inj_children {w a : Nat} (s : Sep) {cs ds : List (Vector UInt8 w)}
    (hl : cs.length = ds.length) (h : sha256Vertex w a s cs = sha256Vertex w a s ds) : cs = ds := by
  simp only [sha256Vertex, List.append_assoc] at h
  obtain ⟨_, h⟩ := List.append_inj h rfl
  rw [hl] at h
  exact flatten_inj hl (List.append_inj h (by rw [flatten_length, flatten_length, hl])).1

/-- The book's injectivity across vertices: distinct structured inputs (whose
separators fit, with as many children as the separator's count, at most the
arity) have distinct bytes. -/
theorem sha256Vertex_inj {w a : Nat} {s t : Sep} {cs ds : List (Vector UInt8 w)}
    (hs : s.Fits) (ht : t.Fits) (hcs : cs.length = s.count) (hds : ds.length = t.count)
    (h : sha256Vertex w a s cs = sha256Vertex w a t ds) : s = t ∧ cs = ds := by
  simp only [sha256Vertex, List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp)
  have hst := Sep.bytes_inj hs ht h1
  subst hst
  refine ⟨rfl, sha256Vertex_inj_children (a := a) s (hcs.trans hds.symm) ?_⟩
  simp only [sha256Vertex, List.append_assoc]
  rw [h]

theorem sha256Leaf_inj {m t : Nat} {s s' : Sep} {x x' : Vector UInt8 m} {r r' : Vector UInt8 t}
    (hs : s.Fits) (hs' : s'.Fits) (h : sha256Leaf s x r = sha256Leaf s' x' r') :
    s = s' ∧ x = x' ∧ r = r' := by
  simp only [sha256Leaf, List.append_assoc] at h
  obtain ⟨h1, h⟩ := List.append_inj h (by simp)
  obtain ⟨h2, h3⟩ := List.append_inj h (by simp)
  exact ⟨Sep.bytes_inj hs hs' h1, Vector.toList_inj' h3, Vector.toList_inj' h2⟩

/-- A level of the SHA-256 byte instantiation, over a byte hash `H`. -/
def sha256Level {w : Nat} (H : List UInt8 → Vector UInt8 w) (a : Nat) : Level (Vector UInt8 w) :=
  ⟨a, fun s cs => H (sha256Vertex w a s cs)⟩

/-- A collision of a SHA-256 level is a collision of the byte hash. -/
theorem sha256Level_collision {w : Nat} {H : List UInt8 → Vector UInt8 w} {a : Nat}
    {c : Config (Vector UInt8 w)} {n : Nat} (h : Collides c n (sha256Level H a)) :
    ∃ u v, u ≠ v ∧ H u = H v := by
  obtain ⟨j, i, cs, ds, hne, hl, he⟩ := h
  exact ⟨_, _, fun e => hne (sha256Vertex_inj_children _ hl e), he⟩

/-! ## Keyed BLAKE3

The level part of the separator becomes the key material; the message is the
children, zero bytes to a whole number of 64-byte blocks, then the index (7
bytes) and count (1 byte). The model hashes the pair (key material, message),
since keyed BLAKE3 under a key derived from the key material is one function
of both. -/

/-- `pid ‖ sid ‖ n ‖ level`: the input of the level key derivation. -/
def Sep.layerBytes (s : Sep) : List UInt8 := s.pid.toList ++ s.sid.toList ++ le 8 s.n ++ le 2 s.level

def blake3Message {w : Nat} (blocks : Nat) (s : Sep) (cs : List (Vector UInt8 w)) : List UInt8 :=
  (cs.map Vector.toList).flatten ++ List.replicate (64 * blocks - cs.length * w - 8) 0 ++
    le 7 s.index ++ le 1 s.count

/-- Under one separator the message determines the children. -/
theorem blake3Message_inj_children {w blocks : Nat} (s : Sep) {cs ds : List (Vector UInt8 w)}
    (hl : cs.length = ds.length) (h : blake3Message blocks s cs = blake3Message blocks s ds) : cs = ds := by
  simp only [blake3Message, List.append_assoc] at h
  exact flatten_inj hl (List.append_inj h (by rw [flatten_length, flatten_length, hl])).1

def blake3Level {w : Nat} (H : List UInt8 → List UInt8 → Vector UInt8 w) (blocks : Nat) :
    Nat → Level (Vector UInt8 w) :=
  fun a => ⟨a, fun s cs => H s.layerBytes (blake3Message blocks s cs)⟩

theorem blake3Level_collision {w : Nat} {H : List UInt8 → List UInt8 → Vector UInt8 w} {blocks a : Nat}
    {c : Config (Vector UInt8 w)} {n : Nat} (h : Collides c n (blake3Level H blocks a)) :
    ∃ k u v, u ≠ v ∧ H k u = H k v := by
  obtain ⟨j, i, cs, ds, hne, hl, he⟩ := h
  exact ⟨_, _, _, fun e => hne (blake3Message_inj_children _ hl e), he⟩

end ArkMc
