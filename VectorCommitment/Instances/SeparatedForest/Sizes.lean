import VectorCommitment.Instances.SeparatedForest.Forest

/-! Sizes for the separated forest's existing uncompressed serialization. The
externally supplied row values and query positions are excluded from auxiliary
authentication bytes. Digest truncation or an extra root commitment changes the
format and has to be analyzed under its own profile. -/
namespace SeparatedForest

def rootBytes (roots : List (Bytes d)) : List UInt8 :=
  roots.flatMap Vector.toList

def authenticationBytes (op : Opening d) : List UInt8 :=
  op.salts.flatMap Vector.toList ++ op.siblings.flatMap Vector.toList

private theorem length_flatten_bytes (xs : List (Bytes n)) :
    (xs.flatMap Vector.toList).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem rootBytes_length (roots : List (Bytes d)) :
    (rootBytes roots).length = roots.length * d :=
  length_flatten_bytes roots

theorem authenticationBytes_length (op : Opening d) :
    (authenticationBytes op).length = op.salts.length * 16 + op.siblings.length * d := by
  simp only [authenticationBytes, List.length_append, length_flatten_bytes]

theorem openingBytes_split (rows : List (Bytes r)) (op : Opening d) :
    openingBytes rows op = rows.flatMap Vector.toList ++ authenticationBytes op := by
  simp [openingBytes, authenticationBytes, List.append_assoc]

theorem openingBytes_length (rows : List (Bytes r)) (op : Opening d) :
    (openingBytes rows op).length = rows.length * r + (authenticationBytes op).length := by
  rw [openingBytes_split, List.length_append, length_flatten_bytes]

end SeparatedForest
