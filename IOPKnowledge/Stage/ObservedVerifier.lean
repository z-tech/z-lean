import IOPKnowledge.Query

/-! # Read expressions

A nonadaptive verifier expression computes both its result and the cells it reveals. A cell index
may depend on verifier coins fixed before the query phase. `compile` turns an expression into a
query program; its answers and query count are computed from the expression. -/
namespace IOPKnowledge.ObservedVerifier
open IOPContract

structure Expr (Addr F A : Type) where
  reads : Finset Addr
  eval : (Addr → F) → A
  local_eval : ∀ f g, (∀ p ∈ reads, f p = g p) → eval f = eval g

namespace Expr
variable {Addr F A B : Type} [DecidableEq Addr]

def read (p : Addr) : Expr Addr F F where
  reads := {p}
  eval f := f p
  local_eval _ _ h := h p (Finset.mem_singleton_self p)

def pure (a : A) : Expr Addr F A where
  reads := ∅
  eval _ := a
  local_eval _ _ _ := rfl

def map (f : A → B) (x : Expr Addr F A) : Expr Addr F B where
  reads := x.reads
  eval t := f (x.eval t)
  local_eval _ _ h := congrArg f (x.local_eval _ _ h)

def pair (x : Expr Addr F A) (y : Expr Addr F B) : Expr Addr F (A × B) where
  reads := x.reads ∪ y.reads
  eval t := (x.eval t, y.eval t)
  local_eval f g h := Prod.ext
    (x.local_eval f g fun p hp => h p (Finset.mem_union_left _ hp))
    (y.local_eval f g fun p hp => h p (Finset.mem_union_right _ hp))

/-- Keep every logical draw in the result. Shared cells are disclosed only once. -/
def gather {I : Type} [Fintype I] (xs : I → Expr Addr F A) : Expr Addr F (I → A) where
  reads := Finset.univ.biUnion fun i => (xs i).reads
  eval f i := (xs i).eval f
  local_eval f g h := funext fun i => (xs i).local_eval f g fun p hp =>
    h p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)
end Expr

section Compile
open IOPKnowledge.Query
variable {F : Type} [Zero F] {len : ℕ → ℕ} {k : ℕ}
abbrev Cells (len : ℕ → ℕ) (k : ℕ) := Pos len k
abbrev WordSeq (F : Type) (len : ℕ → ℕ) (k : ℕ) := Seq (ProofString (fun _ => F) len) k
variable (e : Expr (Cells len k) F Bool)

def byRound (j : Fin k) := Finset.univ.filter fun p : Fin (len (j.val + 1)) => Sigma.mk j p ∈ e.reads

def compile := readThenDecide (byRound e) fun pf => e.eval (fun p => pf p.1 p.2)

/-- Correct on arbitrary proof strings. The author supplies only the expression. -/
theorem decision (pf : WordSeq F len k) :
    ((compile e).run pf).1 = e.eval (fun p => pf p.1 p.2) :=
  run_readThenDecide_fst _ _ (fun _ _ h => e.local_eval _ _ fun ⟨j,p⟩ hp =>
    h j p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)) pf

theorem answers (pf : WordSeq F len k) (j : Fin k) (p : Fin (len (j.val + 1))) :
    ((compile e).run pf).2 j p = if Sigma.mk j p ∈ e.reads then some (pf j p) else none := by
  simp only [compile, run_readThenDecide_snd, byRound, Finset.mem_filter, Finset.mem_univ, true_and]

theorem reads (pf : WordSeq F len k) (j : Fin k) :
    readSet pf (compile e) j = byRound e j := readSet_readThenDecide _ _ _ _
end Compile
end IOPKnowledge.ObservedVerifier
