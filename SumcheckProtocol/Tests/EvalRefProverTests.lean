import Mathlib.Data.ZMod.Basic

import SumcheckProtocol.Src.LogSpaceProver
import SumcheckProtocol.Src.BlendyProver

set_option maxHeartbeats 800000

/-!
# LinearTimeSC / LogSpaceSC / BlendySC against the evaluation-form reference

Small tables over `ZMod 17`: zero, one, three and four variables, challenges
including `0` and `1`, arbitrary table entries, and several Blendy stage
partitions (even, uneven, singleton stages, zero-length stages). Each check
compares a prover's transcript with `refTranscript` and pins the values.
`native_decide` backstops the `#eval` oracle, as elsewhere in `Tests/`.
-/

namespace __EvalRefProverTests__

open SumcheckProtocol.EvalRef SumcheckProtocol.MultilinearProver

abbrev 𝔽 := ZMod 17

/-- A table given by its entries, padded/truncated to `2^n`. -/
def tbl (n : ℕ) (xs : List ℕ) : EvalTable n 𝔽 :=
  Vector.ofFn fun i => ((xs.getD i.val 0 : ℕ) : 𝔽)

def ref {n : ℕ} (t : EvalTable n 𝔽) (ch : Fin n → 𝔽) : List (𝔽 × 𝔽) :=
  refTranscript (fun k => t[k]) ch

/-- All three provers agree with the reference on `(t, ch)` (Blendy for one partition). -/
def agree {n : ℕ} (t : EvalTable n 𝔽) (ch : Fin n → 𝔽) (stages : List ℕ)
    (hs : stages.sum = n) : Bool :=
  multilinearProverEvalForm ch t == ref t ch
    && logSpaceProver (fun k => t[k]) ch == ref t ch
    && blendyProver stages hs (fun k => t[k]) ch == ref t ch

/-! ### Zero variables -/

def t0 : EvalTable 0 𝔽 := tbl 0 [5]
example : ref t0 Fin.elim0 = [] := by native_decide
example : agree t0 Fin.elim0 [] rfl = true := by native_decide
example : agree t0 Fin.elim0 [0] rfl = true := by native_decide
example : agree t0 Fin.elim0 [0, 0] rfl = true := by native_decide

/-! ### One variable -/

def t1 : EvalTable 1 𝔽 := tbl 1 [3, 11]
example : ref t1 ![0] = [(3, 11)] := by native_decide
example : agree t1 ![0] [1] rfl = true := by native_decide
example : agree t1 ![1] [1] rfl = true := by native_decide
example : agree t1 ![9] [0, 1] rfl = true := by native_decide

/-! ### Three variables -/

def t3 : EvalTable 3 𝔽 := tbl 3 [1, 0, 16, 4, 7, 7, 2, 13]
def c3a : Fin 3 → 𝔽 := ![0, 1, 0]
def c3b : Fin 3 → 𝔽 := ![1, 1, 1]
def c3c : Fin 3 → 𝔽 := ![6, 15, 2]
-- Hand check: round 0 sums the halves (1+0+16+4, 7+7+2+13) = (4, 12) mod 17; with
-- r0 = 6 the folded table is [3, 8, 0, 7], giving round 1 = (11, 7).
example : ref t3 c3c = [(4, 12), (11, 7), (9, 10)] := by native_decide
example : ref t3 c3a = [(4, 12), (1, 3), (16, 4)] := by native_decide
example : agree t3 c3a [3] rfl = true := by native_decide
example : agree t3 c3a [1, 2] rfl = true := by native_decide
example : agree t3 c3b [2, 1] rfl = true := by native_decide
example : agree t3 c3b [1, 1, 1] rfl = true := by native_decide
example : agree t3 c3c [1, 2] rfl = true := by native_decide
example : agree t3 c3c [0, 3, 0] rfl = true := by native_decide

/-! ### Four variables -/

def t4 : EvalTable 4 𝔽 := tbl 4 [3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]
def c4a : Fin 4 → 𝔽 := ![5, 0, 1, 11]
def c4b : Fin 4 → 𝔽 := ![0, 0, 0, 0]
def c4c : Fin 4 → 𝔽 := ![1, 1, 1, 1]
def c4d : Fin 4 → 𝔽 := ![16, 2, 8, 13]
example : ref t4 c4d = [(14, 15), (14, 16), (7, 11), (8, 14)] := by native_decide
example : agree t4 c4a [4] rfl = true := by native_decide
example : agree t4 c4a [2, 2] rfl = true := by native_decide
example : agree t4 c4a [1, 3] rfl = true := by native_decide
example : agree t4 c4b [3, 1] rfl = true := by native_decide
example : agree t4 c4c [1, 1, 1, 1] rfl = true := by native_decide
example : agree t4 c4d [2, 2] rfl = true := by native_decide
example : agree t4 c4d [2, 1, 1] rfl = true := by native_decide
example : agree t4 c4d [0, 4] rfl = true := by native_decide

/-! ### §4.1 traversal: leaves in increasing index order, each with weight `χ_a(r)` -/

def r3 : Fin 3 → 𝔽 := ![3, 0, 16]
example : lagSum r3 1 (fun s a _ => s ++ [a.val]) [] = List.range 8 := by native_decide
example : lagSum r3 1 (fun s _ v => s ++ [v]) [] = List.ofFn (chi r3) := by native_decide

/-! ### Zero-length stages are skipped definitionally (no AUX pass) -/

example (f : Fin (2 ^ 3) → 𝔽) (ch : Fin 3 → 𝔽) :
    blendyProver [0, 3, 0] rfl f ch = blendyProver [3] rfl f ch := rfl

end __EvalRefProverTests__
