import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import IOPKnowledge.Contract

/-!
# Query programs: the read set, answer tables and locality of `IOPContract.Query.run`

Generic, protocol-neutral laws for the verifier's query phase `IOPContract.Query` and its
interpreter `Query.run`, valid for EVERY alphabet `Sym`, every length function `len`, every number of
proof strings `k`, every (branch-dependent, i.e. adaptive) query tree and every proof sequence.
A proof sequence is a fixed function, so each oracle query has one fixed answer.

* **Answer table.** `(Q.run pf).2 j pos` is `some (pf j pos)` if the position `pos` of proof string `j`
  is read on the path that `Q` takes on `pf` and `none` otherwise (`run_snd_eq`, `run_snd_eq_none_or`).
  `readSet pf Q j` is that set of positions, defined by the `isSome` expression used by
  `IOP.QueryComplexity` (`mem_readSet`).
* **Repeated reads.** Reading a position again records the same answer and does not grow the read
  set (`readSet_read_repeat`, `run_read_repeat`).
* **Locality.** `Query.run` depends only on the oracle values at the positions it reads: two proof
  sequences that agree on `readSet pf Q` give the same decision bit and answer table
  (`run_eq_of_agree_readSet`, `decision_eq_of_agree_readSet`). The non-adaptive form is
  `run_eq_of_agreeOn` for a query tree with `ReadsWithin R Q` and sequences with `AgreeOn R`.
* **Read lists.** `ReadsWithin` bounds the read set on every path (`readSet_subset_of_readsWithin`,
  `card_readSet_le`), distinct reads never exceed read steps (`sum_card_readSet_le_numReads`), and
  `queryComplexity_of_readsWithin` gives `IOP.QueryComplexity`.
* **Interpreter combinators.** `readAll`/`readThenDecide` read a list of cells, record the answers into
  an all-zero proof sequence, and decide on that sequence. Exact laws: `readSet_readThenDecide`,
  `run_readThenDecide_snd` (the answer table is the true cells of the read list) and
  `run_readThenDecide_fst` (the decision is `dec pf` for a `dec` that reads only the read list).
  `bind` composes two phases and `readVec` reads a vector of positions of one string.

Nothing here mentions a particular protocol. Mathlib only, apart from `IOPKnowledge.Contract`.
-/

namespace IOPKnowledge.Query

open IOPContract

section QueryLemmas
variable {Sym : ℕ → Type} {len : ℕ → ℕ} {k : ℕ}

/-! ## Unfolding `Query.run` -/

@[simp] theorem run_done (pf : Seq (ProofString Sym len) k) (b : Bool) :
    (Query.done b : Query Sym len k).run pf = (b, fun _ _ => none) := rfl

theorem run_read_fst (pf : Seq (ProofString Sym len) k) (j : Fin k) (p : Fin (len (j.val + 1)))
    (next : Sym (j.val + 1) → Query Sym len k) :
    ((Query.read j p next).run pf).1 = ((next (pf j p)).run pf).1 := rfl

theorem run_read_snd (pf : Seq (ProofString Sym len) k) (j : Fin k) (p : Fin (len (j.val + 1)))
    (next : Sym (j.val + 1) → Query Sym len k) :
    ((Query.read j p next).run pf).2 =
      Function.update ((next (pf j p)).run pf).2 j
        (Function.update (((next (pf j p)).run pf).2 j) p (some (pf j p))) := rfl

theorem run_read_snd_self (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k)
    (pos : Fin (len (j.val + 1))) :
    ((Query.read j p next).run pf).2 j pos =
      if pos = p then some (pf j p) else ((next (pf j p)).run pf).2 j pos := by
  rw [run_read_snd, Function.update_self]
  by_cases h : pos = p
  · subst h; simp
  · simp [h]

theorem run_read_snd_of_ne (pf : Seq (ProofString Sym len) k) {j j' : Fin k}
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) (h : j' ≠ j)
    (pos : Fin (len (j'.val + 1))) :
    ((Query.read j p next).run pf).2 j' pos = ((next (pf j p)).run pf).2 j' pos := by
  rw [run_read_snd, Function.update_of_ne h]

/-! ## The read set -/

/-- THE set of distinct positions of string `j` read on the path of `Q` on `pf` (exactly the
expression counted by `IOP.QueryComplexity`). -/
def readSet (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k) (j : Fin k) :
    Finset (Fin (len (j.val + 1))) :=
  Finset.univ.filter fun pos => ((Q.run pf).2 j pos).isSome

theorem mem_readSet {pf : Seq (ProofString Sym len) k} {Q : Query Sym len k} {j : Fin k}
    {pos : Fin (len (j.val + 1))} : pos ∈ readSet pf Q j ↔ ((Q.run pf).2 j pos).isSome := by
  simp [readSet]

/-- a terminal (accept or reject) reads nothing -/
@[simp] theorem readSet_done (pf : Seq (ProofString Sym len) k) (b : Bool) (j : Fin k) :
    readSet pf (Query.done b : Query Sym len k) j = ∅ := by
  ext pos; simp [readSet]

theorem readSet_read_self (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) :
    readSet pf (Query.read j p next) j = insert p (readSet pf (next (pf j p)) j) := by
  ext pos
  rw [Finset.mem_insert, mem_readSet, mem_readSet, run_read_snd_self]
  by_cases h : pos = p <;> simp [h]

theorem readSet_read_of_ne (pf : Seq (ProofString Sym len) k) {j j' : Fin k}
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) (h : j' ≠ j) :
    readSet pf (Query.read j p next) j' = readSet pf (next (pf j p)) j' := by
  ext pos
  rw [mem_readSet, mem_readSet, run_read_snd_of_ne pf p next h]

theorem card_readSet_read_self_le (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) :
    (readSet pf (Query.read j p next) j).card ≤ (readSet pf (next (pf j p)) j).card + 1 := by
  rw [readSet_read_self]; exact Finset.card_insert_le _ _

/-- **answer-table characterisation**: every answer is `none` or the TRUE cell `pf j pos` -/
theorem run_snd_eq_none_or (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k) (j : Fin k)
    (pos : Fin (len (j.val + 1))) :
    (Q.run pf).2 j pos = none ∨ (Q.run pf).2 j pos = some (pf j pos) := by
  induction Q with
  | done b => exact Or.inl rfl
  | read j0 p next ih =>
    by_cases hj : j = j0
    · subst hj
      rw [run_read_snd_self]
      by_cases h : pos = p
      · subst h; simp
      · simpa [h] using ih (pf j p)
    · rw [run_read_snd_of_ne pf p next hj]; exact ih (pf j0 p)

theorem run_snd_eq (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k) (j : Fin k)
    (pos : Fin (len (j.val + 1))) :
    (Q.run pf).2 j pos = if pos ∈ readSet pf Q j then some (pf j pos) else none := by
  rcases run_snd_eq_none_or pf Q j pos with h | h <;> simp [mem_readSet, h]

/-! ## Repeated reads -/

/-- the cell just read is recorded with its true value -/
theorem run_read_snd_read (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Query Sym len k) :
    ((Query.read j p next).run pf).2 j p = some (pf j p) := by
  rw [run_read_snd_self]; simp

/-- reading a position twice reads it once: the second read records the same answer, `pf j p`,
because an oracle is a fixed function -/
theorem run_read_repeat (pf : Seq (ProofString Sym len) k) (j : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Sym (j.val + 1) → Query Sym len k) :
    (Query.read j p (fun a => Query.read j p (fun a' => next a a')) : Query Sym len k).run pf =
      (Query.read j p (fun a => next a a)).run pf := by
  refine Prod.ext rfl ?_
  funext j' pos
  by_cases hj : j' = j
  · subst hj
    by_cases h : pos = p
    · subst h; rw [run_read_snd_read, run_read_snd_read]
    · simp [run_read_snd_self, h]
  · rw [run_read_snd_of_ne pf p _ hj, run_read_snd_of_ne pf p _ hj, run_read_snd_of_ne pf p _ hj]

theorem readSet_read_repeat (pf : Seq (ProofString Sym len) k) (j j' : Fin k)
    (p : Fin (len (j.val + 1))) (next : Sym (j.val + 1) → Sym (j.val + 1) → Query Sym len k) :
    readSet pf (Query.read j p (fun a => Query.read j p (fun a' => next a a'))) j' =
      readSet pf (Query.read j p (fun a => next a a)) j' := by
  ext pos
  rw [mem_readSet, mem_readSet, run_read_repeat]

/-! ## `ReadsWithin` bounds the read set on every path -/

/-- every path of the query tree reads only positions in `R` (a non-adaptive read list) -/
def ReadsWithin (R : (j : Fin k) → Finset (Fin (len (j.val + 1)))) : Query Sym len k → Prop
  | .done _ => True
  | .read j pos next => pos ∈ R j ∧ ∀ a, ReadsWithin R (next a)

/-- two proof sequences agree on the cells of `R` -/
def AgreeOn (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (pf pf' : Seq (ProofString Sym len) k) : Prop :=
  ∀ j pos, pos ∈ R j → pf j pos = pf' j pos

theorem readSet_subset_of_readsWithin {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (pf : Seq (ProofString Sym len) k) (j : Fin k) :
    readSet pf Q j ⊆ R j := by
  induction Q with
  | done b => simp
  | read j0 p next ih =>
    obtain ⟨hp, hnext⟩ := hQ
    by_cases hj : j = j0
    · subst hj
      rw [readSet_read_self]
      exact Finset.insert_subset hp (ih _ (hnext _))
    · rw [readSet_read_of_ne pf p next hj]; exact ih _ (hnext _)

theorem card_readSet_le {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (pf : Seq (ProofString Sym len) k) (j : Fin k) :
    (readSet pf Q j).card ≤ (R j).card :=
  Finset.card_le_card (readSet_subset_of_readsWithin hQ pf j)

theorem readsWithin_mono {R R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} (hQ : ReadsWithin R Q) (hR : ∀ j, R j ⊆ R' j) : ReadsWithin R' Q := by
  induction Q with
  | done b => trivial
  | read j p next ih => exact ⟨hR j hQ.1, fun a => ih a (hQ.2 a)⟩

theorem readsWithin_union_right (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    {R' : (j : Fin k) → Finset (Fin (len (j.val + 1)))} {Q : Query Sym len k}
    (hQ : ReadsWithin R' Q) : ReadsWithin (fun j => R j ∪ R' j) Q :=
  readsWithin_mono hQ fun _ => Finset.subset_union_right

/-! ## Read steps vs distinct reads -/

/-- number of read steps on the path of `Q` on `pf` (repeats counted every time) -/
def numReads (pf : Seq (ProofString Sym len) k) : Query Sym len k → ℕ
  | .done _ => 0
  | .read j p next => numReads pf (next (pf j p)) + 1

theorem sum_card_readSet_le_numReads (pf : Seq (ProofString Sym len) k) (Q : Query Sym len k) :
    ∑ j, (readSet pf Q j).card ≤ numReads pf Q := by
  induction Q with
  | done b => simp [numReads]
  | read j0 p next ih =>
    have hpt : ∀ j ∈ (Finset.univ : Finset (Fin k)), (readSet pf (Query.read j0 p next) j).card ≤
        (readSet pf (next (pf j0 p)) j).card + if j = j0 then 1 else 0 := by
      intro j _
      by_cases hj : j = j0
      · subst hj; simpa using card_readSet_read_self_le pf j p next
      · simp [hj, readSet_read_of_ne pf p next hj]
    calc ∑ j, (readSet pf (Query.read j0 p next) j).card
        ≤ ∑ j, ((readSet pf (next (pf j0 p)) j).card + if j = j0 then 1 else 0) :=
          Finset.sum_le_sum hpt
      _ = (∑ j, (readSet pf (next (pf j0 p)) j).card) + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      _ ≤ numReads pf (next (pf j0 p)) + 1 := Nat.add_le_add_right (ih _) 1
      _ = numReads pf (Query.read j0 p next) := rfl

/-! ## Locality: `Query.run` depends only on the oracle values at the positions it reads -/

/-- **Locality (adaptive form).** Two proof sequences that agree on the positions `Q` reads on the
first one give the same decision bit AND the same answer table. -/
theorem run_eq_of_agree_readSet {Q : Query Sym len k} {pf pf' : Seq (ProofString Sym len) k}
    (h : ∀ j, ∀ pos ∈ readSet pf Q j, pf j pos = pf' j pos) : Q.run pf = Q.run pf' := by
  induction Q with
  | done b => rfl
  | read j p next ih =>
    have hp : pf j p = pf' j p :=
      h j p (by rw [readSet_read_self]; exact Finset.mem_insert_self _ _)
    have h' : ∀ j', ∀ pos ∈ readSet pf (next (pf j p)) j', pf j' pos = pf' j' pos := by
      intro j' pos hpos
      refine h j' pos ?_
      by_cases hj : j' = j
      · subst hj; rw [readSet_read_self]; exact Finset.mem_insert_of_mem hpos
      · rw [readSet_read_of_ne pf p next hj]; exact hpos
    show ((let r := (next (pf j p)).run pf
      (r.1, Function.update r.2 j (Function.update (r.2 j) p (some (pf j p))))) :
        Bool × QueryAnswers Sym len k) =
      (let r := (next (pf' j p)).run pf'
      (r.1, Function.update r.2 j (Function.update (r.2 j) p (some (pf' j p)))))
    rw [hp, ih (pf' j p) (by rw [← hp]; exact h')]

theorem decision_eq_of_agree_readSet {Q : Query Sym len k} {pf pf' : Seq (ProofString Sym len) k}
    (h : ∀ j, ∀ pos ∈ readSet pf Q j, pf j pos = pf' j pos) : (Q.run pf).1 = (Q.run pf').1 :=
  congrArg Prod.fst (run_eq_of_agree_readSet h)

theorem readSet_eq_of_agree_readSet {Q : Query Sym len k} {pf pf' : Seq (ProofString Sym len) k}
    (h : ∀ j, ∀ pos ∈ readSet pf Q j, pf j pos = pf' j pos) (j : Fin k) :
    readSet pf Q j = readSet pf' Q j := by
  ext pos; rw [mem_readSet, mem_readSet, run_eq_of_agree_readSet h]

/-- **Locality (non-adaptive form).** A query tree reading inside `R` sees only the cells of `R`. -/
theorem run_eq_of_agreeOn {R : (j : Fin k) → Finset (Fin (len (j.val + 1)))}
    {Q : Query Sym len k} {pf pf' : Seq (ProofString Sym len) k} (hQ : ReadsWithin R Q)
    (hA : AgreeOn R pf pf') : Q.run pf = Q.run pf' :=
  run_eq_of_agree_readSet fun j pos hpos => hA j pos (readSet_subset_of_readsWithin hQ pf j hpos)

/-! ## Composition -/

/-- run `Q`, then the continuation chosen by `Q`'s bit -/
def bind (Q : Query Sym len k) (f : Bool → Query Sym len k) : Query Sym len k :=
  match Q with
  | .done b => f b
  | .read j p next => .read j p (fun a => bind (next a) f)

/-! ## Flattened vector reads -/

/-- read positions `ps` of string `j` in order, then continue on the list of answers -/
def readVec (j : Fin k) :
    List (Fin (len (j.val + 1))) → (List (Sym (j.val + 1)) → Query Sym len k) → Query Sym len k
  | [], cont => cont []
  | p :: ps, cont => .read j p (fun a => readVec j ps (fun as => cont (a :: as)))

end QueryLemmas

/-! ## Contract bridge -/

/-- read lists of card `≤ q` give the contract's `QueryComplexity q` -/
theorem queryComplexity_of_readsWithin {Stmt Wit Coins : Type} {Sym : ℕ → Type} {len : ℕ → ℕ}
    {Rand : ℕ → Type} (π : IOP Stmt Wit Sym len Rand Coins)
    (L : Stmt → Seq Rand π.rounds → (j : Fin π.rounds) → Finset (Fin (len (j.val + 1))))
    (hL : ∀ x ρ, ReadsWithin (L x ρ) (π.verifier x ρ)) (q : ℕ → Stmt → ℕ)
    (hq : ∀ x ρ j, (L x ρ j).card ≤ q (j.val + 1) x) : π.QueryComplexity q :=
  fun x ρ pf j => le_trans (card_readSet_le (hL x ρ) pf j) (hq x ρ j)

/-! ## A non-adaptive read program over a fixed symbol type -/

section ReadProgram
variable {F : Type} {len : ℕ → ℕ} {k : ℕ}

/-- a cell address `(j, pos)`: position `pos` of proof string `j` -/
abbrev Pos (len : ℕ → ℕ) (k : ℕ) : Type := Σ j : Fin k, Fin (len (j.val + 1))

/-- overwrite one cell (indices compared by value: no cast) -/
def setCell (A : Seq (ProofString (fun _ => F) len) k) (j : Fin k) (pos : Fin (len (j.val + 1)))
    (a : F) : Seq (ProofString (fun _ => F) len) k :=
  fun j' pos' => if j'.val = j.val ∧ pos'.val = pos.val then a else A j' pos'

/-- read the cells of `L` in order, recording each answer into `A`; then `done (cont A)` -/
def readAll (cont : Seq (ProofString (fun _ => F) len) k → Bool) :
    List (Pos len k) → Seq (ProofString (fun _ => F) len) k → Query (fun _ => F) len k
  | [], A => .done (cont A)
  | e :: L, A => .read e.1 e.2 (fun a => readAll cont L (setCell A e.1 e.2 a))

/-- the record of a run of `readAll` on `pf`: `A` overwritten by `pf` at the cells of `L` -/
def overlay (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) : Seq (ProofString (fun _ => F) len) k :=
  L.foldl (fun acc e => setCell acc e.1 e.2 (pf e.1 e.2)) A

theorem run_readAll_fst (cont : Seq (ProofString (fun _ => F) len) k → Bool)
    (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) :
    ((readAll cont L A).run pf).1 = cont (overlay pf L A) := by
  induction L generalizing A with
  | nil => rfl
  | cons e L ih => exact ih _

/-- `(j, pos)` is a cell of `L` (index comparison by value) -/
def InL (L : List (Pos len k)) (j : Fin k) (pos : Fin (len (j.val + 1))) : Prop :=
  ∃ e ∈ L, e.1.val = j.val ∧ e.2.val = pos.val

theorem seq_apply_congr (pf : Seq (ProofString (fun _ => F) len) k) {j j' : Fin k}
    {pos : Fin (len (j.val + 1))} {pos' : Fin (len (j'.val + 1))} (hj : j.val = j'.val)
    (hp : pos.val = pos'.val) : pf j pos = pf j' pos' := by
  obtain rfl : j = j' := Fin.ext hj
  obtain rfl : pos = pos' := Fin.ext hp
  rfl

theorem overlay_of_InL (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) {j : Fin k} {pos : Fin (len (j.val + 1))}
    (h : InL L j pos) : overlay pf L A j pos = pf j pos := by
  induction L generalizing A with
  | nil => obtain ⟨e, he, -⟩ := h; simp at he
  | cons e L ih =>
    show overlay pf L (setCell A e.1 e.2 (pf e.1 e.2)) j pos = pf j pos
    by_cases hL : InL L j pos
    · exact ih _ hL
    · obtain ⟨e', he', h1, h2⟩ := h
      rcases List.mem_cons.1 he' with rfl | he''
      · have hnil : ∀ (L' : List (Pos len k)) (A' : Seq (ProofString (fun _ => F) len) k),
            ¬ InL L' j pos → overlay pf L' A' j pos = A' j pos := by
          intro L'
          induction L' with
          | nil => intro A' _; rfl
          | cons e'' L'' ih' =>
            intro A' hn
            show overlay pf L'' (setCell A' e''.1 e''.2 (pf e''.1 e''.2)) j pos = A' j pos
            rw [ih' _ (fun hh => hn (by
              obtain ⟨e3, he3, h3, h4⟩ := hh
              exact ⟨e3, List.mem_cons_of_mem _ he3, h3, h4⟩))]
            have hne : ¬ (j.val = e''.1.val ∧ pos.val = e''.2.val) := fun hh =>
              hn ⟨e'', List.mem_cons_self, hh.1.symm, hh.2.symm⟩
            exact ite_eq_right_of_eq_false _ _ (eq_false hne)
        rw [hnil L _ hL]
        simp only [setCell]
        split_ifs with hh
        · exact seq_apply_congr pf h1 h2
        · exact absurd ⟨h1.symm, h2.symm⟩ hh
      · exact absurd ⟨e', he'', h1, h2⟩ hL

/-- every read of `readAll` is inside `R` when the cells of `L` are -/
theorem readsWithin_readAll (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (cont : Seq (ProofString (fun _ => F) len) k → Bool) (L : List (Pos len k))
    (hL : ∀ e ∈ L, e.2 ∈ R e.1) (A : Seq (ProofString (fun _ => F) len) k) :
    ReadsWithin R (readAll cont L A) := by
  induction L generalizing A with
  | nil => trivial
  | cons e L ih =>
    exact ⟨hL e List.mem_cons_self,
      fun a => ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) _⟩

/-- the distinct cells read by `readAll` on ANY proof sequence are exactly the cells of `L` -/
theorem mem_readSet_readAll (cont : Seq (ProofString (fun _ => F) len) k → Bool)
    (pf : Seq (ProofString (fun _ => F) len) k) (L : List (Pos len k))
    (A : Seq (ProofString (fun _ => F) len) k) (j : Fin k) (pos : Fin (len (j.val + 1))) :
    pos ∈ readSet pf (readAll cont L A) j ↔ InL L j pos := by
  induction L generalizing A with
  | nil => simp [readAll, InL]
  | cons e L ih =>
    obtain ⟨j0, p0⟩ := e
    show pos ∈ readSet pf (Query.read j0 p0 (fun a => readAll cont L (setCell A j0 p0 a))) j ↔ _
    by_cases hj : j = j0
    · subst hj
      rw [readSet_read_self, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨e, he, h1, h2⟩)
        · exact ⟨⟨j, pos⟩, List.mem_cons_self, rfl, rfl⟩
        · exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
      · rintro ⟨e, he, h1, h2⟩
        rcases List.mem_cons.1 he with rfl | he'
        · exact Or.inl (Fin.ext h2.symm)
        · exact Or.inr ⟨e, he', h1, h2⟩
    · rw [readSet_read_of_ne pf p0 _ hj, ih]
      constructor
      · rintro ⟨e, he, h1, h2⟩
        exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
      · rintro ⟨e, he, h1, h2⟩
        rcases List.mem_cons.1 he with rfl | he'
        · exact absurd (Fin.ext h1.symm) hj
        · exact ⟨e, he', h1, h2⟩

/-- the cells of a read list, round by round, each round in increasing position -/
def posList (R : (j : Fin k) → Finset (Fin (len (j.val + 1)))) : List (Pos len k) :=
  (List.finRange k).flatMap (fun j => ((R j).sort (· ≤ ·)).map (fun pos => (⟨j, pos⟩ : Pos len k)))

theorem mem_posList (R : (j : Fin k) → Finset (Fin (len (j.val + 1)))) (e : Pos len k) :
    e ∈ posList R ↔ e.2 ∈ R e.1 := by
  simp only [posList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Finset.mem_sort]
  constructor
  · rintro ⟨j, pos, hpos, rfl⟩
    exact hpos
  · intro h
    exact ⟨e.1, e.2, h, rfl⟩

theorem InL_posList (R : (j : Fin k) → Finset (Fin (len (j.val + 1)))) (j : Fin k)
    (pos : Fin (len (j.val + 1))) : InL (posList R) j pos ↔ pos ∈ R j := by
  constructor
  · rintro ⟨⟨j', pos'⟩, he, h1, h2⟩
    rw [mem_posList] at he
    obtain rfl : j' = j := Fin.ext h1
    obtain rfl : pos' = pos := Fin.ext h2
    exact he
  · intro h
    exact ⟨⟨j, pos⟩, (mem_posList R _).2 h, rfl, rfl⟩

theorem agreeOn_overlay (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (pf A : Seq (ProofString (fun _ => F) len) k) : AgreeOn R (overlay pf (posList R) A) pf :=
  fun _ _ h => overlay_of_InL pf _ A ((InL_posList R _ _).2 h)

variable [Zero F]

/-- **The non-adaptive read program**: read every cell of `R` once (positions are fixed by `R`
alone, never by an answer), then output `dec` of the answers (unread cells `0`). Total: every
proof sequence reaches a leaf after the same reads. -/
def readThenDecide (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool) : Query (fun _ => F) len k :=
  readAll dec (posList R) (fun _ _ => 0)

theorem readsWithin_readThenDecide (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool) : ReadsWithin R (readThenDecide R dec) :=
  readsWithin_readAll R dec _ (fun e he => (mem_posList R e).1 he) _

/-- the distinct cells read on every path (any proof sequence, accept or reject) are exactly `R` -/
theorem readSet_readThenDecide (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool) (pf : Seq (ProofString (fun _ => F) len) k)
    (j : Fin k) : readSet pf (readThenDecide R dec) j = R j := by
  ext pos
  rw [readThenDecide, mem_readSet_readAll, InL_posList]

/-- the answer table: the TRUE cells of `R`, `none` elsewhere (repeated slots are one cell) -/
theorem run_readThenDecide_snd (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool) (pf : Seq (ProofString (fun _ => F) len) k)
    (j : Fin k) (pos : Fin (len (j.val + 1))) :
    ((readThenDecide R dec).run pf).2 j pos = if pos ∈ R j then some (pf j pos) else none := by
  rw [run_snd_eq, readSet_readThenDecide]

/-- **decision bit**: on an ARBITRARY proof sequence, a `dec` that only depends on the cells of
`R` is computed exactly -/
theorem run_readThenDecide_fst (R : (j : Fin k) → Finset (Fin (len (j.val + 1))))
    (dec : Seq (ProofString (fun _ => F) len) k → Bool)
    (hloc : ∀ pf pf', AgreeOn R pf pf' → dec pf = dec pf')
    (pf : Seq (ProofString (fun _ => F) len) k) : ((readThenDecide R dec).run pf).1 = dec pf := by
  rw [readThenDecide, run_readAll_fst]
  exact hloc _ _ (agreeOn_overlay R pf _)

end ReadProgram

/-! ## Example: a program with a repeated read and an adaptive read

Three proof positions in one proof string over `ℕ`. The program reads position `0`, then reads
position `1` or `2` depending on the answer (adaptive), then reads position `0` again (repeated)
and accepts iff the second answer equals the first. -/

namespace Example

/-- one proof string of length 3 over `ℕ` -/
abbrev Sym : ℕ → Type := fun _ => ℕ
abbrev len : ℕ → ℕ := fun _ => 3

/-- read `0`; read `1` or `2` depending on the answer; read `0` again; compare the two reads of `0` -/
def prog : Query Sym len 1 :=
  .read 0 0 fun a => .read 0 (if a = 0 then 1 else 2) fun _ => .read 0 0 fun c => .done (a == c)

/-- two oracles that differ only on position `2`, which `prog` never reads on `pf` -/
def pf : Seq (ProofString Sym len) 1 := fun _ _ => 0
def pf' : Seq (ProofString Sym len) 1 := fun _ p => if p.val = 2 then 7 else 0

/-- the first-read answer is `0`, so the adaptive read goes to position `1`; the repeated read of `0`
counts once: the read set is `{0, 1}` -/
theorem readSet_prog : readSet pf prog 0 = {0, 1} := by
  have h : ∀ q : Fin 3, ((prog.run pf).2 0 q).isSome ↔ q = 0 ∨ q = 1 := by
    intro q
    simp [prog, run_read_snd_self, pf]
    decide +revert
  ext q
  simp [mem_readSet, h]

/-- the program accepts on `pf` -/
example : (prog.run pf).1 = true := rfl

/-- locality: `pf'` agrees with `pf` on the read set, so decision and answer table coincide -/
example : prog.run pf = prog.run pf' := by
  refine run_eq_of_agree_readSet fun j pos hpos => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [readSet_prog] at hpos
  fin_cases pos <;> simp_all [pf, pf']

/-- the repeated read law on the program: dropping the second read of `0` changes nothing -/
example (next : ℕ → ℕ → Query Sym len 1) (g : Seq (ProofString Sym len) 1) :
    (Query.read 0 0 (fun a => Query.read 0 0 (fun a' => next a a')) : Query Sym len 1).run g =
      (Query.read 0 0 (fun a => next a a)).run g := run_read_repeat g 0 0 next

end Example

end IOPKnowledge.Query
