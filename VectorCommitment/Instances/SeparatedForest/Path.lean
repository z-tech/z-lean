import VectorCommitment.Instances.SeparatedForest.Forest

namespace SeparatedForest

/-- A path witnessed by hash queries in one shared trace. The level and slot
determine the parent separator and whether the current digest is the left child. -/
def TracedPath (p : Profile r d) (t : TreeSpec) (seen : List UInt8 → Bytes d → Prop) :
    Nat → Nat → Bytes d → Bytes d → Prop
  | 0, _, current, root => current = root
  | level+1, i, current, root => ∃ sibling,
    let input := if i % 2 = 0 then parentInput p t level (i/2) current sibling
                 else parentInput p t level (i/2) sibling current
    seen input (p.nodeHash input) ∧ TracedPath p t seen level (i/2) (p.nodeHash input) root

theorem tracedPath_unique (p : Profile r d) (t : TreeSpec) {seen : List UInt8 → Bytes d → Prop}
    (unique : ∀ {x y h}, seen x h → seen y h → x = y)
    (level i : Nat) {a b root : Bytes d}
    (ha : TracedPath p t seen level i a root) (hb : TracedPath p t seen level i b root) :
    a = b := by
  induction level generalizing i a b with
  | zero => exact ha.trans hb.symm
  | succ level ih =>
    obtain ⟨sa, qa, pa⟩ := ha
    obtain ⟨sb, qb, pb⟩ := hb
    have eqHash := ih (i/2) pa pb
    have eqInput := unique (eqHash ▸ qa) qb
    by_cases parity : i % 2 = 0
    · simp only [parity, ↓reduceIte] at eqInput
      exact (vertexInput_inj _ eqInput).1
    · simp only [parity, ↓reduceIte] at eqInput
      exact (vertexInput_inj _ eqInput).2

/-- Binding for two recorded paths at the same row. A batch-verifier reduction
must establish these path premises from its two accepting executions. -/
theorem collision_of_conflicting_paths (p : Profile r d) (t : TreeSpec) (i : Nat)
    (seen : List UInt8 → Bytes d → Prop) (a b : Bytes r) (sa sb : Salt) (root : Bytes d)
    (qa : seen (leafInput p t i a sa) (p.leafHash (leafInput p t i a sa)))
    (qb : seen (leafInput p t i b sb) (p.leafHash (leafInput p t i b sb)))
    (pa : TracedPath p t seen t.depth i (p.leafHash (leafInput p t i a sa)) root)
    (pb : TracedPath p t seen t.depth i (p.leafHash (leafInput p t i b sb)) root)
    (conflict : a ≠ b) : ∃ x y h, seen x h ∧ seen y h ∧ x ≠ y := by
  classical
  apply Classical.byContradiction
  intro noCollision
  have unique : ∀ {x y h}, seen x h → seen y h → x = y := by
    intro x y h hx hy
    exact Classical.byContradiction (fun ne => noCollision ⟨x, y, h, hx, hy, ne⟩)
  have eqHash := tracedPath_unique p t (seen := seen) unique t.depth i pa pb
  exact conflict (vertexInput_inj _ (unique (eqHash ▸ qa) qb)).1

end SeparatedForest
