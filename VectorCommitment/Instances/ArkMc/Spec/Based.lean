import VectorCommitment.Instances.ArkMc.Spec.Contract

/-! # The based construction

Each symbol is hashed with its salt under its leaf separator (level `d`, count
`1`); the leaf digests are then committed directly. An opening reveals the
queried symbols and salts, and the direct opening of the leaf digests.
-/
namespace ArkMc

variable {α Sym Salt : Type}

/-- A leaf hasher: separator, symbol, salt. -/
abbrev LeafHash (α Sym Salt : Type) := Sep → Sym → Salt → α

/-- The leaf digests of a message of `n` symbols. -/
def leafDigests (c : Config α) (h : LeafHash α Sym Salt) (n : Nat) (msg : List Sym) (salts : List Salt) :
    List α :=
  (msg.zip salts).zipIdx.map fun p => h (c.sep n c.depth p.2 1) p.1.1 p.1.2

/-- `MT.Commit^based`: the cap, the salts and every layer. -/
def commitBased (c : Config α) (h : LeafHash α Sym Salt) (msg : List Sym) (salts : List Salt) :
    List α × List Salt × List (List α) :=
  let r := commit c (leafDigests c h msg.length msg salts)
  (r.1, salts, r.2)

/-- `MT.Open^based`: the queried salts and the direct opening of the leaf digests
(the queried symbols are the claimed values). -/
def openBased (c : Config α) (h : LeafHash α Sym Salt) (msg : List Sym) (salts : List Salt)
    (qs : List Nat) : List Salt × List (List α) :=
  (values salts qs, openProof c (leafDigests c h msg.length msg salts) qs)

/-- The leaf digests the verifier recomputes from the opened symbols and salts. -/
def queriedLeaves (c : Config α) (h : LeafHash α Sym Salt) (n : Nat) (qs : List Nat)
    (xs : List Sym) (rs : List Salt) : List α :=
  (qs.zip (xs.zip rs)).map fun p => h (c.sep n c.depth p.1 1) p.2.1 p.2.2

/-- `MT.Verify^based`. -/
def verifyBased [DecidableEq α] (c : Config α) (h : LeafHash α Sym Salt) (cap : List α) (n : Nat)
    (qs : List Nat) (xs : List Sym) (rs : List Salt) (pf : List (List α)) : Bool :=
  xs.length == qs.length && rs.length == qs.length &&
    verify c cap n qs (queriedLeaves c h n qs xs rs) pf

theorem leafDigests_getElem? (c : Config α) (h : LeafHash α Sym Salt) (n : Nat) {msg : List Sym}
    {salts : List Salt} (hl : msg.length = salts.length) {q : Nat} (hq : q < msg.length) :
    (leafDigests c h n msg salts)[q]? = some (h (c.sep n c.depth q 1) msg[q] (salts[q]'(hl ▸ hq))) := by
  have hlen : q < (leafDigests c h n msg salts).length := by
    simp only [leafDigests, List.length_map, List.length_zipIdx, List.length_zip]; omega
  rw [List.getElem?_eq_getElem hlen]
  simp [leafDigests]

theorem values_leafDigests (c : Config α) (h : LeafHash α Sym Salt) (n : Nat) {msg : List Sym}
    {salts : List Salt} (hl : msg.length = salts.length) :
    ∀ (qs : List Nat), (∀ q ∈ qs, q < msg.length) →
      values (leafDigests c h n msg salts) qs = queriedLeaves c h n qs (values msg qs) (values salts qs)
  | [], _ => rfl
  | q :: qs, hr => by
    have hq : q < msg.length := hr q (by simp)
    have ih := values_leafDigests c h n hl qs (fun q' h' => hr q' (by simp [h']))
    simp only [values, queriedLeaves, List.filterMap_cons, leafDigests_getElem? c h n hl hq,
      List.getElem?_eq_getElem hq, List.getElem?_eq_getElem (hl ▸ hq)] at ih ⊢
    simp only [List.zip_cons_cons, List.map_cons, ih]

/-- **Completeness** (book, Lemma "MT is complete", based construction), for
every salt vector. -/
theorem complete_based [DecidableEq α] (c : Config α) (h : LeafHash α Sym Salt) (msg : List Sym)
    (salts : List Salt) (hl : msg.length = salts.length) (qs : List Nat)
    (hv : c.valid msg.length = true) (hne : qs ≠ []) (hs : qs.Pairwise (· < ·))
    (hr : ∀ q ∈ qs, q < msg.length) :
    verifyBased c h (commitBased c h msg salts).1 msg.length qs (values msg qs)
      (openBased c h msg salts qs).1 (openBased c h msg salts qs).2 = true := by
  have hlen : (leafDigests c h msg.length msg salts).length = msg.length := by
    simp [leafDigests, hl]
  have hc := complete c (leafDigests c h msg.length msg salts) qs (by rw [hlen]; exact hv) hne hs
    (by rw [hlen]; exact hr)
  rw [hlen, values_leafDigests c h msg.length hl qs hr] at hc
  simp only [verifyBased, commitBased, openBased, values_length msg qs hr,
    values_length salts qs (by rw [← hl]; exact hr), beq_self_eq_true, Bool.true_and]
  exact hc

/-- A leaf hasher maps two distinct (symbol, salt) pairs to one digest under one
leaf separator of this configuration. -/
def LeafCollides (c : Config α) (h : LeafHash α Sym Salt) (n : Nat) : Prop :=
  ∃ (i : Nat) (x x' : Sym) (r r' : Salt), (x, r) ≠ (x', r') ∧
    h (c.sep n c.depth i 1) x r = h (c.sep n c.depth i 1) x' r'

theorem mem_queriedLeaves (c : Config α) (h : LeafHash α Sym Salt) (n : Nat) {qs : List Nat}
    {xs : List Sym} {rs : List Salt} (hl : rs.length = qs.length) {i : Nat} {x : Sym}
    (hm : (i, x) ∈ qs.zip xs) :
    ∃ r, (i, h (c.sep n c.depth i 1) x r) ∈ qs.zip (queriedLeaves c h n qs xs rs) := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hm
  simp only [List.length_zip, List.getElem_zip, Prod.mk.injEq] at hk e
  have hkr : k < rs.length := by omega
  refine ⟨rs[k], List.mem_iff_getElem.mpr ⟨k, by simp [queriedLeaves]; omega, ?_⟩⟩
  simp [queriedLeaves, List.getElem_zip, e.1, e.2]

/-- **Colliding paths**, based construction: two accepted based openings of one
commitment that claim different symbols at a common position determine a
collision of the leaf hasher or of a level hasher. -/
theorem colliding_paths_based [DecidableEq α] (c : Config α) (h : LeafHash α Sym Salt)
    (cap : List α) (n : Nat) {qs₁ qs₂ : List Nat} {xs₁ xs₂ : List Sym} {rs₁ rs₂ : List Salt}
    {pf₁ pf₂ : List (List α)}
    (h₁ : verifyBased c h cap n qs₁ xs₁ rs₁ pf₁ = true) (h₂ : verifyBased c h cap n qs₂ xs₂ rs₂ pf₂ = true)
    {i : Nat} {x y : Sym} (hx : (i, x) ∈ qs₁.zip xs₁) (hy : (i, y) ∈ qs₂.zip xs₂) (hxy : x ≠ y) :
    LeafCollides c h n ∨ ∃ L ∈ c.levels, Collides c n L := by
  simp only [verifyBased, Bool.and_eq_true, beq_iff_eq] at h₁ h₂
  obtain ⟨⟨_, hr₁⟩, hv₁⟩ := h₁
  obtain ⟨⟨_, hr₂⟩, hv₂⟩ := h₂
  obtain ⟨r₁, hm₁⟩ := mem_queriedLeaves c h n hr₁ hx
  obtain ⟨r₂, hm₂⟩ := mem_queriedLeaves c h n hr₂ hy
  by_cases he : h (c.sep n c.depth i 1) x r₁ = h (c.sep n c.depth i 1) y r₂
  · exact Or.inl ⟨i, x, y, r₁, r₂, fun e => hxy (Prod.mk.inj e).1, he⟩
  · exact Or.inr (colliding_paths c cap n hv₁ hv₂ hm₁ hm₂ he)

end ArkMc
