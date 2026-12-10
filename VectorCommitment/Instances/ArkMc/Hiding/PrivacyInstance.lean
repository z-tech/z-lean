import VectorCommitment.Instances.ArkMc.Hiding.PrivacyForest

/-! # Hiding of the based construction: the instance

The symbolic and the real view of the instance, its forest, its vertex lists,
and distinct oracle inputs of distinct vertices. Part of the proof of
`privacy_rom'` in `Privacy.lean`.
-/

/-! ## The instance: symbolic view and the real view -/

namespace ArkMc.Privacy

open Tm LazyOracle

section Instance

variable {κ : Nat} (r : RomConfig κ) (n : Nat)

def symCfg : Config Tm := ⟨r.pid, r.sid, r.arities.map symLevel, r.capWidth, r.carry⟩

/-- The plan as `(level, arity, carry)`, bottom level first. -/
def planP : List (Nat × Nat × Bool) :=
  ((List.range r.arities.length).zip (r.arities.zip (r.carry n))).reverse

def leavesT : List Tm := (List.range n).map Tm.leaf

/-- The symbolic opening: the layers with flags and the siblings. -/
def openT (qs : List Nat) : List (List Tm) × List (Bool × Tm) :=
  openUp (symCfg r) n ((planP r n).map fun e => (e.1, symLevel e.2.1, e.2.2)) (marks qs (leavesT n))

def capT (qs : List Nat) : List Tm := (openT r n qs).2.map Prod.snd
def pfT (qs : List Nat) : List (List Tm) := (openT r n qs).1

theorem at_plan (H : List UInt8 → Digest κ) : (r.at H).plan ((r.at H).carry n) =
    (planP r n).map fun e => (e.1, romLevel r.enc r.width H e.2.1, e.2.2) :=
  plan_eq (r.at H) (romLevel r.enc r.width H) r.arities rfl (r.carry n)

variable {m s : Nat} (sb : List.Vector Bool s → List UInt8) (fixed : List.Vector Bool s)
  (msgL : List (Vector UInt8 m)) (g : Fin n → List.Vector Bool s)

def leafSep (i : Nat) : Sep := ⟨r.pid, r.sid, n, r.arities.length, i, 1⟩

def saltAt (i : Nat) : List.Vector Bool s := if h : i < n then g ⟨i, h⟩ else fixed

/-- The oracle input of a vertex, given the digests `a` of its children. -/
def inp (a : Tm → Digest κ) : Tm → List UInt8
  | .leaf i => (leafSep r n i).bytes ++ sb (saltAt n fixed g i) ++ (msgL.getD i (Vector.replicate m 0)).toList
  | .node s' ar cs => s'.bytes ++ (cs.map fun c => r.enc (a c)).flatten ++
      List.replicate ((ar - cs.length) * r.width) 0

-- The digest of a vertex under a fixed oracle.
mutual
def ev (H : List UInt8 → Digest κ) : Tm → Digest κ
  | .leaf i => H ((leafSep r n i).bytes ++ sb (saltAt n fixed g i) ++
      (msgL.getD i (Vector.replicate m 0)).toList)
  | .node s' ar cs => H (s'.bytes ++ ((evL H cs).map r.enc).flatten ++
      List.replicate ((ar - cs.length) * r.width) 0)
def evL (H : List UInt8 → Digest κ) : List Tm → List (Digest κ)
  | [] => []
  | t :: ts => ev H t :: evL H ts
end

theorem evL_eq (H : List UInt8 → Digest κ) (ts : List Tm) :
    evL r n sb fixed msgL g H ts = ts.map (ev r n sb fixed msgL g H) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [evL, ih]

theorem ev_eq (H : List UInt8 → Digest κ) (t : Tm) :
    ev r n sb fixed msgL g H t = H (inp r n sb fixed msgL g (ev r n sb fixed msgL g H) t) := by
  cases t with
  | leaf i => rfl
  | node s' ar cs => simp [ev, inp, evL_eq, List.map_map, Function.comp_def]

/-- The view as a function of the vertex digests and the salts. -/
def viewOf (qs : List Nat) (a : Tm → Digest κ) :
    List (Digest κ) × (List (List.Vector Bool s) × List (List (Digest κ))) :=
  ((capT r n qs).map a, (ArkMc.values (List.ofFn g) qs, (pfT r n qs).map (List.map a)))

theorem leafDigests_eq (H : List UInt8 → Digest κ) (hl : msgL.length = n) :
    leafDigests (r.at H) (romLeaf H sb) n msgL (List.ofFn g) =
      (leavesT n).map (ev r n sb fixed msgL g H) := by
  apply List.ext_getElem
  · simp [leafDigests, leavesT, hl]
  · intro i h1 h2
    have hi : i < n := by simpa [leavesT] using h2
    simp only [leafDigests, leavesT, List.getElem_map, List.getElem_zipIdx, List.getElem_zip,
      List.getElem_range, List.getElem_ofFn, ev, romLeaf, saltAt, dif_pos hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < msgL.length by omega),
      Config.sep, Config.depth, RomConfig.at, leafSep]

/-- **The real view is the symbolic view, interpreted.** -/
theorem realView_eq (H : List UInt8 → Digest κ) (hl : msgL.length = n) (qs : List Nat) :
    ((commitBased (r.at H) (romLeaf H sb) msgL (List.ofFn g)).1,
      openBased (r.at H) (romLeaf H sb) msgL (List.ofFn g) qs) =
      viewOf r n g qs (ev r n sb fixed msgL g H) := by
  have hnat := openUp_map (ev r n sb fixed msgL g H) (symCfg r) (r.at H) rfl rfl n symLevel
    (romLevel r.enc r.width H) (fun _ => rfl)
    (fun a s' cs => by simp [symLevel, romLevel, ev, evL_eq]) (planP r n) (marks qs (leavesT n))
  rw [← marks_map, ← at_plan] at hnat
  have hLD := leafDigests_eq r n sb fixed msgL g H hl
  have hlen : (leafDigests (r.at H) (romLeaf H sb) n msgL (List.ofFn g)).length = n := by
    rw [hLD]; simp [leavesT]
  simp only [commitBased, openBased, hl, viewOf, capT, pfT, openT, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · first | rfl | trivial
  · rw [openProof, hlen, hLD, hnat]
  · rw [commit_fst_eq _ qs, hlen, hLD, hnat]
    simp [fl, List.map_map, Function.comp_def]

end Instance

end ArkMc.Privacy

/-! ## The forest of the instance -/

namespace ArkMc.Privacy

open Tm LazyOracle

section InstanceForest

variable {κ : Nat} (r : RomConfig κ) (n : Nat)

theorem pairwise_zip_fst {α β : Type} {R : α → α → Prop} :
    ∀ (l : List α) (m : List β), l.Pairwise R → (l.zip m).Pairwise (fun p q => R p.1 q.1)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: l, y :: m, h => by
    rw [List.zip_cons_cons, List.pairwise_cons]
    have h' := List.pairwise_cons.mp h
    exact ⟨fun p hp => h'.1 p.1 (List.of_mem_zip hp).1, pairwise_zip_fst l m h'.2⟩

theorem planP_dec : (planP r n).Pairwise (fun e e' => e'.1 < e.1) := by
  rw [planP, List.pairwise_reverse]
  exact pairwise_zip_fst _ _ List.pairwise_lt_range

theorem planP_lt : ∀ e ∈ planP r n, e.1 < r.arities.length := by
  intro e he
  rw [planP, List.mem_reverse] at he
  exact List.mem_range.mp (List.of_mem_zip he).1

theorem vertexCount_eq (H : List UInt8 → Digest κ) :
    (r.at H).vertexCount n = ((planP r n).foldl (fun acc e => vstep acc e.2.1 e.2.2) (n, 0)).2 := by
  unfold Config.vertexCount
  rw [at_plan, List.foldl_map]
  rfl

theorem occL_leaves (k : Nat) : occL (leavesT k) = leavesT k := by
  rw [occL_eq]
  unfold leavesT
  generalize List.range k = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.flatMap_cons, occ, ih]; rfl

theorem good_init (qs : List Nat) :
    Good r.pid r.sid n qs r.arities.length r.arities.length (marks qs (leavesT n)) [] := by
  have hm : (marks qs (leavesT n)).map Prod.snd ++ [] = leavesT n := by rw [marks_snd, List.append_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [hm]
  all_goals try rw [occL_leaves]
  · exact (List.nodup_range).map (fun _ _ h => Tm.leaf.inj h)
  · intro s a cs h; simp [leavesT] at h
  · intro t ht t' _ hn _ _ _
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    simp [isNode] at hn
  · intro i h; simpa [leavesT] using h
  · intro p hp
    simp only [marks, leavesT, List.mem_map] at hp
    obtain ⟨⟨t, i⟩, hti, rfl⟩ := hp
    have := List.mem_zipIdx hti
    simp only [List.length_map, List.length_range] at this
    obtain ⟨_, hi, he⟩ := this
    simp only [zero_add] at he hi
    rw [List.getElem_map, List.getElem_range] at he
    subst he
    simp [op_leaf]
  · simp [marks, leavesT]

theorem forest_inst (qs : List Nat) : ∃ D' : List Tm,
    Good r.pid r.sid n qs r.arities.length 0 (openT r n qs).2 D' ∧
    (∀ w ∈ (pfT r n qs).flatten, op qs w = false ∧
      ∃ u ∈ occL ((openT r n qs).2.map Prod.snd ++ D'), op qs u = true ∧ w ∈ ch u) ∧
    (occL ((openT r n qs).2.map Prod.snd ++ D')).countP isNode =
      ((planP r n).foldl (fun acc e => vstep acc e.2.1 e.2.2) (n, 0)).2 := by
  obtain ⟨lo', D', hg, _, hem, hcnt⟩ := forest r.pid r.sid n qs (symCfg r) rfl rfl r.arities.length
    (planP r n) (planP_dec r n) (planP_lt r n) _ _ [] (good_init r n qs) (planP_lt r n)
  refine ⟨D', ⟨hg.nodup, fun s a cs h => ?_, hg.inj, hg.leaf, hg.flags, hg.width⟩, hem, ?_⟩
  · obtain ⟨_, h2⟩ := hg.node s a cs h
    exact ⟨Nat.zero_le _, h2⟩
  · simp only [openT]
    have h1 : (marks qs (leavesT n)).length = n := by simp [marks, leavesT]
    have h2 : (occL ((marks qs (leavesT n)).map Prod.snd ++ [])).countP isNode = 0 := by
      rw [marks_snd, List.append_nil, occL_leaves]
      simp [leavesT, isNode]
    rw [hcnt, h1, h2]

/-- The dropped items (a witness). -/
noncomputable def dropT (qs : List Nat) : List Tm := Classical.choose (forest_inst r n qs)

/-- Every subterm occurrence of the layers that ever existed. -/
noncomputable def U (qs : List Nat) : List Tm := occL ((openT r n qs).2.map Prod.snd ++ dropT r n qs)

theorem U_spec (qs : List Nat) :
    Good r.pid r.sid n qs r.arities.length 0 (openT r n qs).2 (dropT r n qs) ∧
    (∀ w ∈ (pfT r n qs).flatten, op qs w = false ∧ ∃ u ∈ U r n qs, op qs u = true ∧ w ∈ ch u) ∧
    (U r n qs).countP isNode = ((planP r n).foldl (fun acc e => vstep acc e.2.1 e.2.2) (n, 0)).2 :=
  Classical.choose_spec (forest_inst r n qs)

end InstanceForest

end ArkMc.Privacy

/-! ## The vertex lists -/

namespace ArkMc.Privacy

open Tm LazyOracle

section Vertices

variable {κ : Nat} (r : RomConfig κ) (n : Nat) (qs : List Nat)

/-- All vertices, smaller terms first (so children come before parents). -/
noncomputable def Tall : List Tm := (U r n qs).mergeSort (fun x y => decide (sz x ≤ sz y))
/-- The hidden vertices: no opened position below. -/
noncomputable def TH : List Tm := (Tall r n qs).filter (fun t => !op qs t)
/-- The opened vertices. -/
noncomputable def TO : List Tm := (Tall r n qs).filter (op qs)

theorem mem_Tall {t : Tm} : t ∈ Tall r n qs ↔ t ∈ U r n qs := List.mem_mergeSort

theorem U_nodup : (U r n qs).Nodup := (U_spec r n qs).1.nodup

theorem Tall_nodup : (Tall r n qs).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (U_nodup r n qs)

theorem Tall_sorted : (Tall r n qs).Pairwise (fun x y => decide (sz x ≤ sz y) = true) :=
  List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) _

theorem mem_THO {t : Tm} : t ∈ TH r n qs ++ TO r n qs ↔ t ∈ U r n qs := by
  simp only [TH, TO, List.mem_append, List.mem_filter, mem_Tall]
  cases op qs t <;> simp

theorem THO_nodup : (TH r n qs ++ TO r n qs).Nodup := by
  rw [List.nodup_append]
  refine ⟨(Tall_nodup r n qs).filter _, (Tall_nodup r n qs).filter _, ?_⟩
  intro x hx y hy e
  subst e
  simp only [TH, TO, List.mem_filter] at hx hy
  simp [hy.2] at hx

theorem THO_topo : (TH r n qs ++ TO r n qs).Pairwise (fun x y => ¬ y ∈ ch x) := by
  have hs : (Tall r n qs).Pairwise (fun x y => ¬ y ∈ ch x) :=
    (Tall_sorted r n qs).imp fun {x y} h hy => by
      have := sz_lt_of_ch hy; simp at h; omega
  rw [List.pairwise_append]
  refine ⟨hs.sublist List.filter_sublist, hs.sublist List.filter_sublist, ?_⟩
  intro x hx y hy hyx
  simp only [TH, TO, List.mem_filter] at hx hy
  have := op_child qs hyx hy.2
  simp [this] at hx

theorem THO_closed {t w : Tm} (ht : t ∈ TH r n qs ++ TO r n qs) (hw : w ∈ ch t) :
    w ∈ TH r n qs ++ TO r n qs :=
  (mem_THO r n qs).mpr (mem_occL_of_ch ((mem_THO r n qs).mp ht) hw)

theorem cap_mem_U {t : Tm} (ht : t ∈ capT r n qs) : t ∈ U r n qs :=
  mem_occL_of_mem (List.mem_append_left _ ht)

theorem pf_mem_U {t : Tm} (ht : t ∈ (pfT r n qs).flatten) : t ∈ U r n qs := by
  obtain ⟨_, u, hu, _, hw⟩ := (U_spec r n qs).2.1 t ht
  exact mem_occL_of_ch hu hw

theorem U_node {s : Sep} {a : Nat} {cs : List Tm} (h : Tm.node s a cs ∈ U r n qs) :
    s.level < r.arities.length ∧ s.index < n ∧ cs ≠ [] := by
  obtain ⟨_, h2, h3, _, _, _, h4⟩ := (U_spec r n qs).1.node s a cs h
  exact ⟨h2, h3, h4⟩

theorem U_leaf {i : Nat} (h : Tm.leaf i ∈ U r n qs) : i < n := (U_spec r n qs).1.leaf i h

/-- A hidden vertex's first child is hidden and exposed nowhere: not in the
cap, not a sibling in the proof, not a child of an opened vertex. -/
theorem hidden_child {s : Sep} {a : Nat} {w : Tm} {cs : List Tm}
    (ht : Tm.node s a (w :: cs) ∈ TH r n qs) :
    w ∈ TH r n qs ∧ w ∉ capT r n qs ∧ w ∉ (pfT r n qs).flatten ∧ ∀ u ∈ TO r n qs, w ∉ ch u := by
  have htU : Tm.node s a (w :: cs) ∈ U r n qs := (mem_THO r n qs).mp (List.mem_append_left _ ht)
  have hop : op qs (Tm.node s a (w :: cs)) = false := by
    simp only [TH, List.mem_filter] at ht; simpa using ht.2
  have hwch : w ∈ ch (Tm.node s a (w :: cs)) := by simp [ch]
  have hwop : op qs w = false := by
    cases h : op qs w
    · rfl
    · rw [op_child qs hwch h] at hop; exact absurd hop (by simp)
  have hnd := U_nodup r n qs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hwU := mem_occL_of_ch htU hwch
    simp only [TH, List.mem_filter, mem_Tall]
    exact ⟨hwU, by simp [hwop]⟩
  · intro hw
    exact root_not_child hnd (List.mem_append_left _ hw) htU hwch
  · intro hw
    obtain ⟨_, u, hu, hu1, hu2⟩ := (U_spec r n qs).2.1 w hw
    have := unique_parent hnd htU hu hwch hu2
    rw [this] at hop; rw [hop] at hu1; exact absurd hu1 (by simp)
  · intro u hu hwu
    have huU : u ∈ U r n qs := (mem_THO r n qs).mp (List.mem_append_right _ hu)
    have := unique_parent hnd htU huU hwch hwu
    simp only [TO, List.mem_filter] at hu
    rw [← this, hop] at hu; exact absurd hu.2 (by simp)

theorem hidden_leaf {i : Nat} (ht : Tm.leaf i ∈ TH r n qs) : i ∉ qs ∧ i < n := by
  simp only [TH, List.mem_filter, mem_Tall, op_leaf] at ht
  exact ⟨by simpa using ht.2, U_leaf r n qs ht.1⟩

theorem TH_nodes : (TH r n qs).countP isNode ≤ ((planP r n).foldl (fun acc e => vstep acc e.2.1 e.2.2) (n, 0)).2 := by
  rw [← (U_spec r n qs).2.2, ← (List.mergeSort_perm (U r n qs) (fun x y => decide (sz x ≤ sz y))).countP_eq]
  exact List.filter_sublist.countP_le

theorem TH_leaves : (TH r n qs).countP (fun t => !isNode t) ≤ n := by
  have hnd : ((TH r n qs).filter (fun t => !isNode t)).Nodup := ((Tall_nodup r n qs).filter _).filter _
  have hmap : (((TH r n qs).filter (fun t => !isNode t)).map idx).Nodup := by
    refine hnd.map_on ?_
    intro x hx y hy he
    simp only [List.mem_filter] at hx hy
    cases x <;> cases y <;> simp_all [isNode, idx]
  have hsub : (((TH r n qs).filter (fun t => !isNode t)).map idx).toFinset ⊆ Finset.range n := by
    intro i hi
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hi
    obtain ⟨t, ⟨ht, hn⟩, rfl⟩ := hi
    cases t with
    | node => simp [isNode] at hn
    | leaf i => simpa [idx] using (hidden_leaf r n qs ht).2
  rw [List.countP_eq_length_filter, ← List.length_map (f := idx), ← List.toFinset_card_of_nodup hmap]
  simpa using Finset.card_le_card hsub

end Vertices

/-! ## Distinct vertices have distinct oracle inputs -/

section Inputs

variable {κ : Nat} (r : RomConfig κ) (n : Nat) {m s : Nat} (sb : List.Vector Bool s → List UInt8)
  (fixed : List.Vector Bool s) (msgL : List (Vector UInt8 m)) (g : Fin n → List.Vector Bool s)

theorem sep_bytes_li {s t : Sep} (h : s.bytes = t.bytes) (hs1 : s.level < 256 ^ 2)
    (ht1 : t.level < 256 ^ 2) (hs2 : s.index < 256 ^ 8) (ht2 : t.index < 256 ^ 8) :
    s.level = t.level ∧ s.index = t.index := by
  obtain ⟨pid, sid, n, j, i, k⟩ := s
  obtain ⟨pid', sid', n', j', i', k'⟩ := t
  simp only [Sep.bytes, List.append_assoc] at h
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨_, h⟩ := List.append_inj h (by simp)
  obtain ⟨h4, h⟩ := List.append_inj h (by simp)
  obtain ⟨h5, _⟩ := List.append_inj h (by simp)
  exact ⟨le_inj hs1 ht1 h4, le_inj hs2 ht2 h5⟩

def sepOf : Tm → Sep
  | .leaf i => leafSep r n i
  | .node s _ _ => s

theorem inp_prefix (a : Tm → Digest κ) (t : Tm) :
    ∃ rest, inp r n sb fixed msgL g a t = (sepOf r n t).bytes ++ rest := by
  cases t <;> simp [inp, sepOf, List.append_assoc]

theorem inp_local (t : Tm) (a b : Tm → Digest κ) (h : ∀ w, w ∈ ch t → a w = b w) :
    inp r n sb fixed msgL g a t = inp r n sb fixed msgL g b t := by
  cases t with
  | leaf i => rfl
  | node s' ar cs =>
    simp only [inp]
    congr 3
    exact List.map_congr_left (fun c hc => by rw [h c (by simpa [ch] using hc)])

theorem inp_distinct (qs : List Nat) (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    {t t' : Tm} (ht : t ∈ U r n qs) (ht' : t' ∈ U r n qs) (hne : t ≠ t') (a b : Tm → Digest κ) :
    inp r n sb fixed msgL g a t ≠ inp r n sb fixed msgL g b t' := by
  intro he
  obtain ⟨x, hx⟩ := inp_prefix r n sb fixed msgL g a t
  obtain ⟨y, hy⟩ := inp_prefix r n sb fixed msgL g b t'
  rw [hx, hy] at he
  have hb := (List.append_inj he (by simp)).1
  have hfits : ∀ u ∈ U r n qs, (sepOf r n u).level ≤ r.arities.length ∧ (sepOf r n u).index < n ∧
      ((sepOf r n u).level = r.arities.length ↔ ∃ i, u = .leaf i) := by
    intro u hu
    cases u with
    | leaf i => exact ⟨le_rfl, U_leaf r n qs hu, by simp [sepOf, leafSep]⟩
    | node s' ar cs =>
      obtain ⟨h1, h2, _⟩ := U_node r n qs hu
      exact ⟨h1.le, h2, by simp [sepOf]; omega⟩
  obtain ⟨l1, i1, k1⟩ := hfits t ht
  obtain ⟨l2, i2, k2⟩ := hfits t' ht'
  obtain ⟨hl, hi⟩ := sep_bytes_li hb (by omega) (by omega) (by omega) (by omega)
  cases t with
  | leaf i =>
    cases t' with
    | leaf i' => exact hne (by simp [sepOf, leafSep] at hi; rw [hi])
    | node s' ar cs => exact absurd (k2.mp (hl ▸ k1.mpr ⟨i, rfl⟩)) (by simp)
  | node s' ar cs =>
    cases t' with
    | leaf i' => exact absurd (k1.mp (hl.symm ▸ k2.mpr ⟨i', rfl⟩)) (by simp)
    | node s'' ar' cs' =>
      exact hne ((U_spec r n qs).1.inj _ ht _ ht' rfl rfl (by simpa [lev, sepOf] using hl)
        (by simpa [idx, sepOf] using hi))

end Inputs

end ArkMc.Privacy
