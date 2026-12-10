import VectorCommitment.Instances.ArkMc.Hiding.PrivacyTrees

/-! # Hiding of the based construction: the opening forest

The symbolic opening is a linear forest. Part of the proof of `privacy_rom'`
in `Privacy.lean`.
-/

/-! ## The symbolic opening is a linear forest -/

namespace ArkMc.Privacy

open Tm LazyOracle

section Split

variable {β : Type}

theorem chunks_ne_nil (a : Nat) (xs : List β) : ∀ B ∈ chunks a xs, B ≠ [] := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ m ih =>
    rw [chunks_eq]
    split_ifs with hc
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · intro e
        rcases List.take_eq_nil_iff.mp e with h | h
        · omega
        · exact hc.2 h
      · have hlt : (xs.drop a).length < m := by
          have := List.length_pos_of_ne_nil hc.2
          simp only [List.length_drop]; omega
        exact ih _ hlt _ rfl B hB
    · simp

/-- The blocks, the promoted items and the dropped items cover the layer. -/
theorem split_cover (a : Nat) (b : Bool) (xs : List β) :
    (split a b xs).1.flatten ++ (split a b xs).2 ++ (if a = 0 ∧ b = false then xs else []) = xs := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · unfold split
    cases b <;> simp [chunks_eq]
  · unfold split
    have : ¬ (a = 0 ∧ b = false) := fun h => by omega
    rw [if_neg this]
    cases b
    · simp [chunks_flatten a ha]
    · simp [chunks_flatten a ha]

theorem split_ne_nil (a : Nat) (b : Bool) (xs : List β) : ∀ B ∈ (split a b xs).1, B ≠ [] := by
  unfold split; cases b <;> exact chunks_ne_nil _ _

theorem length_le_flatten {bs : List (List β)} (h : ∀ B ∈ bs, B ≠ []) : bs.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons B bs ih =>
    have h1 := List.length_pos_of_ne_nil (h B List.mem_cons_self)
    have h2 := ih (fun B' hB' => h B' (List.mem_cons_of_mem _ hB'))
    simp only [List.length_cons, List.flatten_cons, List.length_append]; omega

theorem split_length (a : Nat) (b : Bool) (xs : List β) :
    (split a b xs).1.length + (split a b xs).2.length ≤ xs.length := by
  have h := congrArg List.length (split_cover a b xs)
  have h2 := length_le_flatten (split_ne_nil a b xs)
  simp only [List.length_append] at h
  omega

theorem split_fst_length (a : Nat) (b : Bool) (xs : List β) :
    (split a b xs).1.length = (split a b (List.replicate xs.length ())).1.length := by
  rw [← List.map_const', split_map]; simp

theorem split_snd_length (a : Nat) (b : Bool) (xs : List β) :
    (split a b xs).2.length = (split a b (List.replicate xs.length ())).2.length := by
  rw [← List.map_const', split_map]; simp

end Split

section Forest

variable (pid sid : Id) (n : Nat) (qs : List Nat)

/-- A leaf is opened when its position is queried; a vertex when a child is. -/
def isOpenLeaf : Tm → Bool
  | .leaf i => qs.contains i
  | .node _ _ _ => false

def op (t : Tm) : Bool := (occ t).any (isOpenLeaf qs)

theorem op_node (s : Sep) (a : Nat) (cs : List Tm) : op qs (.node s a cs) = cs.any (op qs) := by
  simp [op, occ_node, isOpenLeaf, List.any_flatMap]
  rfl

theorem op_leaf (i : Nat) : op qs (.leaf i) = qs.contains i := by simp [op, occ, isOpenLeaf]

theorem op_child {t w : Tm} (hw : w ∈ ch t) (h : op qs w = true) : op qs t = true := by
  cases t with
  | leaf i => simp [ch] at hw
  | node s a cs => rw [op_node]; exact List.any_eq_true.mpr ⟨w, hw, h⟩

def symLevel (a : Nat) : Level Tm := ⟨a, fun s cs => .node s a cs⟩

def sepT (j i k : Nat) : Sep := ⟨pid, sid, n, j, i, k⟩

/-- The new items of one level, from block index `i`. -/
def mkItems (j a : Nat) : Nat → List (List (Bool × Tm)) → List (Bool × Tm)
  | _, [] => []
  | i, B :: bs => (B.any (·.1), .node (sepT pid sid n j i B.length) a (B.map Prod.snd)) :: mkItems j a (i + 1) bs

theorem openBlocks_sym (j a : Nat) : ∀ (i : Nat) (bs : List (List (Bool × Tm))),
    openBlocks (symLevel a) (sepT pid sid n j) i bs = (bs.flatMap emit, mkItems pid sid n j a i bs)
  | _, [] => rfl
  | i, B :: bs => by
    simp only [openBlocks, openBlocks_sym j a (i + 1) bs, mkItems, List.flatMap_cons]
    rfl

theorem occL_mkItems (j a : Nat) : ∀ (i : Nat) (bs : List (List (Bool × Tm))),
    (occL ((mkItems pid sid n j a i bs).map Prod.snd)).Perm
      ((mkItems pid sid n j a i bs).map Prod.snd ++ occL (bs.flatten.map Prod.snd))
  | _, [] => by simp [mkItems, occL]
  | i, B :: bs => by
    have ih := occL_mkItems j a (i + 1) bs
    simp only [mkItems, List.map_cons, occL, occ, List.flatten_cons, List.map_append, occL_append,
      List.cons_append]
    refine List.Perm.cons _ ?_
    refine (List.Perm.append_left _ ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem mem_mkItems (j a : Nat) : ∀ (i : Nat) (bs : List (List (Bool × Tm))) (p : Bool × Tm),
    p ∈ mkItems pid sid n j a i bs → ∃ B ∈ bs, ∃ k, i ≤ k ∧ k < i + bs.length ∧
      p = (B.any (·.1), .node (sepT pid sid n j k B.length) a (B.map Prod.snd))
  | _, [], p, h => by simp [mkItems] at h
  | i, B :: bs, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨B, List.mem_cons_self, i, le_rfl, by simp, rfl⟩
    · obtain ⟨B', hB', k, h1, h2, rfl⟩ := mem_mkItems j a (i + 1) bs p h
      exact ⟨B', List.mem_cons_of_mem _ hB', k, by omega, by simp; omega, rfl⟩

def idx : Tm → Nat
  | .leaf i => i
  | .node s _ _ => s.index

def lev : Tm → Nat
  | .leaf _ => 0
  | .node s _ _ => s.level

theorem mkItems_inj (j a : Nat) : ∀ (i : Nat) (bs : List (List (Bool × Tm))),
    ((mkItems pid sid n j a i bs).map Prod.snd).Nodup ∧
      ∀ t ∈ (mkItems pid sid n j a i bs).map Prod.snd, ∀ t' ∈ (mkItems pid sid n j a i bs).map Prod.snd,
        idx t = idx t' → t = t'
  | _, [] => by simp [mkItems]
  | i, B :: bs => by
    obtain ⟨ih1, ih2⟩ := mkItems_inj j a (i + 1) bs
    have hge : ∀ t ∈ (mkItems pid sid n j a (i + 1) bs).map Prod.snd, i + 1 ≤ idx t := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      obtain ⟨B', _, k, h1, _, rfl⟩ := mem_mkItems pid sid n j a (i + 1) bs p hp
      simpa [idx, sepT] using h1
    simp only [mkItems, List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨⟨fun h => by have := hge _ h; simp [idx, sepT] at this, ih1⟩, ?_⟩
    rintro t (rfl | ht) t' (rfl | ht') he
    · rfl
    · have := hge _ ht'; rw [← he] at this; simp [idx, sepT] at this
    · have := hge _ ht; rw [he] at this; simp [idx, sepT] at this
    · exact ih2 t ht t' ht' he

theorem mkItems_length (j a : Nat) : ∀ (i : Nat) (bs : List (List (Bool × Tm))),
    (mkItems pid sid n j a i bs).length = bs.length
  | _, [] => rfl
  | i, B :: bs => by simp [mkItems, mkItems_length j a (i + 1) bs]

theorem any_congr' {γ : Type} {l : List γ} {f g : γ → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.any_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mem_mkItems_of (j a : Nat) : ∀ (i : Nat) (bs : List (List (Bool × Tm))), ∀ B ∈ bs, ∃ k,
    (B.any (·.1), .node (sepT pid sid n j k B.length) a (B.map Prod.snd)) ∈ mkItems pid sid n j a i bs
  | _, [], B, h => by simp at h
  | i, B' :: bs, B, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨i, List.mem_cons_self⟩
    · obtain ⟨k, hk⟩ := mem_mkItems_of j a (i + 1) bs B h
      exact ⟨k, List.mem_cons_of_mem _ hk⟩

/-- The invariant of a layer `ps` with the items dropped so far `D`: the forest
of all their subterm occurrences is linear, its vertices have distinct
separators of levels in `[lo, depth)` with indices `< n`, and the flags say
which items are opened. -/
structure Good (depth lo : Nat) (ps : List (Bool × Tm)) (D : List Tm) : Prop where
  nodup : (occL (ps.map Prod.snd ++ D)).Nodup
  node : ∀ s a cs, Tm.node s a cs ∈ occL (ps.map Prod.snd ++ D) →
    lo ≤ s.level ∧ s.level < depth ∧ s.index < n ∧ s.pid = pid ∧ s.sid = sid ∧ s.n = n ∧ cs ≠ []
  inj : ∀ t ∈ occL (ps.map Prod.snd ++ D), ∀ t' ∈ occL (ps.map Prod.snd ++ D),
    isNode t → isNode t' → lev t = lev t' → idx t = idx t' → t = t'
  leaf : ∀ i, Tm.leaf i ∈ occL (ps.map Prod.snd ++ D) → i < n
  flags : ∀ p ∈ ps, p.1 = op qs p.2
  width : ps.length ≤ n

theorem good_step (depth lo j a : Nat) (b : Bool) (ps : List (Bool × Tm)) (D : List Tm)
    (hg : Good pid sid n qs depth lo ps D) (hj : j < lo) (hjd : j < depth) :
    Good pid sid n qs depth j (stepOpen (symLevel a) (sepT pid sid n j) b ps).2
        (D ++ (if a = 0 ∧ b = false then ps.map Prod.snd else [])) ∧
      occL (ps.map Prod.snd ++ D) ⊆
        occL ((stepOpen (symLevel a) (sepT pid sid n j) b ps).2.map Prod.snd ++
          (D ++ (if a = 0 ∧ b = false then ps.map Prod.snd else []))) ∧
      (∀ w ∈ (stepOpen (symLevel a) (sepT pid sid n j) b ps).1, op qs w = false ∧
        ∃ u ∈ occL ((stepOpen (symLevel a) (sepT pid sid n j) b ps).2.map Prod.snd ++
          (D ++ (if a = 0 ∧ b = false then ps.map Prod.snd else []))), op qs u = true ∧ w ∈ ch u) ∧
      (occL ((stepOpen (symLevel a) (sepT pid sid n j) b ps).2.map Prod.snd ++
          (D ++ (if a = 0 ∧ b = false then ps.map Prod.snd else [])))).countP isNode =
        (split a b (List.replicate ps.length ())).1.length + (occL (ps.map Prod.snd ++ D)).countP isNode ∧
      (stepOpen (symLevel a) (sepT pid sid n j) b ps).2.length = nextWidth a b ps.length := by
  set BL := (split a b ps).1 with hBL
  set PR := (split a b ps).2 with hPR
  set drp : List (Bool × Tm) := if a = 0 ∧ b = false then ps else [] with hdrp
  set NN := (mkItems pid sid n j a 0 BL).map Prod.snd with hNN
  have hst : stepOpen (symLevel a) (sepT pid sid n j) b ps = (BL.flatMap emit, mkItems pid sid n j a 0 BL ++ PR) := by
    simp only [stepOpen, openBlocks_sym]; rfl
  have hdr : (if a = 0 ∧ b = false then ps.map Prod.snd else []) = drp.map Prod.snd := by
    rw [hdrp]; split_ifs <;> rfl
  rw [hst, hdr]
  simp only
  have hcov : BL.flatten ++ PR ++ drp = ps := split_cover a b ps
  set F := ps.map Prod.snd ++ D with hF
  set F' := (mkItems pid sid n j a 0 BL ++ PR).map Prod.snd ++ (D ++ drp.map Prod.snd) with hF'
  have hperm : (occL F').Perm (NN ++ occL F) := by
    have h1 := occL_mkItems pid sid n j a 0 BL
    have hps : occL (ps.map Prod.snd) = occL (BL.flatten.map Prod.snd) ++ occL (PR.map Prod.snd) ++
        occL (drp.map Prod.snd) := by
      conv_lhs => rw [← hcov]
      simp only [List.map_append, occL_append]
    rw [hF', hF]
    simp only [List.map_append, occL_append, hps]
    rw [List.perm_iff_count]
    intro x
    have := h1.count_eq x
    rw [hNN]
    simp only [List.count_append] at this ⊢
    omega
  have hmemF' : ∀ x, x ∈ occL F' ↔ x ∈ NN ∨ x ∈ occL F := by
    intro x; rw [hperm.mem_iff, List.mem_append]
  have hsl := split_length a b ps
  rw [← hBL, ← hPR] at hsl
  have hBLlen : BL.length ≤ ps.length := by omega
  -- facts about the new vertices
  have hnew : ∀ t ∈ NN, ∃ B ∈ BL, ∃ k, k < BL.length ∧
      t = .node (sepT pid sid n j k B.length) a (B.map Prod.snd) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨B, hB, k, _, hk, rfl⟩ := mem_mkItems pid sid n j a 0 BL p hp
    exact ⟨B, hB, k, by omega, rfl⟩
  obtain ⟨hNNnd, hNNinj⟩ := mkItems_inj pid sid n j a 0 BL
  have hnewlev : ∀ t ∈ NN, isNode t ∧ lev t = j := by
    intro t ht
    obtain ⟨B, _, k, _, rfl⟩ := hnew t ht
    simp [isNode, lev, sepT]
  have hold_lev : ∀ t ∈ occL F, isNode t → lo ≤ lev t := by
    intro t ht hn
    cases t with
    | leaf i => simp [isNode] at hn
    | node s a' cs => exact (hg.node s a' cs ht).1
  have hdisj : ∀ t ∈ NN, t ∉ occL F := by
    intro t ht ht'
    have := hold_lev t ht' (hnewlev t ht).1
    rw [(hnewlev t ht).2] at this; omega
  have hmemps : ∀ x ∈ BL.flatten ++ PR, x ∈ ps := by
    intro x hx; rw [← hcov]; exact List.mem_append_left _ hx
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · -- nodup
    rw [hperm.nodup_iff, List.nodup_append]
    exact ⟨hNNnd, hg.nodup, fun x hx y hy e => hdisj x hx (e ▸ hy)⟩
  · -- vertices
    intro s a' cs h
    rcases (hmemF' _).mp h with h | h
    · obtain ⟨B, hB, k, hk, e⟩ := hnew _ h
      simp only [Tm.node.injEq] at e
      obtain ⟨hs, _, hcs⟩ := e
      subst hs hcs
      have hw := hg.width
      refine ⟨le_rfl, hjd, by simp only [sepT]; omega, rfl, rfl, rfl, ?_⟩
      simpa using split_ne_nil a b ps B hB
    · obtain ⟨h1, h2⟩ := hg.node s a' cs h
      exact ⟨by omega, h2⟩
  · -- separators are injective
    intro t ht t' ht' hn hn' hl hi
    rcases (hmemF' _).mp ht with ht | ht <;> rcases (hmemF' _).mp ht' with ht' | ht'
    · exact hNNinj t ht t' ht' hi
    · have := hold_lev t' ht' hn'; rw [← hl, (hnewlev t ht).2] at this; omega
    · have := hold_lev t ht hn; rw [hl, (hnewlev t' ht').2] at this; omega
    · exact hg.inj t ht t' ht' hn hn' hl hi
  · -- leaves
    intro i h
    rcases (hmemF' _).mp h with h | h
    · simpa [isNode] using (hnewlev _ h).1
    · exact hg.leaf i h
  · -- flags
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨B, hB, k, _, _, rfl⟩ := mem_mkItems pid sid n j a 0 BL p hp
      simp only [op_node, List.any_map]
      exact any_congr' (fun x hx =>
        hg.flags x (hmemps x (List.mem_append_left _ (List.mem_flatten.mpr ⟨B, hB, hx⟩))))
    · exact hg.flags p (hmemps p (List.mem_append_right _ hp))
  · -- width
    have h2 := hg.width
    simp only [List.length_append, mkItems_length]
    omega
  · intro x hx; exact (hmemF' x).mpr (Or.inr hx)
  · -- the emitted siblings
    intro w hw
    obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
    unfold emit at hwB
    split_ifs at hwB with hany
    · obtain ⟨x, hx, hxw⟩ := List.mem_filterMap.mp hwB
      obtain ⟨x1, x2⟩ := x
      cases x1 <;> simp at hxw
      subst hxw
      have hfl : ∀ y ∈ B, y.1 = op qs y.2 := fun y hy =>
        hg.flags y (hmemps y (List.mem_append_left _ (List.mem_flatten.mpr ⟨B, hB, hy⟩)))
      refine ⟨(hfl _ hx).symm, ?_⟩
      obtain ⟨k, hk⟩ := mem_mkItems_of pid sid n j a 0 BL B hB
      refine ⟨_, (hmemF' _).mpr (Or.inl (List.mem_map_of_mem hk)), ?_, ?_⟩
      · simp only [op_node, List.any_map]
        rw [← hany]; exact (any_congr' hfl).symm
      · exact List.mem_map_of_mem (f := Prod.snd) hx
    · simp at hwB
  · -- vertex count
    rw [hperm.countP_eq, List.countP_append, ← split_fst_length]
    congr 1
    rw [List.countP_eq_length.mpr (fun t ht => (hnewlev t ht).1), hNN, List.length_map, mkItems_length]
  · -- width
    simp only [List.length_append, mkItems_length, nextWidth, ← split_fst_length, ← split_snd_length]
    rfl

/-- The step of the vertex-count fold (state `(width, count)`). -/
def vstep (acc : Nat × Nat) (a : Nat) (b : Bool) : Nat × Nat :=
  (nextWidth a b acc.1, (split a b (List.replicate acc.1 ())).1.length + acc.2)

theorem forest (c : Config Tm) (hpid : c.pid = pid) (hsid : c.sid = sid) (depth : Nat) :
    ∀ (P0 : List (Nat × Nat × Bool)), P0.Pairwise (fun e e' => e'.1 < e.1) → (∀ e ∈ P0, e.1 < depth) →
    ∀ lo ps D, Good pid sid n qs depth lo ps D → (∀ e ∈ P0, e.1 < lo) →
    ∃ lo' D', Good pid sid n qs depth lo' (openUp c n (P0.map fun e => (e.1, symLevel e.2.1, e.2.2)) ps).2 D' ∧
      occL (ps.map Prod.snd ++ D) ⊆
        occL ((openUp c n (P0.map fun e => (e.1, symLevel e.2.1, e.2.2)) ps).2.map Prod.snd ++ D') ∧
      (∀ w ∈ (openUp c n (P0.map fun e => (e.1, symLevel e.2.1, e.2.2)) ps).1.flatten, op qs w = false ∧
        ∃ u ∈ occL ((openUp c n (P0.map fun e => (e.1, symLevel e.2.1, e.2.2)) ps).2.map Prod.snd ++ D'),
          op qs u = true ∧ w ∈ ch u) ∧
      (occL ((openUp c n (P0.map fun e => (e.1, symLevel e.2.1, e.2.2)) ps).2.map Prod.snd ++ D')).countP
          isNode =
        (P0.foldl (fun acc e => vstep acc e.2.1 e.2.2)
          (ps.length, (occL (ps.map Prod.snd ++ D)).countP isNode)).2
  | [], _, _, lo, ps, D, hg, _ => ⟨lo, D, hg, fun _ h => h, by simp [openUp], rfl⟩
  | ⟨j, a, b⟩ :: P, hdec, hlt, lo, ps, D, hg, hlo => by
    have hdec' := List.pairwise_cons.mp hdec
    have hs : c.sep n j = sepT pid sid n j := by
      funext i k; simp [Config.sep, sepT, hpid, hsid]
    obtain ⟨hg', hsub, hem, hcnt, hwid⟩ :=
      good_step pid sid n qs depth lo j a b ps D hg (hlo _ List.mem_cons_self)
        (hlt _ List.mem_cons_self)
    obtain ⟨lo', D', hg'', hsub', hem', hcnt'⟩ := forest c hpid hsid depth P hdec'.2
      (fun e he => hlt e (List.mem_cons_of_mem _ he)) j _ _ hg' (fun e he => hdec'.1 e he)
    refine ⟨lo', D', ?_, ?_, ?_, ?_⟩
    · simpa only [List.map_cons, openUp, hs] using hg''
    · simp only [List.map_cons, openUp, hs]
      exact fun x hx => hsub' (hsub hx)
    · simp only [List.map_cons, openUp, hs, List.flatten_cons, List.mem_append]
      rintro w (hw | hw)
      · obtain ⟨h1, u, hu, h2⟩ := hem w hw
        exact ⟨h1, u, hsub' hu, h2⟩
      · exact hem' w hw
    · simp only [List.map_cons, openUp, hs, List.foldl_cons]
      rw [hcnt', hcnt, hwid]
      rfl

end Forest

end ArkMc.Privacy
