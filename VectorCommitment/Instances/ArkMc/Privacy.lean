import VectorCommitment.Instances.ArkMc.Security
import VectorCommitment.Properties.Probability.LazyOracle

/-! # Hiding of the based construction in the random-oracle model

`privacy_rom'`: the book's Lemmas "MT_Commitment is hiding" and "MT_Commitment
and MT_Proof are hiding", as selective-opening privacy, for the salted (based)
construction. See the docstring of `privacy_rom'` for the corrections to
`privacy_rom`.
-/

/-! ## Symbolic trees -/

namespace ArkMc.Privacy

/-- A symbolic digest: a leaf position, or a vertex with its separator, arity
and children. -/
inductive Tm where
  | leaf (i : Nat)
  | node (s : Sep) (a : Nat) (cs : List Tm)

noncomputable instance : DecidableEq Tm := Classical.decEq _

namespace Tm

-- Every subterm occurrence, preorder.
mutual
def occ : Tm → List Tm
  | .leaf i => [.leaf i]
  | .node s a cs => .node s a cs :: occL cs
def occL : List Tm → List Tm
  | [] => []
  | t :: ts => occ t ++ occL ts
end

def ch : Tm → List Tm
  | .leaf _ => []
  | .node _ _ cs => cs

def isNode : Tm → Bool
  | .leaf _ => false
  | .node _ _ _ => true

theorem occL_eq (ts : List Tm) : occL ts = ts.flatMap occ := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [occL, ih]

theorem occL_append (ts us : List Tm) : occL (ts ++ us) = occL ts ++ occL us := by
  simp [occL_eq]

theorem occ_node (s : Sep) (a : Nat) (cs : List Tm) :
    occ (.node s a cs) = .node s a cs :: cs.flatMap occ := by
  rw [occ, occL_eq]

theorem mem_occ_self (t : Tm) : t ∈ occ t := by
  cases t <;> simp [occ]

def sz (t : Tm) : Nat := (occ t).length

theorem sz_lt {s : Sep} {a : Nat} {cs : List Tm} {w : Tm} (hw : w ∈ cs) : sz w < sz (.node s a cs) := by
  simp only [sz, occ_node, List.length_cons, List.length_flatMap]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => (occ c).length) hw)
  omega

theorem sz_lt_of_ch {t w : Tm} (hw : w ∈ ch t) : sz w < sz t := by
  cases t with
  | leaf i => simp [ch] at hw
  | node s a cs => exact sz_lt hw

theorem not_mem_ch_self (t : Tm) : t ∉ ch t := fun h => lt_irrefl _ (sz_lt_of_ch h)

theorem mem_occL_of_mem {F : List Tm} {t : Tm} (ht : t ∈ F) : t ∈ occL F := by
  rw [occL_eq]; exact List.mem_flatMap.mpr ⟨t, ht, mem_occ_self t⟩

-- Every occurrence is a root or the child of exactly one occurrence.
mutual
theorem occ_perm : ∀ t : Tm, (occ t).Perm (t :: (occ t).flatMap ch)
  | .leaf i => by simp [occ, ch]
  | .node s a cs => by
    have h := occL_perm cs
    rw [occ]
    simp only [List.flatMap_cons, ch]
    exact List.Perm.cons _ h
theorem occL_perm : ∀ ts : List Tm, (occL ts).Perm (ts ++ (occL ts).flatMap ch)
  | [] => by simp [occL]
  | t :: ts => by
    have h1 := occ_perm t
    have h2 := occL_perm ts
    rw [occL, List.flatMap_append]
    refine (List.Perm.append h1 h2).trans ?_
    simp only [List.cons_append]
    refine List.Perm.cons _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
end

/-- Subterm occurrences are closed under children. -/
theorem mem_occL_of_ch {F : List Tm} {t w : Tm} (ht : t ∈ occL F) (hw : w ∈ ch t) : w ∈ occL F :=
  (occL_perm F).mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hw⟩))

theorem nodup_roots_children {F : List Tm} (h : (occL F).Nodup) :
    (F ++ (occL F).flatMap ch).Nodup := (occL_perm F).nodup_iff.mp h

/-- In a linear forest a root is nobody's child. -/
theorem root_not_child {F : List Tm} (h : (occL F).Nodup) {w u : Tm} (hw : w ∈ F)
    (hu : u ∈ occL F) (hwu : w ∈ ch u) : False := by
  have := List.nodup_append.mp (nodup_roots_children h)
  exact this.2.2 w hw w (List.mem_flatMap.mpr ⟨u, hu, hwu⟩) rfl

/-- In a linear forest every child has one parent. -/
theorem unique_parent {F : List Tm} (h : (occL F).Nodup) {w t u : Tm} (ht : t ∈ occL F)
    (hu : u ∈ occL F) (hwt : w ∈ ch t) (hwu : w ∈ ch u) : t = u := by
  have h2 := (List.nodup_append.mp (nodup_roots_children h)).2.1
  rw [List.nodup_flatMap] at h2
  by_contra hne
  haveI : Std.Symm (Function.onFun List.Disjoint ch) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  have := h2.2.forall ht hu hne
  exact this hwt hwu

end Tm

end ArkMc.Privacy

/-! ## The tree commutes with interpreting symbols -/

namespace ArkMc.Privacy

section Natural

variable {α β : Type} (f : α → β)

def fl : Bool × α → Bool × β := fun p => (p.1, f p.2)

theorem emit_map (b : List (Bool × α)) : emit (b.map (fl f)) = (emit b).map f := by
  unfold emit
  have : (b.map (fl f)).any (·.1) = b.any (·.1) := by simp [List.any_map, fl, Function.comp_def]
  rw [this]
  split_ifs
  · rw [List.filterMap_map, List.map_filterMap]
    congr 1
    funext p
    obtain ⟨x, y⟩ := p
    cases x <;> rfl
  · rfl

theorem openBlocks_map (Lα : Level α) (Lβ : Level β)
    (hh : ∀ s cs, f (Lα.hash s cs) = Lβ.hash s (cs.map f)) (sep : Nat → Nat → Sep) :
    ∀ (i : Nat) (bs : List (List (Bool × α))),
      openBlocks Lβ sep i (bs.map (List.map (fl f))) =
        ((openBlocks Lα sep i bs).1.map f, (openBlocks Lα sep i bs).2.map (fl f))
  | _, [] => rfl
  | i, b :: bs => by
    simp only [List.map_cons, openBlocks, openBlocks_map Lα Lβ hh sep (i + 1) bs, emit_map,
      List.map_append, List.length_map, List.map_map]
    congr 2
    all_goals simp [List.any_map, fl, Function.comp_def]
    rw [hh, List.map_map]; rfl

theorem stepOpen_map (Lα : Level α) (Lβ : Level β) (har : Lα.arity = Lβ.arity)
    (hh : ∀ s cs, f (Lα.hash s cs) = Lβ.hash s (cs.map f)) (sep : Nat → Nat → Sep) (b : Bool)
    (ps : List (Bool × α)) :
    stepOpen Lβ sep b (ps.map (fl f)) =
      ((stepOpen Lα sep b ps).1.map f, (stepOpen Lα sep b ps).2.map (fl f)) := by
  simp only [stepOpen, ← har, split_map, openBlocks_map f Lα Lβ hh, List.map_append]

theorem openUp_map (cα : Config α) (cβ : Config β) (hpid : cα.pid = cβ.pid) (hsid : cα.sid = cβ.sid)
    (n : Nat) (Lα : Nat → Level α) (Lβ : Nat → Level β) (har : ∀ a, (Lα a).arity = (Lβ a).arity)
    (hh : ∀ a s cs, f ((Lα a).hash s cs) = (Lβ a).hash s (cs.map f)) :
    ∀ (P : List (Nat × Nat × Bool)) (ps : List (Bool × α)),
      openUp cβ n (P.map fun e => (e.1, Lβ e.2.1, e.2.2)) (ps.map (fl f)) =
        ((openUp cα n (P.map fun e => (e.1, Lα e.2.1, e.2.2)) ps).1.map (List.map f),
          (openUp cα n (P.map fun e => (e.1, Lα e.2.1, e.2.2)) ps).2.map (fl f))
  | [], ps => rfl
  | ⟨j, a, b⟩ :: P, ps => by
    have hs : cβ.sep n j = cα.sep n j := by
      funext i k; unfold Config.sep; rw [hpid, hsid]
    simp only [List.map_cons, openUp, hs, stepOpen_map f _ _ (har a) (hh a),
      openUp_map cα cβ hpid hsid n Lα Lβ har hh P]

theorem marks_map (qs : List Nat) (xs : List α) : marks qs (xs.map f) = (marks qs xs).map (fl f) := by
  simp [marks, fl, List.zipIdx_map, Function.comp_def]

/-- The plan of a configuration whose levels are built from arities. -/
theorem plan_eq (c : Config α) (L : Nat → Level α) (ar : List Nat) (hc : c.levels = ar.map L)
    (carry : List Bool) :
    c.plan carry = (((List.range ar.length).zip (ar.zip carry)).reverse).map
      (fun e => (e.1, L e.2.1, e.2.2)) := by
  simp only [Config.plan, Config.depth, hc, List.length_map, List.zip_map_left, List.map_reverse,
    List.zip_map_right]
  rfl

/-- The cap from the opening's final layer. -/
theorem commit_fst_eq (c : Config α) (qs : List Nat) (xs : List α) :
    (commit c xs).1 = (openUp c xs.length (c.plan (c.carry xs.length)) (marks qs xs)).2.map Prod.snd := by
  rw [openUp_snd, marks_snd]
  rfl

end Natural

end ArkMc.Privacy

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

/-! ## The real and the simulated experiment -/

namespace ArkMc.Privacy

open AdaptiveComp VCContract Tm LazyOracle
open scoped ENNReal

section Assembly

variable {κ : Nat} (r : RomConfig κ) (n : Nat) {m s : Nat} (sb : List.Vector Bool s → List UInt8)
  (fixed : List.Vector Bool s) (msgL : List (Vector UInt8 m)) (qs : List Nat)

/-- The observed view: cap, opened salts and siblings. -/
abbrev VW (κ s : Nat) := List (Digest κ) × (List (List.Vector Bool s) × List (List (Digest κ)))

def a0 : Tm → Digest κ := fun _ => List.Vector.replicate κ false

/-- The canonical honest program: query the hidden vertices, then the opened
ones, children first. -/
noncomputable def realProg (g : Fin n → List.Vector Bool s) :
    AdaptiveComp (VectorCommitment.Probability.byteOracle κ) (VW κ s) :=
  (chain (σ := VectorCommitment.Probability.byteOracle κ) (inp r n sb fixed msgL g) (TH r n qs) a0).bind
    fun a => (chain (σ := VectorCommitment.Probability.byteOracle κ) (inp r n sb fixed msgL g)
      (TO r n qs) a).bind fun a' => .ret (viewOf r n g qs a')

theorem TH_U {t : Tm} (h : t ∈ TH r n qs) : t ∈ U r n qs :=
  (mem_THO r n qs).mp (List.mem_append_left _ h)
theorem TO_U {t : Tm} (h : t ∈ TO r n qs) : t ∈ U r n qs :=
  (mem_THO r n qs).mp (List.mem_append_right _ h)
theorem TH_TO_disj {t : Tm} (h1 : t ∈ TH r n qs) (h2 : t ∈ TO r n qs) : False :=
  (List.nodup_append.mp (THO_nodup r n qs)).2.2 t h1 t h2 rfl

theorem viewOf_congr (g : Fin n → List.Vector Bool s) {a b : Tm → Digest κ}
    (h : ∀ t ∈ U r n qs, a t = b t) : viewOf r n g qs a = viewOf r n g qs b := by
  simp only [viewOf, Prod.mk.injEq]
  refine ⟨List.map_congr_left fun t ht => h t (cap_mem_U r n qs ht), trivial, ?_⟩
  refine List.map_congr_left fun l hl => List.map_congr_left fun t ht => h t (pf_mem_U r n qs ?_)
  exact List.mem_flatten.mpr ⟨l, hl, ht⟩

theorem realProg_evalAt (H : (VectorCommitment.Probability.byteOracle κ).Domain →
    (VectorCommitment.Probability.byteOracle κ).Range) (hl : msgL.length = n) (g : Fin n → List.Vector Bool s) :
    evalAt H (realProg r n sb fixed msgL qs g) =
      ((commitBased (r.at H) (romLeaf H sb) msgL (List.ofFn g)).1,
        openBased (r.at H) (romLeaf H sb) msgL (List.ofFn g) qs) := by
  have e1 := evalAt_chain_bind (σ := VectorCommitment.Probability.byteOracle κ) H
    (inp r n sb fixed msgL g) (TH r n qs) a0
    (fun a => (chain (σ := VectorCommitment.Probability.byteOracle κ) (inp r n sb fixed msgL g)
      (TO r n qs) a).bind fun a' => .ret (viewOf r n g qs a'))
  have e2 := evalAt_chain_bind (σ := VectorCommitment.Probability.byteOracle κ) H
    (inp r n sb fixed msgL g) (TO r n qs)
    (pchain (σ := VectorCommitment.Probability.byteOracle κ) H (inp r n sb fixed msgL g) (TH r n qs) a0)
    (fun a' => .ret (viewOf r n g qs a'))
  have e3 := pchain_append (σ := VectorCommitment.Probability.byteOracle κ) H
    (inp r n sb fixed msgL g) (TH r n qs) (TO r n qs) a0
  have e4 : viewOf r n g qs (pchain (σ := VectorCommitment.Probability.byteOracle κ) H
      (inp r n sb fixed msgL g) (TH r n qs ++ TO r n qs) a0) = viewOf r n g qs (ev r n sb fixed msgL g H) := by
    apply viewOf_congr
    intro t ht
    exact pchain_correct (σ := VectorCommitment.Probability.byteOracle κ) H (inp r n sb fixed msgL g)
      (fun t w => w ∈ ch t) (ev r n sb fixed msgL g H)
      (fun t a ha => by rw [inp_local r n sb fixed msgL g t a _ ha]; exact (ev_eq r n sb fixed msgL g H t).symm)
      _ _ (THO_nodup r n qs) (fun t _ => not_mem_ch_self t) (THO_topo r n qs)
      (fun t ht w hw => Or.inl (THO_closed r n qs ht hw)) t ((mem_THO r n qs).mpr ht)
  refine (e1.trans e2).trans ?_
  refine Eq.trans ?_ (realView_eq r n sb fixed msgL g H hl qs).symm
  refine Eq.trans ?_ e4
  exact congrArg (viewOf r n g qs) e3.symm

abbrev BO (κ : Nat) := VectorCommitment.Probability.byteOracle κ

/-- Children of a hidden vertex are not opened. -/
theorem TH_child_not_TO {t w : Tm} (ht : t ∈ TH r n qs) (hw : w ∈ ch t) : w ∉ TO r n qs := by
  intro hw'
  simp only [TH, TO, List.mem_filter] at ht hw'
  have := op_child qs hw hw'.2
  simp [this] at ht

theorem real_run (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2) (g : Fin n → List.Vector Bool s)
    (obs : VW κ s → AdaptiveComp (BO κ) Bool) :
    AdaptiveComp.simulateQ ((realProg r n sb fixed msgL qs g).bind obs) =
      (sdist (σ := BO κ) (TH r n qs ++ TO r n qs) a0).bind fun a =>
        ((obs (viewOf r n g qs a)).run
          (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a ++
            entries (σ := BO κ) (inp r n sb fixed msgL g) (TH r n qs) a)).map Prod.fst := by
  have hb : (realProg r n sb fixed msgL qs g).bind obs =
      (chain (σ := BO κ) (inp r n sb fixed msgL g) (TH r n qs) a0).bind fun a =>
        (chain (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a).bind fun a' => obs (viewOf r n g qs a') := by
    unfold realProg; rw [bind_assoc']; congr 1; funext a; rw [bind_assoc']; rfl
  have hndH : (TH r n qs).Nodup := (THO_nodup r n qs).sublist (List.sublist_append_left _ _)
  have hndO : (TO r n qs).Nodup := (THO_nodup r n qs).sublist (List.sublist_append_right _ _)
  have htH := (THO_topo r n qs).sublist (List.sublist_append_left (TH r n qs) (TO r n qs))
  have htO := (THO_topo r n qs).sublist (List.sublist_append_right (TH r n qs) (TO r n qs))
  have h1 := run_chain_bind (σ := BO κ) (inp r n sb fixed msgL g) (fun t w => w ∈ ch t)
    (fun a => (chain (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a).bind fun a' => obs (viewOf r n g qs a'))
    (TH r n qs) a0 QueryLog.empty hndH (fun t _ a b h => inp_local r n sb fixed msgL g t a b h)
    (fun t _ => not_mem_ch_self t) htH
    (fun t ht t' ht' hne a b => inp_distinct r n sb fixed msgL g qs hfit (TH_U r n qs ht) (TH_U r n qs ht') hne a b)
    (fun _ _ _ => rfl)
  have h2 : ∀ a, ((chain (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a).bind fun a' =>
      obs (viewOf r n g qs a')).run (entries (σ := BO κ) (inp r n sb fixed msgL g) (TH r n qs) a ++ QueryLog.empty) =
      (sdist (σ := BO κ) (TO r n qs) a).bind fun a' => (obs (viewOf r n g qs a')).run
        (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a' ++
          (entries (σ := BO κ) (inp r n sb fixed msgL g) (TH r n qs) a ++ QueryLog.empty)) := fun a =>
    run_chain_bind (σ := BO κ) (inp r n sb fixed msgL g) (fun t w => w ∈ ch t)
      (fun a' => obs (viewOf r n g qs a')) (TO r n qs) a _ hndO
      (fun t _ a b h => inp_local r n sb fixed msgL g t a b h) (fun t _ => not_mem_ch_self t) htO
      (fun t ht t' ht' hne a b => inp_distinct r n sb fixed msgL g qs hfit (TO_U r n qs ht) (TO_U r n qs ht') hne a b)
      (fun t ht a' => by
        rw [show ∀ L : QueryLog (BO κ), L ++ QueryLog.empty = L from List.append_nil]
        apply lookup_entries_none
        intro t'' ht'' e
        exact inp_distinct r n sb fixed msgL g qs hfit (TH_U r n qs ht'') (TO_U r n qs ht)
          (fun e' => TH_TO_disj r n qs ht'' (e' ▸ ht)) a a' e)
  unfold AdaptiveComp.simulateQ
  rw [hb, h1]
  erw [sdist_append (σ := BO κ) (TH r n qs) (TO r n qs) a0]
  rw [PMF.bind_bind, PMF.map_bind]
  congr 1; funext a
  rw [h2, PMF.map_bind]
  apply bind_congr_support
  intro a' ha'
  have hs := sdist_support ha'
  rw [show ∀ L : QueryLog (BO κ), L ++ QueryLog.empty = L from List.append_nil]
  congr 3
  apply entries_congr
  intro t ht
  have hnt : t ∉ TO r n qs := fun h => TH_TO_disj r n qs ht h
  refine ⟨inp_local r n sb fixed msgL g t _ _ fun w hw => (hs w (TH_child_not_TO r n qs ht hw)).symm,
    (hs t hnt).symm⟩

/-- The message the simulator uses: the opened values at the opened positions. -/
def msgS (vals : List (Vector UInt8 m)) : List (Vector UInt8 m) :=
  (List.range n).map fun i => ((qs.zip vals).lookup i).getD (Vector.replicate m 0)

theorem ideal_run (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2) (msg' : List (Vector UInt8 m))
    (hag : ∀ i ∈ qs, msg'.getD i (Vector.replicate m 0) = msgL.getD i (Vector.replicate m 0))
    (g : Fin n → List.Vector Bool s) (h : Tm → Digest κ) (obs : VW κ s → AdaptiveComp (BO κ) Bool) :
    AdaptiveComp.simulateQ ((chain (σ := BO κ) (inp r n sb fixed msg' g) (TO r n qs) h).bind fun a =>
        obs (viewOf r n g qs a)) =
      (sdist (σ := BO κ) (TO r n qs) h).bind fun a =>
        ((obs (viewOf r n g qs a)).run (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a)).map
          Prod.fst := by
  have hndO : (TO r n qs).Nodup := (THO_nodup r n qs).sublist (List.sublist_append_right _ _)
  have htO := (THO_topo r n qs).sublist (List.sublist_append_right (TH r n qs) (TO r n qs))
  unfold AdaptiveComp.simulateQ
  rw [run_chain_bind (σ := BO κ) (inp r n sb fixed msg' g) (fun t w => w ∈ ch t)
      (fun a => obs (viewOf r n g qs a)) (TO r n qs) h QueryLog.empty hndO
      (fun t _ a b h => inp_local r n sb fixed msg' g t a b h) (fun t _ => not_mem_ch_self t) htO
      (fun t ht t' ht' hne a b => inp_distinct r n sb fixed msg' g qs hfit (TO_U r n qs ht) (TO_U r n qs ht') hne a b)
      (fun _ _ _ => rfl), PMF.map_bind]
  congr 1; funext a
  have he : entries (σ := BO κ) (inp r n sb fixed msg' g) (TO r n qs) a =
      entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a := by
    apply entries_congr
    intro t ht
    refine ⟨?_, rfl⟩
    cases t with
    | node => rfl
    | leaf i =>
      simp only [TO, List.mem_filter, op_leaf] at ht
      simp only [inp]
      rw [hag i (by simpa using ht.2)]
  rw [show ∀ L : QueryLog (BO κ), L ++ QueryLog.empty = L from List.append_nil, he]

theorem values_ofFn_update (g : Fin n → List.Vector Bool s) {i : Nat} (hi : i < n) (hq : i ∉ qs)
    (y : List.Vector Bool s) :
    ArkMc.values (List.ofFn (Function.update g ⟨i, hi⟩ y)) qs = ArkMc.values (List.ofFn g) qs := by
  unfold ArkMc.values
  apply List.filterMap_congr
  intro j hj
  simp only [List.getElem?_ofFn]
  split_ifs with h
  · rw [Function.update_of_ne]
    intro e; apply hq; have := congrArg Fin.val e; simp at this; subst this; exact hj
  · rfl

theorem saltAt_update (fixed : List.Vector Bool s) (g : Fin n → List.Vector Bool s) {i j : Nat} (hi : i < n)
    (hij : j ≠ i) (y : List.Vector Bool s) :
    saltAt n fixed (Function.update g ⟨i, hi⟩ y) j = saltAt n fixed g j := by
  unfold saltAt
  split_ifs with h
  · rw [Function.update_of_ne]; intro e; exact hij (congrArg Fin.val e)
  · rfl

/-- **One hidden vertex is queried with small probability.** -/
theorem vertex_bound (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (hsalt : Function.Injective sb) (q : Nat) (obs : VW κ s → AdaptiveComp (BO κ) Bool)
    (hobs : ∀ v, Within q (obs v)) {t : Tm} (ht : t ∈ TH r n qs) :
    ex (uniformAnswer (Fin n → List.Vector Bool s)) (fun g => ex (sdist (σ := BO κ) (TH r n qs ++ TO r n qs) a0)
      fun a => bad (σ := BO κ) ({inp r n sb fixed msgL g a t} : Set (List UInt8)) (obs (viewOf r n g qs a))
        (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a)) ≤
      if isNode t then q * (Fintype.card (BO κ).Range : ℝ≥0∞)⁻¹
      else q * (Fintype.card (List.Vector Bool s) : ℝ≥0∞)⁻¹ := by
  cases t with
  | leaf i =>
    obtain ⟨hq, hi⟩ := hidden_leaf r n qs ht
    simp only [isNode, Bool.false_eq_true, if_false]
    rw [ex_comm]
    refine (ex_mono _ fun a => ?_).trans (le_of_eq (ex_const _ _))
    unfold ex
    rw [tsum_unif_update (⟨i, hi⟩ : Fin n)]
    refine (ENNReal.tsum_le_tsum fun g => ?_).trans (le_of_eq (by
      rw [ENNReal.tsum_mul_right, (uniformAnswer _).tsum_coe, one_mul]))
    gcongr
    have he : ∀ y, entries (σ := BO κ) (inp r n sb fixed msgL (Function.update g ⟨i, hi⟩ y)) (TO r n qs) a =
        entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a := by
      intro y
      apply entries_congr
      intro t' ht'
      refine ⟨?_, rfl⟩
      cases t' with
      | node => rfl
      | leaf j =>
        simp only [TO, List.mem_filter, op_leaf] at ht'
        have hj : j ≠ i := fun e => hq (e ▸ (by simpa using ht'.2))
        simp only [inp]; rw [saltAt_update n fixed g hi hj]
    have hv' : ∀ y, viewOf r n (Function.update g ⟨i, hi⟩ y) qs a = viewOf r n g qs a := by
      intro y; simp only [viewOf, values_ofFn_update n qs g hi hq]
    simp_rw [hv', he]
    refine tsum_bad_guess (σ := BO κ) (fun y => inp r n sb fixed msgL (Function.update g ⟨i, hi⟩ y) a (.leaf i))
      ?_ _ q (hobs _) _
    intro y y' h
    simp only [inp, saltAt, dif_pos hi, Function.update_self] at h
    exact hsalt (List.append_cancel_left (List.append_cancel_right h))
  | node s' ar cs =>
    obtain ⟨_, _, hcs⟩ := U_node r n qs (TH_U r n qs ht)
    obtain ⟨w, cs', rfl⟩ := List.exists_cons_of_ne_nil hcs
    obtain ⟨hwH, hwcap, hwpf, hwO⟩ := hidden_child r n qs ht
    simp only [isNode, if_true]
    refine (ex_mono _ fun g => ?_).trans (le_of_eq (ex_const _ _))
    rw [ex_sdist_update (σ := BO κ) _ _ a0 w (THO_nodup r n qs) (List.mem_append_left _ hwH)]
    refine (ex_mono _ fun a => ?_).trans (le_of_eq (ex_const _ _))
    have hv : ∀ y, viewOf r n g qs (Function.update a w y) = viewOf r n g qs a := by
      intro y
      simp only [viewOf, Prod.mk.injEq]
      refine ⟨List.map_congr_left fun x hx => ?_, trivial, List.map_congr_left fun l hl =>
        List.map_congr_left fun x hx => ?_⟩
      · exact Function.update_of_ne (by rintro rfl; exact hwcap hx) _ _
      · exact Function.update_of_ne (by rintro rfl; exact hwpf (List.mem_flatten.mpr ⟨l, hl, hx⟩)) _ _
    have he : ∀ y, entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) (Function.update a w y) =
        entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a := by
      intro y
      apply entries_congr
      intro t' ht'
      refine ⟨inp_local r n sb fixed msgL g t' _ _ fun x hx => ?_, ?_⟩
      · exact Function.update_of_ne (by rintro rfl; exact hwO t' ht' hx) _ _
      · exact Function.update_of_ne (by rintro rfl; exact TH_TO_disj r n qs hwH ht') _ _
    refine le_trans (le_of_eq (congrArg (ex (uniformAnswer (BO κ).Range)) (funext fun y =>
      congrArg₂ (bad (σ := BO κ) (singleton (inp r n sb fixed msgL g (Function.update a w y)
        (.node s' ar (w :: cs'))) : Set (List UInt8))) (congrArg obs (hv y)) (he y)))) ?_
    refine tsum_bad_guess (σ := BO κ) (fun y : Digest κ => inp r n sb fixed msgL g
      (Function.update (a : Tm → Digest κ) w y) (.node s' ar (w :: cs'))) ?_ _ q (hobs _) _
    intro y y' h0
    have h : inp r n sb fixed msgL g (Function.update (a : Tm → Digest κ) w y) (.node s' ar (w :: cs')) =
        inp r n sb fixed msgL g (Function.update (a : Tm → Digest κ) w y') (.node s' ar (w :: cs')) := h0
    simp only [inp, List.map_cons, List.flatten_cons, Function.comp_apply, Function.update_self,
      List.length_cons] at h
    have h1 := List.append_cancel_left (List.append_cancel_right h)
    have h2 := (List.append_inj h1 (by rw [r.enc_length, r.enc_length])).1
    have h3 := r.enc_injective h2
    exact (Function.update_self (a := w) (v := y) (f := (a : Tm → Digest κ))).symm.trans
      (h3.trans (Function.update_self (a := w) (v := y') (f := (a : Tm → Digest κ))))

theorem sum_ite_countP {α : Type} (p : α → Bool) (A B : ℝ≥0∞) (l : List α) :
    (l.map fun t => if p t then A else B).sum = l.countP p * A + l.countP (fun t => !p t) * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    cases p x <;> simp <;> ring

/-- **The core bound**: the real and simulated experiments, written as
samples of salts and vertex answers followed by the observer on the
corresponding logs, are close. -/
theorem core_le (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (hsalt : Function.Injective sb) (q : Nat) (obs : VW κ s → AdaptiveComp (BO κ) Bool)
    (hobs : ∀ v, Within q (obs v)) :
    let μR := fun (g : Fin n → List.Vector Bool s) (a : Tm → Digest κ) =>
      ((obs (viewOf r n g qs a)).run (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a ++
        entries (σ := BO κ) (inp r n sb fixed msgL g) (TH r n qs) a)).map Prod.fst
    let μI := fun (g : Fin n → List.Vector Bool s) (a : Tm → Digest κ) =>
      ((obs (viewOf r n g qs a)).run (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a)).map Prod.fst
    let P := fun μ : (Fin n → List.Vector Bool s) → (Tm → Digest κ) → PMF Bool =>
      (uniformAnswer (Fin n → List.Vector Bool s)).bind fun g =>
        (sdist (σ := BO κ) (TH r n qs ++ TO r n qs) a0).bind (μ g)
    let ε := (n * q : ℝ≥0∞) / 2 ^ s +
      (((planP r n).foldl (fun acc e => vstep acc e.2.1 e.2.2) (n, 0)).2 * q : ℝ≥0∞) / 2 ^ κ
    P μR true ≤ P μI true + ε ∧ P μI true ≤ P μR true + ε := by
  intro μR μI P ε
  set Ug := uniformAnswer (Fin n → List.Vector Bool s)
  set S := sdist (σ := BO κ) (TH r n qs ++ TO r n qs) a0
  let X : (Fin n → List.Vector Bool s) → (Tm → Digest κ) → Set (List UInt8) :=
    fun g a => {x | ∃ t ∈ TH r n qs, x = inp r n sb fixed msgL g a t}
  let B := fun g a => bad (σ := BO κ) (X g a) (obs (viewOf r n g qs a))
    (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a)
  have hagree : ∀ g a, ∀ x ∉ X g a,
      QueryLog.lookup (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a ++
        entries (σ := BO κ) (inp r n sb fixed msgL g) (TH r n qs) a) x =
      (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a).lookup x := by
    intro g a x hx
    apply lookup_append_none
    apply lookup_entries_none
    intro t ht e
    exact hx ⟨t, ht, e.symm⟩
  have h1 : ∀ g a, μR g a true ≤ μI g a true + B g a := fun g a =>
    run_le_add_bad _ _ _ _ _ (hagree g a)
  have h2 : ∀ g a, μI g a true ≤ μR g a true + B g a := by
    intro g a
    have := run_le_add_bad (X g a) (obs (viewOf r n g qs a)) true _ _ (fun x hx => (hagree g a x hx).symm)
    rwa [bad_congr (σ := BO κ) (X g a) (obs (viewOf r n g qs a)) _ _ (hagree g a)] at this
  have hB : ex Ug (fun g => ex S (B g)) ≤ ε := by
    calc ex Ug (fun g => ex S (B g))
        ≤ ex Ug (fun g => ex S fun a => ((TH r n qs).map fun t =>
            bad (σ := BO κ) {inp r n sb fixed msgL g a t} (obs (viewOf r n g qs a))
              (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a)).sum) :=
          ex_mono _ fun g => ex_mono _ fun a => bad_list _ _ _ _
      _ = ((TH r n qs).map fun t => ex Ug fun g => ex S fun a =>
            bad (σ := BO κ) {inp r n sb fixed msgL g a t} (obs (viewOf r n g qs a))
              (entries (σ := BO κ) (inp r n sb fixed msgL g) (TO r n qs) a)).sum := by
          simp_rw [ex_list_sum]
      _ ≤ ((TH r n qs).map fun t => if isNode t then q * (Fintype.card (BO κ).Range : ℝ≥0∞)⁻¹
            else q * (Fintype.card (List.Vector Bool s) : ℝ≥0∞)⁻¹).sum :=
          List.sum_le_sum fun t ht =>
            vertex_bound r n sb fixed msgL qs hfit hsalt q obs hobs ht
      _ = _ := sum_ite_countP _ _ _ _
      _ ≤ ε := by
          have hR : (Fintype.card (BO κ).Range : ℝ≥0∞) = 2 ^ κ := by
            show ((Fintype.card (List.Vector Bool κ) : Nat) : ℝ≥0∞) = _
            rw [card_vector, Fintype.card_bool]; push_cast; rfl
          have hS : (Fintype.card (List.Vector Bool s) : ℝ≥0∞) = 2 ^ s := by
            rw [card_vector, Fintype.card_bool]; push_cast; rfl
          rw [hR, hS]
          have c1 := TH_nodes r n qs
          have c2 := TH_leaves r n qs
          have e1 : ((TH r n qs).countP (fun t => !isNode t) : ℝ≥0∞) * (q * (2 ^ s)⁻¹) ≤
              (n * q : ℝ≥0∞) / 2 ^ s := by
            rw [div_eq_mul_inv, mul_assoc]; gcongr
          have e2 : ((TH r n qs).countP isNode : ℝ≥0∞) * (q * (2 ^ κ)⁻¹) ≤
              (((planP r n).foldl (fun acc e => vstep acc e.2.1 e.2.2) (n, 0)).2 * q : ℝ≥0∞) / 2 ^ κ := by
            rw [div_eq_mul_inv, mul_assoc]; gcongr
          rw [add_comm]; exact add_le_add e1 e2
  change ex Ug (fun g => ex S fun a => μR g a true) ≤ ex Ug (fun g => ex S fun a => μI g a true) + ε ∧
    ex Ug (fun g => ex S fun a => μI g a true) ≤ ex Ug (fun g => ex S fun a => μR g a true) + ε
  constructor
  · calc ex Ug (fun g => ex S fun a => μR g a true)
        ≤ ex Ug (fun g => ex S fun a => μI g a true + B g a) :=
          ex_mono _ fun g => ex_mono _ fun a => h1 g a
      _ = ex Ug (fun g => ex S fun a => μI g a true) + ex Ug (fun g => ex S (B g)) := by
          rw [← ex_add]; exact congrArg (ex Ug) (funext fun g => ex_add S _ _)
      _ ≤ _ := add_le_add le_rfl hB
  · calc ex Ug (fun g => ex S fun a => μI g a true)
        ≤ ex Ug (fun g => ex S fun a => μR g a true + B g a) :=
          ex_mono _ fun g => ex_mono _ fun a => h2 g a
      _ = ex Ug (fun g => ex S fun a => μR g a true) + ex Ug (fun g => ex S (B g)) := by
          rw [← ex_add]; exact congrArg (ex Ug) (funext fun g => ex_add S _ _)
      _ ≤ _ := add_le_add le_rfl hB

end Assembly

end ArkMc.Privacy

/-! ## Uniform coins and the final theorem -/

namespace ArkMc.Privacy

open AdaptiveComp VCContract LazyOracle
open scoped ENNReal

theorem evalAt_bind' {σ : OracleSpec} {α β : Type} (H : σ.Domain → σ.Range) (c : AdaptiveComp σ α)
    (f : α → AdaptiveComp σ β) : evalAt H (c.bind f) = evalAt H (f (evalAt H c)) := by
  induction c with
  | ret a => rfl
  | call x k ih => exact ih (H x)

/-- The vectors of length `n` are the functions on `Fin n`. -/
def vecEquiv (Y : Type) (n : Nat) : (Fin n → Y) ≃ Vector Y n where
  toFun := Vector.ofFn
  invFun := Vector.get
  left_inv g := funext fun i => by simp [Vector.get]; rfl
  right_inv v := Vector.ext fun i hi => by simp [Vector.get]

/-- A PMF on vectors that gives every vector the same mass is uniform. -/
theorem ex_uniform_vector {Y : Type} [Fintype Y] [Nonempty Y] {n : Nat} (p : PMF (Vector Y n))
    (hp : ∀ a b, p a = p b) (G : (Fin n → Y) → ℝ≥0∞) :
    ex p (fun c => G c.get) = ex (uniformAnswer (Fin n → Y)) G := by
  set e := vecEquiv Y n
  set k := p (e fun _ => Classical.arbitrary Y)
  have hk : ∀ c, p c = k := fun c => hp c _
  have h1 : (Fintype.card (Fin n → Y) : ℝ≥0∞) * k = 1 := by
    rw [← p.tsum_coe, ← e.tsum_eq]
    simp only [hk, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hk' : k = (Fintype.card (Fin n → Y) : ℝ≥0∞)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)
  unfold ex
  rw [← e.tsum_eq]
  refine tsum_congr fun g => ?_
  rw [hk, hk', uniformAnswer_apply]
  show _ * G (e g).get = _ * G g
  rw [show (e g).get = g from e.left_inv g]

theorem values_map' {α : Type} {n : Nat} (msg : Vector α n) (qs : List (Fin n)) :
    qs.map msg.get = ArkMc.values msg.toList (qs.map Fin.val) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq : msg.toList[q.val]? = some (msg.get q) := by
      simp [Vector.get]
    simp only [List.map_cons, ArkMc.values, List.filterMap_cons, hq] at ih ⊢
    rw [ih]

end ArkMc.Privacy

namespace ArkMc

open VCContract VectorCommitment AdaptiveComp ArkMc.Privacy LazyOracle
open scoped ENNReal

variable {κ : Nat}

/-- **Selective-opening privacy of the based construction in the ROM.**

Corrected form of `privacy_rom` (Security.lean), which is false as stated:

* `hcoins`: the model's coin interpretation must not depend on the oracle.
  Otherwise `coinsAt H c := if H z = H₀ z then c else fixedSalts` is a faithful
  model (the honest program queries `z`), and under the lazy oracle the salts are
  the public fixed ones with probability `1 - 2^-κ`, so an observer recomputes a
  leaf digest and distinguishes two messages.
* `hfit`: separators encode the leaf index in 8 bytes and the level in 2; beyond
  that two vertices share an oracle input and a query-free observer distinguishes.

The simulator samples fresh salts and fresh digests for the hidden vertices (no
opened leaf below), then recomputes the opened part from the opened values. The
error counts one guess per hidden leaf salt (`≤ n`) and per hidden internal
vertex (`≤ vertexCount`). -/
theorem privacy_rom' {m s : Nat} (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (hsalt : Function.Injective saltBytes) (fixed : List.Vector Bool s) {H₀ : List UInt8 → Digest κ}
    (vm : VerifierModel (basedInstance (⟨r.at H₀, romLeaf (m := m) H₀ saltBytes, n, fixed⟩ :
      BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))) (VectorCommitment.Probability.byteOracle κ))
    (hvk : ∀ H, vm.vkAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (pm : ProverModel _ vm) (hck : ∀ H, pm.ckAt H = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩)
    (hcoins : ∀ H c, (pm.coinsAt H c).toList = c.toList)
    (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat) :
    SelectiveOpeningPrivacy pm q
      ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ) := by
  classical
  refine ⟨fun qs vals => (uniformAnswer (Fin n → List.Vector Bool s)).bind fun g =>
      (sdist (σ := BO κ) (TH r n (qs.val.map Fin.val)) a0).map fun h =>
        (chain (σ := BO κ) (inp r n saltBytes fixed (msgS n (qs.val.map Fin.val) vals) g)
          (TO r n (qs.val.map Fin.val)) h).bind fun a => .ret (viewOf r n g (qs.val.map Fin.val) a), ?_⟩
  intro msg qs observe hobs
  intro real ideal
  set qs' : List Nat := qs.val.map Fin.val with hqs'
  set msgL : List (Vector UInt8 m) := msg.toList with hmsgL
  have hl : msgL.length = n := Vector.length_toList
  set Ug := uniformAnswer (Fin n → List.Vector Bool s)
  set S := sdist (σ := BO κ) (TH r n qs' ++ TO r n qs') a0
  -- the real experiment
  have hfaith : ∀ (c : Vector (List.Vector Bool s) n) (H : (BO κ).Domain → (BO κ).Range),
      evalAt H (pm.honest msg c qs) = evalAt H (realProg r n saltBytes fixed msgL qs' c.get) := by
    intro c H
    refine (pm.faithful H msg c qs).trans ?_
    rw [realProg_evalAt r n saltBytes fixed msgL qs' H hl]
    have gen : ∀ (k : BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s))
        (hk : k = ⟨r.at H, romLeaf H saltBytes, n, fixed⟩) (cs : Vector (List.Vector Bool s) k.n),
        cs.toList = c.toList →
        ((commitBased k.cfg k.leaf msgL cs.toList).1,
          openBased k.cfg k.leaf msgL (commitBased k.cfg k.leaf msgL cs.toList).2.1 qs') =
        ((commitBased (r.at H) (romLeaf H saltBytes) msgL (List.ofFn c.get)).1,
          openBased (r.at H) (romLeaf H saltBytes) msgL (List.ofFn c.get) qs') := by
      intro k hk cs hcs
      subst hk
      have : List.ofFn c.get = c.toList := by
        apply List.ext_getElem <;> simp [Vector.get]
      rw [this, ← hcs]
      rfl
    exact gen (pm.ckAt H) (hck H) (pm.coinsAt H c) (hcoins H c)
  have hreal : real true = ex Ug fun g => ex S fun a =>
      ((observe (viewOf r n g qs' a)).run (entries (σ := BO κ) (inp r n saltBytes fixed msgL g) (TO r n qs') a ++
        entries (σ := BO κ) (inp r n saltBytes fixed msgL g) (TH r n qs') a)).map Prod.fst true := by
    show ex pm.honestCoins (fun c => simulateQ ((pm.honest msg c qs).bind observe) true) = _
    have hc : ∀ c : Vector (List.Vector Bool s) n, simulateQ ((pm.honest msg c qs).bind observe) =
        simulateQ ((realProg r n saltBytes fixed msgL qs' c.get).bind observe) := fun c =>
      simulateQ_congr fun H => by rw [Privacy.evalAt_bind', Privacy.evalAt_bind', hfaith c H]
    refine (congrArg (ex pm.honestCoins) (funext fun c => by rw [hc c])).trans ?_
    refine ex_uniform_vector pm.honestCoins huniform
      (fun g => simulateQ ((realProg r n saltBytes fixed msgL qs' g).bind observe) true) |>.trans ?_
    refine congrArg (ex Ug) (funext fun g => ?_)
    rw [real_run r n saltBytes fixed msgL qs' hfit g observe]
    rfl
  -- the simulated experiment
  have hag : ∀ i ∈ qs', (msgS n qs' (VCContract.values msg qs)).getD i (Vector.replicate m 0) =
      msgL.getD i (Vector.replicate m 0) := by
    intro i hi
    have hin : i < n := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact j.isLt
    have hr : ∀ q ∈ qs', q < msgL.length := by
      intro q hq; rw [hl]; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq; exact j.isLt
    have hv : VCContract.values msg qs = ArkMc.values msgL qs' := values_map' msg qs.val
    rw [hv]
    simp only [msgS, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hin,
      Option.map_some, Option.getD_some, lookup_values msgL qs' hr i, if_pos hi]
  have hideal : ideal true = ex Ug fun g => ex S fun a =>
      ((observe (viewOf r n g qs' a)).run (entries (σ := BO κ) (inp r n saltBytes fixed msgL g)
        (TO r n qs') a)).map Prod.fst true := by
    show ex _ (fun (prog : AdaptiveComp (BO κ) (VW κ s)) => simulateQ (prog.bind observe) true) = _
    rw [ex_bind]
    refine congrArg (ex Ug) (funext fun g => ?_)
    rw [ex_map]
    rw [show S = (sdist (σ := BO κ) (TH r n qs') a0).bind (sdist (σ := BO κ) (TO r n qs')) from
      sdist_append (σ := BO κ) _ _ _, ex_bind]
    refine congrArg (ex _) (funext fun h => ?_)
    show simulateQ (((chain (σ := BO κ) (inp r n saltBytes fixed (msgS n qs' (VCContract.values msg qs)) g)
      (TO r n qs') h).bind fun a => .ret (viewOf r n g qs' a)).bind observe) true = _
    rw [bind_assoc']
    exact DFunLike.congr_fun (ideal_run r n saltBytes fixed msgL qs' hfit _ hag g h observe) true
  have hc := core_le r n saltBytes fixed msgL qs' hfit hsalt q observe hobs
  rw [vertexCount_eq r n H₀, hreal, hideal]
  exact hc

end ArkMc
