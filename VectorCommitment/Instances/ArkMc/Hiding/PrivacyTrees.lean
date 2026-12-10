import VectorCommitment.Instances.ArkMc.Rom.Security
import VectorCommitment.Properties.Probability.LazyOracle
import Batteries.Data.Vector.Lemmas

/-! # Hiding of the based construction: symbolic trees

Symbolic digests and their naturality under interpreting symbols, for
`privacy_rom'` in `Privacy.lean`.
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
