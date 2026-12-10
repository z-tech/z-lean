import VectorCommitment.Instances.ArkMc.Hiding.PrivacyInstance

/-! # Hiding of the based construction in the random-oracle model

`privacy_rom'`: the book's Lemmas "MT_Commitment is hiding" and "MT_Commitment
and MT_Proof are hiding", as selective-opening privacy, for the salted (based)
construction. See the docstring of `privacy_rom'` for the corrections to
`privacy_rom`.
-/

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

/-- The vectors of length `n` are the functions on `Fin n`. -/
def vecEquiv (Y : Type) (n : Nat) : (Fin n → Y) ≃ Vector Y n where
  toFun := Vector.ofFn
  invFun := Vector.get
  left_inv g := funext (Vector.get_ofFn g)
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

* `hcoins : pm.ObliviousCoins`: the model's coin interpretation must not depend
  on the oracle.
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
    (hcoins : pm.ObliviousCoins)
    (hfit : n < 256 ^ 8 ∧ r.arities.length < 256 ^ 2)
    (huniform : ∀ a b, pm.honestCoins a = pm.honestCoins b) (q : Nat) :
    SelectiveOpeningPrivacy pm q
      ((n * q : ℝ≥0∞) / 2 ^ s + ((r.at H₀).vertexCount n * q : ℝ≥0∞) / 2 ^ κ) := by
  have hcoins' :=
    coins_toList_of_oblivious pm (fun H => (congrArg BasedKey.n (hck H)).trans rfl) hcoins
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
    exact gen (pm.ckAt H) (hck H) (pm.coinsAt H c) (hcoins' H c)
  have hreal : real true = ex Ug fun g => ex S fun a =>
      ((observe (viewOf r n g qs' a)).run (entries (σ := BO κ) (inp r n saltBytes fixed msgL g) (TO r n qs') a ++
        entries (σ := BO κ) (inp r n saltBytes fixed msgL g) (TH r n qs') a)).map Prod.fst true := by
    show ex pm.honestCoins (fun c => simulateQ ((pm.honest msg c qs).bind observe) true) = _
    have hc : ∀ c : Vector (List.Vector Bool s) n, simulateQ ((pm.honest msg c qs).bind observe) =
        simulateQ ((realProg r n saltBytes fixed msgL qs' c.get).bind observe) := fun c =>
      simulateQ_congr fun H => by rw [evalAt_bind', evalAt_bind', hfaith c H]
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
