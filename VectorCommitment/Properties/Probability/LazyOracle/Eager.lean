import VectorCommitment.Properties.Probability.LazyOracle.Presample
import VectorCommitment.Properties.Probability.LazyOracle.UntilBad

/-! # Eager evaluation of the lazy oracle

Uniform functions; the lazy oracle is a uniformly random function on any
finite set containing the program's queries (`run_eager`, `eager`); tables,
renaming and splitting of pre-sampled tables, and erasing log entries.
-/

namespace LazyOracle

open AdaptiveComp VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {σ : OracleSpec} {α : Type}

/-! ## Uniform distributions -/

section Uniform

variable {ι Y β : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y]

theorem bind_congr_support {γ : Type} (p : PMF γ) {f g : γ → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  apply PMF.ext
  intro b
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx
    simp [hx]

/-- Resampling one coordinate of a uniform function leaves it uniform. -/
theorem tsum_unif_update (i : ι) (F : (ι → Y) → ℝ≥0∞) :
    ∑' g, uniformAnswer (ι → Y) g * F g =
      ∑' g, uniformAnswer (ι → Y) g * ∑' y, uniformAnswer Y y * F (Function.update g i y) := by
  simp only [uniformAnswer_apply, tsum_fintype]
  let e : Equiv.Perm ((ι → Y) × Y) :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 i p.2, p.1 i)) (by
      intro p; simp)
  have key : ∑ p : (ι → Y) × Y, F (Function.update p.1 i p.2) = ∑ p : (ι → Y) × Y, F p.1 :=
    Fintype.sum_equiv e _ _ (fun p => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  simp_rw [← Finset.mul_sum]
  rw [key, ← Finset.mul_sum, ← mul_assoc (Fintype.card Y : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp), one_mul]

theorem unif_update (i : ι) (f : (ι → Y) → PMF β) :
    (uniformAnswer (ι → Y)).bind f =
      (uniformAnswer (ι → Y)).bind fun g => (uniformAnswer Y).bind fun y => f (Function.update g i y) := by
  apply PMF.ext
  intro b
  simp only [PMF.bind_apply]
  exact tsum_unif_update i (fun g => f g b)

end Uniform

/-! ## Eager evaluation of the lazy oracle -/

section Eager

variable {σ : OracleSpec} {α : Type}

/-- Every point a program may query, on any answer path. -/
def pts : AdaptiveComp σ α → Finset σ.Domain
  | .ret _ => ∅
  | .call d k => insert d (Finset.univ.biUnion fun r => pts (k r))

/-- The oracle that answers from the log, then from `H` on `D`. -/
noncomputable def ext (D : Finset σ.Domain) (L : QueryLog σ) (H : D → σ.Range) : σ.Domain → σ.Range :=
  fun x => (L.lookup x).getD (if h : x ∈ D then H ⟨x, h⟩ else default)

/-- The lazy oracle is a uniformly random function on any finite set
containing the program's queries. -/
theorem run_eager (D : Finset σ.Domain) (c : AdaptiveComp σ α) (hc : pts c ⊆ D) (L : QueryLog σ) :
    (c.run L).map Prod.fst = (uniformAnswer (D → σ.Range)).map fun H => evalAt (ext D L H) c := by
  induction c generalizing L with
  | ret a => simp only [run, PMF.pure_map, evalAt]; exact (PMF.map_const _ _).symm
  | call d k ih =>
    have hd : d ∈ D := hc (Finset.mem_insert_self _ _)
    have hk : ∀ r, pts (k r) ⊆ D := fun r =>
      (Finset.subset_biUnion_of_mem (fun r => pts (k r)) (Finset.mem_univ r)).trans
        ((Finset.subset_insert _ _).trans hc)
    cases hl : L.lookup d with
    | some r =>
      rw [run, hl, ih r (hk r)]
      congr 1
      funext H
      show evalAt _ (k r) = evalAt _ (k (ext D L H d))
      simp [ext, hl]
    | none =>
      rw [run, hl, PMF.map_bind]
      simp_rw [fun r => ih r (hk r) (L.append d r)]
      simp only [PMF.map]
      rw [unif_update (⟨d, hd⟩ : D)]
      rw [PMF.bind_comm]
      congr 1; funext H; congr 1; funext y
      have he : ext D L (Function.update H ⟨d, hd⟩ y) = ext D (L.append d y) H := by
        funext x
        by_cases hx : x = d
        · subst hx; simp [ext, hl, QueryLog.append, lookup_cons, hd]
        · have : ∀ h : x ∈ D, (⟨x, h⟩ : D) ≠ ⟨d, hd⟩ := fun h e => hx (congrArg Subtype.val e)
          simp only [ext, QueryLog.append, lookup_cons, hx, if_false]
          split_ifs with h
          · rw [Function.update_of_ne (this h)]
          · rfl
      have hy : ext D (L.append d y) H d = y := by simp [ext, QueryLog.append, lookup_cons]
      simp only [Function.comp_apply, evalAt, he, hy]

/-- Programs that agree under every fixed oracle have the same lazy-oracle
distribution: extra queries are invisible. -/
theorem simulateQ_congr {c c' : AdaptiveComp σ α} (h : ∀ H, evalAt H c = evalAt H c') :
    AdaptiveComp.simulateQ c = AdaptiveComp.simulateQ c' := by
  unfold AdaptiveComp.simulateQ
  rw [run_eager (pts c ∪ pts c') c Finset.subset_union_left,
    run_eager (pts c ∪ pts c') c' Finset.subset_union_right]
  simp_rw [h]

end Eager

/-! ## Eager tables -/

section Eager

variable {β : Type}

/-- Every oracle input appearing anywhere in a program (finite: finite answers). -/
noncomputable def points : AdaptiveComp σ α → Finset σ.Domain
  | .ret _ => ∅
  | .call d k => insert d (Finset.univ.biUnion fun r => points (k r))

theorem evalAt_congr (c : AdaptiveComp σ α) : ∀ (H H' : σ.Domain → σ.Range),
    (∀ x ∈ points c, H x = H' x) → evalAt H c = evalAt H' c := by
  induction c with
  | ret a => intro _ _ _; rfl
  | call d k ih =>
    intro H H' h
    have hd : H d = H' d := h d (by simp [points])
    change evalAt H (k (H d)) = evalAt H' (k (H' d))
    rw [hd]
    exact ih _ H H' fun x hx => h x
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨H' d, Finset.mem_univ _, hx⟩)))

/-- The oracle a log defines (default off the log). -/
noncomputable def tableFn (T : QueryLog σ) : σ.Domain → σ.Range := fun x => (T.lookup x).getD default

theorem run_full (c : AdaptiveComp σ α) : ∀ T : QueryLog σ, (∀ x ∈ points c, (T.lookup x).isSome) →
    (c.run T).map Prod.fst = PMF.pure (evalAt (tableFn T) c) := by
  induction c with
  | ret a => intro T _; rw [AdaptiveComp.run_ret, PMF.pure_map]; rfl
  | call d k ih =>
    intro T h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h d (by simp [points]))
    simp only [AdaptiveComp.run, hv]
    have : tableFn T d = v := by simp [tableFn, hv]
    change _ = PMF.pure (evalAt (tableFn T) (k (tableFn T d)))
    rw [this]
    exact ih v T fun x hx => h x
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hx⟩)))

theorem points_bind (c : AdaptiveComp σ α) (f : α → AdaptiveComp σ β) (H : σ.Domain → σ.Range) :
    points (f (evalAt H c)) ⊆ points (c.bind f) := by
  induction c with
  | ret a => exact subset_rfl
  | call d k ih =>
    intro x hx
    have := ih (H d) hx
    simp only [AdaptiveComp.bind, points, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact Or.inr ⟨H d, this⟩

theorem lookup_append_log (T L : QueryLog σ) (x : σ.Domain) :
    QueryLog.lookup (T ++ L) x = (T.lookup x).or (L.lookup x) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    by_cases h : e.1 = x
    · simp [QueryLog.lookup, h]
    · simp only [QueryLog.lookup, List.cons_append, List.find?_cons, h, decide_false] at ih ⊢
      exact ih

theorem presample_eq_map : ∀ (ds : List σ.Domain) (L : QueryLog σ),
    presample ds L = (presample ds []).map (· ++ L) := by
  intro ds
  induction ds with
  | nil => intro L; simp only [presample, PMF.pure_map, List.nil_append]
  | cons d ds ih =>
    intro L
    simp only [presample, PMF.map_bind]
    congr 1; funext h
    rw [ih, ih (QueryLog.append [] d h), PMF.map_comp]
    congr 1; funext T; simp [QueryLog.append]

/-- A function of logs that depends only on their lookups. -/
def LookupInv (F : QueryLog σ → β) : Prop := ∀ L₁ L₂ : QueryLog σ, L₁.lookup = L₂.lookup → F L₁ = F L₂

theorem presample_bind_congr (ds : List σ.Domain) {L₁ L₂ : QueryLog σ} (h : L₁.lookup = L₂.lookup)
    {F : QueryLog σ → PMF β} (hF : LookupInv F) :
    (presample ds L₁).bind F = (presample ds L₂).bind F := by
  rw [presample_eq_map ds L₁, presample_eq_map ds L₂, PMF.bind_map, PMF.bind_map]
  congr 1; funext T
  exact hF _ _ (by funext x; simp only [lookup_append_log, h])

theorem presample_perm {ds₁ ds₂ : List σ.Domain} (hp : ds₁.Perm ds₂) :
    ∀ (L : QueryLog σ) {F : QueryLog σ → PMF β}, LookupInv F →
      (presample ds₁ L).bind F = (presample ds₂ L).bind F := by
  induction hp with
  | nil => intro _ _ _; rfl
  | cons x _ ih =>
    intro L F hF
    simp only [presample, PMF.bind_bind]
    congr 1; funext h
    exact ih _ hF
  | swap x y l =>
    intro L F hF
    by_cases e : x = y
    · subst e; rfl
    simp only [presample, PMF.bind_bind]
    rw [PMF.bind_comm]
    congr 1; funext h; congr 1; funext h'
    apply presample_bind_congr _ _ hF
    funext z
    simp only [lookup_append]
    by_cases h1 : y = z <;> by_cases h2 : x = z <;> simp_all
  | trans _ _ ih₁ ih₂ => intro L F hF; exact (ih₁ L hF).trans (ih₂ L hF)

/-- Rename the inputs of a log. -/
def rename (τ : σ.Domain → σ.Domain) (L : QueryLog σ) : QueryLog σ := L.map fun e => (τ e.1, e.2)

theorem lookup_rename (τ : Equiv.Perm σ.Domain) (L : QueryLog σ) (x : σ.Domain) :
    (rename τ L).lookup x = L.lookup (τ.symm x) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases h : e.1 = τ.symm x
    · have h' : τ e.1 = x := by rw [h]; simp
      simp [rename, QueryLog.lookup, h]
    · have h' : ¬ τ e.1 = x := fun e' => h (by rw [← e']; simp)
      simp only [rename, QueryLog.lookup, List.map_cons, List.find?_cons, h, h', decide_false] at ih ⊢
      exact ih

theorem presample_map_rename (τ : σ.Domain → σ.Domain) : ∀ (ds : List σ.Domain) (L : QueryLog σ),
    (presample ds L).map (rename τ) = presample (ds.map τ) (rename τ L) := by
  intro ds
  induction ds with
  | nil => intro L; simp only [presample, PMF.pure_map, List.map_nil]
  | cons d ds ih =>
    intro L
    simp only [presample, PMF.map_bind, List.map_cons]
    congr 1; funext h
    rw [ih]; rfl

theorem presample_rename_inv (τ : Equiv.Perm σ.Domain) (ds : List σ.Domain) (hnd : ds.Nodup)
    (hτ : ∀ x, τ x ∈ ds ↔ x ∈ ds) {F : QueryLog σ → PMF β} (hF : LookupInv F) :
    (presample ds []).bind (fun T => F (rename τ T)) = (presample ds []).bind F := by
  have h1 : (presample ds []).bind (fun T => F (rename τ T)) =
      ((presample ds []).map (rename τ)).bind F := by rw [PMF.bind_map]; rfl
  rw [h1, presample_map_rename]
  refine presample_perm ?_ _ hF
  rw [List.perm_ext_iff_of_nodup (hnd.map τ.injective) hnd]
  intro a
  rw [List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩; exact (hτ b).mpr hb
  · intro ha; exact ⟨τ.symm a, (hτ _).mp (by simpa using ha), by simp⟩

theorem presample_append_list : ∀ (ds₁ ds₂ : List σ.Domain) (L : QueryLog σ),
    presample (ds₁ ++ ds₂) L = (presample ds₁ L).bind (presample ds₂) := by
  intro ds₁
  induction ds₁ with
  | nil => intro ds₂ L; simp [presample]
  | cons d ds ih =>
    intro ds₂ L
    simp only [List.cons_append, presample, PMF.bind_bind, ih]

theorem simulateQFrom_lookupInv (c : AdaptiveComp σ α) :
    LookupInv fun L => AdaptiveComp.simulateQFrom c L :=
  fun L₁ L₂ h => run_congr c L₁ L₂ h

end Eager

/-! ## Erasing log entries and splitting a pre-sampled table -/

section Erase

variable {β : Type}

theorem lookup_cons_ne (e : σ.Domain × σ.Range) (L : QueryLog σ) {x : σ.Domain} (h : e.1 ≠ x) :
    QueryLog.lookup (e :: L) x = L.lookup x := by
  simp [QueryLog.lookup, h]

theorem lookup_cons_self (e : σ.Domain × σ.Range) (L : QueryLog σ) :
    QueryLog.lookup (e :: L) e.1 = some e.2 := by
  simp [QueryLog.lookup]

open Classical in
/-- Drop the entries of a log at the points of `U`. -/
noncomputable def eraseL (U : Set σ.Domain) (L : QueryLog σ) : QueryLog σ :=
  L.filter fun e => !decide (e.1 ∈ U)

open Classical in
theorem lookup_eraseL (U : Set σ.Domain) (L : QueryLog σ) (x : σ.Domain) :
    (eraseL U L).lookup x = if x ∈ U then none else L.lookup x := by
  classical
  induction L with
  | nil => simp [eraseL, QueryLog.lookup]
  | cons e L ih =>
    by_cases he : e.1 ∈ U
    · have h1 : eraseL U (e :: L) = eraseL U L := by simp [eraseL, he]
      rw [h1, ih]
      by_cases hx : x ∈ U
      · simp [hx]
      · have : e.1 ≠ x := fun h => hx (h ▸ he)
        simp [hx, lookup_cons_ne e L this]
    · have h1 : eraseL U (e :: L) = e :: eraseL U L := by simp [eraseL, he]
      rw [h1]
      by_cases hex : e.1 = x
      · subst hex
        simp only [lookup_cons_self, he, ite_false]
      · rw [lookup_cons_ne e _ hex, lookup_cons_ne e _ hex, ih]

theorem eraseL_congr (U : Set σ.Domain) {L₁ L₂ : QueryLog σ} (h : L₁.lookup = L₂.lookup) :
    (eraseL U L₁).lookup = (eraseL U L₂).lookup := by
  funext x; rw [lookup_eraseL, lookup_eraseL, h]

theorem presample_bind_const (ds : List σ.Domain) (L : QueryLog σ) (K : QueryLog σ → PMF β)
    (h : ∀ T ∈ (presample ds L).support, K T = K L) : (presample ds L).bind K = K L := by
  rw [bind_congr_support (f := K) (g := fun _ => K L) _ h, PMF.bind_const]

theorem presample_simulateQFrom (c : AdaptiveComp σ α) (ds : List σ.Domain) (L : QueryLog σ)
    (hnd : ds.Nodup) (hL : ∀ d ∈ ds, L.lookup d = none) :
    (presample ds L).bind (fun T => AdaptiveComp.simulateQFrom c T) = AdaptiveComp.simulateQFrom c L :=
  (presample_run c ds L hnd hL).symm

open Classical in
/-- Split a pre-sampled table into its part outside `E` and its part inside `E`. -/
theorem presample_split (D : List σ.Domain) (E : Set σ.Domain) {K : QueryLog σ → PMF β}
    (hK : LookupInv K) :
    (presample D []).bind K = (presample (D.filter fun x => !decide (x ∈ E)) []).bind fun T₁ =>
      (presample (D.filter fun x => decide (x ∈ E)) T₁).bind K := by
  have hp : ((D.filter fun x => !decide (x ∈ E)) ++ D.filter fun x => decide (x ∈ E)).Perm D :=
    List.perm_append_comm.trans (List.filter_append_perm (fun x => decide (x ∈ E)) D)
  rw [← presample_perm hp [] hK, presample_append_list, PMF.bind_bind]

open Classical in
theorem split_out (D : List σ.Domain) (E : Set σ.Domain) {T₁ : QueryLog σ}
    (hT₁ : T₁ ∈ (presample (D.filter fun x => !decide (x ∈ E)) []).support) :
    ∀ x ∈ E, T₁.lookup x = none := by
  intro x hx
  refine (presample_lookup_not_mem _ [] T₁ hT₁ x fun hm => ?_).trans rfl
  have := (List.mem_filter.mp hm).2
  simp [hx] at this

open Classical in
theorem split_agree (D : List σ.Domain) (E : Set σ.Domain) {T₁ T : QueryLog σ}
    (hT : T ∈ (presample (D.filter fun x => decide (x ∈ E)) T₁).support) :
    ∀ x ∉ E, T.lookup x = T₁.lookup x := by
  intro x hx
  refine presample_lookup_not_mem _ T₁ T hT x fun hm => ?_
  have := (List.mem_filter.mp hm).2
  simp [hx] at this

open Classical in
theorem presample_split_eq (D : List σ.Domain) (E : Set σ.Domain) {K K' : QueryLog σ → PMF β}
    (hK : LookupInv K)
    (h : ∀ T₁ ∈ (presample (D.filter fun x => !decide (x ∈ E)) []).support,
      (presample (D.filter fun x => decide (x ∈ E)) T₁).bind K = K' T₁) :
    (presample D []).bind K = (presample (D.filter fun x => !decide (x ∈ E)) []).bind K' := by
  rw [presample_split D E hK]; exact bind_congr_support _ h

theorem hit_congr (S : Set σ.Domain) (c : AdaptiveComp σ α) {L₁ L₂ : QueryLog σ}
    (h : L₁.lookup = L₂.lookup) : hit S c L₁ = hit S c L₂ := by
  rw [hit_eq_track, hit_eq_track, run_congr _ L₁ L₂ h]

end Erase

/-! ## Eager evaluation of an honest program followed by an observer -/

/-- Lazy sampling = eager sampling of a table covering the honest program: the
honest program followed by an observer is the observer run, from a pre-sampled
table `T` on `D`, on the view `evalAt (tableFn T) hp`. -/
theorem eager {β γ : Type} (hp : AdaptiveComp σ β) (obs : β → AdaptiveComp σ γ) (D : List σ.Domain)
    (hnd : D.Nodup) (hD : ∀ x ∈ points hp, x ∈ D) :
    AdaptiveComp.simulateQ (hp.bind obs) =
      (presample D []).bind fun T => AdaptiveComp.simulateQFrom (obs (evalAt (tableFn T) hp)) T := by
  classical
  set X := hp.bind obs
  set Dx := (points X).toList.filter fun x => x ∉ D
  have hDx : Dx.Nodup := (Finset.nodup_toList _).filter _
  have hdisj : ∀ x ∈ Dx, x ∉ D := fun x hx => by simpa using (List.mem_filter.mp hx).2
  have hfull : (D ++ Dx).Nodup :=
    List.nodup_append.mpr ⟨hnd, hDx, fun a ha b hb e => hdisj b hb (e ▸ ha)⟩
  have hXD : ∀ x ∈ points X, x ∈ D ++ Dx := by
    intro x hx
    by_cases h : x ∈ D
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨Finset.mem_toList.mpr hx, by simpa using h⟩)
  unfold AdaptiveComp.simulateQ AdaptiveComp.simulateQFrom
  rw [show (QueryLog.empty : QueryLog σ) = [] from rfl, presample_run X (D ++ Dx) [] hfull (fun _ _ => rfl), presample_append_list, PMF.bind_bind]
  refine bind_congr_support _ fun T hT => ?_
  have hTD : ∀ x ∉ D, T.lookup x = none := fun x hx =>
    (presample_lookup_not_mem D [] T hT x hx).trans rfl
  rw [presample_run (obs (evalAt (tableFn T) hp)) Dx T hDx (fun d hd => hTD d (hdisj d hd))]
  refine bind_congr_support _ fun T₂ hT₂ => ?_
  have hsome : ∀ x ∈ D ++ Dx, (T₂.lookup x).isSome := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · by_cases hx' : x ∈ Dx
      · obtain ⟨v, hv⟩ := presample_lookup_mem Dx T T₂ hT₂ x hx'; simp [hv]
      · rw [presample_lookup_not_mem Dx T T₂ hT₂ x hx']
        obtain ⟨v, hv⟩ := presample_lookup_mem D [] T hT x h; simp [hv]
    · obtain ⟨v, hv⟩ := presample_lookup_mem Dx T T₂ hT₂ x h; simp [hv]
  have hagree : evalAt (tableFn T) hp = evalAt (tableFn T₂) hp := by
    refine evalAt_congr hp _ _ fun x hx => ?_
    have hx' : x ∉ Dx := fun h => hdisj x h (hD x hx)
    simp [tableFn, presample_lookup_not_mem Dx T T₂ hT₂ x hx']
  rw [run_full X T₂ fun x hx => hsome x (hXD x hx), hagree,
    run_full _ T₂ fun x hx => hsome x (hXD x (points_bind hp obs _ hx))]
  rw [show X = hp.bind obs from rfl, evalAt_bind']

end LazyOracle
