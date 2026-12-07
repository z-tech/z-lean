import IOPKnowledge.ProbBridge
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Joint observations of finite independent masks. The shift in each block may depend on
all earlier private coins. A block can reveal a proper subgroup, as happens with repeated
queries to the same committed vector. -/
namespace IOPKnowledge.TriangularObservation
open IOPContract

variable {I : Type} [Fintype I] [DecidableEq I] {C Y : I → Type}
    [∀ i, AddCommGroup (C i)] [∀ i, Fintype (C i)] [∀ i, AddCommGroup (Y i)]

/-- The full joint view has the law of its diagonal observation maps. Each offset has
a preimage and is determined by earlier private coins. -/
theorem joint (earlier : I → I → Prop) (wf : WellFounded earlier)
    (diag : (i : I) → C i →+ Y i) (obs : ((i : I) → C i) → (i : I) → Y i)
    (inImage : ∀ c i, ∃ a, diag i a = obs c i - diag i (c i))
    (causal : ∀ i c d, (∀ j, earlier j i → c j = d j) →
      obs c i - diag i (c i) = obs d i - diag i (d i))
    (test : ((i : I) → Y i) → Bool) :
    prob (fun c => test (obs c)) = prob (fun (c : (i : I) → C i) => test (fun i => diag i (c i))) := by
  classical
  let offset (c : (j : I) → C j) (i : I) : C i := Function.invFun (diag i) (obs c i - diag i (c i))
  let normalize (c : (i : I) → C i) (i : I) := c i + offset c i
  have visible c : (fun i => diag i (normalize c i)) = obs c := by
    funext i
    simp only [normalize, map_add, offset, Function.invFun_eq (inImage c i)]
    abel
  have injective : Function.Injective normalize := by
    intro c d h
    funext i
    induction i using wf.induction with
    | h i prev =>
      have equalOffset : offset c i = offset d i := congrArg (Function.invFun (diag i)) (causal i c d prev)
      have same := congrFun h i
      simpa only [normalize, equalOffset, add_left_inj] using same
  have law := ProbBridge.prob_bijective normalize
    ((Finite.injective_iff_bijective).mp injective) (fun c => test (fun i => diag i (c i)))
  simpa only [visible] using law

/-- Two additive observations with the same range have the same law on every test. -/
theorem sameRange {A B V : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup V]
    [Fintype A] [Fintype B] [Fintype V] (f : A →+ V) (g : B →+ V)
    (images : f.range = g.range) (test : V → Bool) :
    prob (fun a => test (f a)) = prob (fun b => test (g b)) := by
  classical
  let g' : B →+ f.range := g.codRestrict _ fun b => images ▸ ⟨b, rfl⟩
  have onto : Function.Surjective g' := by
    rintro ⟨v, hv⟩
    rw [images] at hv
    obtain ⟨b, hb⟩ := hv
    exact ⟨b, Subtype.ext hb⟩
  let event (v : f.range) := test v.val
  have left := ProbBridge.prob_masked_surjective f.rangeRestrict f.rangeRestrict_surjective 0 event
  have right := ProbBridge.prob_masked_surjective g' onto 0 event
  simp only [add_zero] at left right
  convert left.trans right.symm using 1 <;> rfl

private def piMap (maps : (i : I) → C i →+ Y i) : ((i : I) → C i) →+ ((i : I) → Y i) where
  toFun c i := maps i (c i)
  map_zero' := funext fun i => (maps i).map_zero
  map_add' a b := funext fun i => (maps i).map_add (a i) (b i)

private theorem piRange (maps : (i : I) → C i →+ Y i) (v : (i : I) → Y i) :
    v ∈ (piMap maps).range ↔ ∀ i, v i ∈ (maps i).range := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨a i, rfl⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

/-- A protocol supplies its raw coin layout, its public layout and a local offset law.
Real and simulator maps can have different input dimensions and duplicate output coordinates. -/
theorem simulate {Raw Sim View : Type} [Fintype Raw] [Fintype Sim]
    {S : I → Type} [∀ i, AddCommGroup (S i)] [∀ i, Fintype (S i)] [∀ i, Fintype (Y i)]
    (earlier : I → I → Prop) (wf : WellFounded earlier)
    (coins : Raw ≃ ((i : I) → C i)) (simCoins : Sim ≃ ((i : I) → S i))
    (diag : (i : I) → C i →+ Y i) (project : (i : I) → S i →+ Y i)
    (images : ∀ i, (diag i).range = (project i).range) (obs : Raw → Sim)
    (causal : ∀ i c d, (∀ j, earlier j i → coins c j = coins d j) →
      project i (simCoins (obs c) i) - diag i (coins c i) =
      project i (simCoins (obs d) i) - diag i (coins d i))
    (render : ((i : I) → Y i) → View) (test : View → Bool) :
    prob (fun c => test (render (piMap project (simCoins (obs c))))) =
      prob (fun s => test (render (piMap project (simCoins s)))) := by
  classical
  let applyTest := test ∘ render
  let visible (c : (i : I) → C i) := piMap project (simCoins (obs (coins.symm c)))
  have shift c i : ∃ a, diag i a = visible c i - diag i (c i) := by
    apply AddSubgroup.sub_mem (diag i).range
    · rw [images]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have jointLaw := joint earlier wf diag visible shift (fun i c d h => by
    simpa only [visible, piMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.apply_symm_apply] using causal i (coins.symm c) (coins.symm d)
      (by simpa only [Equiv.apply_symm_apply] using h)) applyTest
  have eqRange : (piMap diag).range = (piMap project).range := by
    ext v
    simp only [piRange, images]
  have base := sameRange (piMap diag) (piMap project) eqRange applyTest
  have start := ProbBridge.prob_bijective coins.symm coins.symm.bijective
    (fun c => applyTest (piMap project (simCoins (obs c))))
  have finish := ProbBridge.prob_bijective simCoins simCoins.bijective
    (fun s => applyTest (piMap project s))
  exact start.symm.trans (jointLaw.trans (base.trans finish.symm))

end IOPKnowledge.TriangularObservation
