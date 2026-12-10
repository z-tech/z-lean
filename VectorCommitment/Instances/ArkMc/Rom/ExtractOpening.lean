import VectorCommitment.Instances.ArkMc.Rom.Extract

/-! # Straightline extraction for ark-mc: the accepted proof is the canonical opening

`extract_opening`: the accepted proof is the canonical opening of the extracted
trapdoor, and the counterexample `Counterexample.opening_ne_openProof`: it need
not be `openProof` of the extracted message.
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

variable {κ : Nat}

/-! ## The accepted proof is the canonical opening of the extracted trapdoor -/

/-- The extracted trapdoor: every layer of the extracted tree, bottom (the
message) first, up to the cap. Unknown items are `none`. -/
noncomputable def RomConfig.extractLayers (r : RomConfig κ) (n : Nat) (L : DLog κ) :
    List (Nat × Nat × Bool) → Nat → List (Option (Digest κ)) → List (List (Option (Digest κ)))
  | [], _, U => [U]
  | (j, a, b) :: rest, w, U =>
    r.extractUp n L ((j, a, b) :: rest) w U :: r.extractLayers n L rest (nextWidth a b w) U

/-- The canonical opening read from a trapdoor (layers, bottom first), as
`openProof` builds it: at every level, for every block with a flagged
(verifier-known) item, the unflagged children in order (`emit`); a block's
digest is flagged if one of its children is, promoted items keep their flag.
The items are read from the trapdoor instead of being recomputed by hashing. -/
def trapdoorOpen {α : Type} :
    List (Nat × Nat × Bool) → List Bool → List (List (Option α)) → List (List (Option α))
  | (_, a, b) :: rest, fl, E :: Es =>
    ((split a b (fl.zip E)).1.map emit).flatten ::
      trapdoorOpen rest ((split a b (fl.zip E)).1.map (fun B => B.any (·.1)) ++
        (split a b (fl.zip E)).2.map Prod.fst) Es
  | _, _, _ => []

/-- `extractBlocks` as a list of blocks. -/
noncomputable def RomConfig.extractPieces (r : RomConfig κ) (L : DLog κ) (a : Nat)
    (sep : Nat → Nat → Sep) : Nat → List Nat → List (Option (Digest κ)) → List (List (Option (Digest κ)))
  | _, [], _ => []
  | i, k :: ks, us => r.decodeAt L a (sep i k) k (us.headD none) :: r.extractPieces L a sep (i + 1) ks us.tail

theorem extractBlocks_eq (r : RomConfig κ) (L : DLog κ) (a : Nat) (sep : Nat → Nat → Sep) :
    ∀ (i : Nat) (ks : List Nat) (U : List (Option (Digest κ))),
      r.extractBlocks L a sep i ks U = (r.extractPieces L a sep i ks U).flatten
  | _, [], _ => rfl
  | i, k :: ks, U => by
    simp only [RomConfig.extractBlocks, RomConfig.extractPieces, List.flatten_cons,
      extractBlocks_eq r L a sep (i + 1) ks]

theorem extractPieces_length (r : RomConfig κ) (L : DLog κ) (a : Nat) (sep : Nat → Nat → Sep) :
    ∀ (i : Nat) (ks : List Nat) (U : List (Option (Digest κ))),
      (r.extractPieces L a sep i ks U).map List.length = ks
  | _, [], _ => rfl
  | i, k :: ks, U => by
    simp only [RomConfig.extractPieces, List.map_cons, r.decodeAt_length,
      extractPieces_length r L a sep (i + 1) ks]

theorem flatten_unique {β : Type} : ∀ {Xs Ys : List (List β)} {R R' : List β},
    Xs.map List.length = Ys.map List.length → Xs.flatten ++ R = Ys.flatten ++ R' → Xs = Ys ∧ R = R'
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | x :: Xs, y :: Ys, R, R', hl, h => by
    simp only [List.map_cons, List.cons.injEq] at hl
    simp only [List.flatten_cons, List.append_assoc] at h
    obtain ⟨h1, h2⟩ := List.append_inj h hl.1
    obtain ⟨h3, h4⟩ := flatten_unique hl.2 h2
    exact ⟨by rw [h1, h3], h4⟩

theorem split_of_pieces {β : Type} {a : Nat} (ha : 0 < a) (b : Bool) {l : List β} {Xs : List (List β)}
    {R : List β} (hl : l = Xs.flatten ++ R) (hX : Xs.map List.length = blockSizes a b l.length) :
    split a b l = (Xs, R) := by
  have h1 := split_flatten a ha b l
  have h2 := blockSizes_eq a b l
  obtain ⟨e1, e2⟩ := flatten_unique (Xs := (split a b l).1) (Ys := Xs) (by rw [← h2, hX])
    (h1.trans hl)
  exact Prod.ext e1 e2

theorem split_zip_fst {β γ : Type} (a : Nat) (b : Bool) {l₁ : List β} {l₂ : List γ}
    (hl : l₁.length = l₂.length) :
    (split a b (l₁.zip l₂)).1.map (List.map Prod.fst) = (split a b l₁).1 ∧
      (split a b (l₁.zip l₂)).2.map Prod.fst = (split a b l₁).2 := by
  have := split_map a b Prod.fst (l₁.zip l₂)
  rw [List.map_fst_zip (by omega)] at this
  rw [this]; exact ⟨rfl, rfl⟩

theorem split_zip_snd {β γ : Type} (a : Nat) (b : Bool) {l₁ : List β} {l₂ : List γ}
    (hl : l₁.length = l₂.length) :
    (split a b (l₁.zip l₂)).1.map (List.map Prod.snd) = (split a b l₂).1 := by
  have := split_map a b Prod.snd (l₁.zip l₂)
  rw [List.map_snd_zip (by omega)] at this
  rw [this]

theorem fill_emit {α : Type} : ∀ {b : List (Option α)} {s ys s' : List α}, fill b s = some (ys, s') →
    ∀ z : List (Bool × Option α), z.map Prod.fst = b.map Option.isSome → z.map Prod.snd = ys.map some →
      ∃ t, s = t ++ s' ∧ t.map some = z.filterMap (fun p => if p.1 then none else some p.2)
  | [], s, ys, s', h, z, h1, h2 => by
    simp only [fill, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.map_nil, List.map_eq_nil_iff] at h1
    subst h1
    exact ⟨[], rfl, rfl⟩
  | some x :: b, s, ys, s', h, z, h1, h2 => by
    simp only [fill, Option.map_eq_some_iff] at h
    obtain ⟨⟨ys₁, s₁⟩, hf, e⟩ := h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    match z, h1, h2 with
    | (f, e) :: z₁, h1, h2 =>
      simp only [List.map_cons, List.cons.injEq, Option.isSome_some] at h1 h2
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨t, ht, htm⟩ := fill_emit hf z₁ h1 h2.2
      exact ⟨t, ht, by simp [htm]⟩
  | none :: b, [], ys, s', h, z, _, _ => by simp [fill] at h
  | none :: b, y :: s, ys, s', h, z, h1, h2 => by
    simp only [fill, Option.map_eq_some_iff] at h
    obtain ⟨⟨ys₁, s₁⟩, hf, e⟩ := h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    match z, h1, h2 with
    | (f, e) :: z₁, h1, h2 =>
      simp only [List.map_cons, List.cons.injEq, Option.isSome_none] at h1 h2
      obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      obtain ⟨t, ht, htm⟩ := fill_emit hf z₁ h1 h2
      exact ⟨y :: t, by rw [ht]; rfl, by simp [htm]⟩

theorem any_fst_eq {α : Type} {z : List (Bool × Option α)} {b : List (Option α)}
    (h : z.map Prod.fst = b.map Option.isSome) : z.any (·.1) = b.any Option.isSome := by
  have e1 : z.any (·.1) = (z.map Prod.fst).any id := by simp [List.any_map]
  have e2 : b.any Option.isSome = (b.map Option.isSome).any id := by simp [List.any_map]
  rw [e1, e2, h]

theorem verifyBlocksM_isSome {α : Type} (hash : Sep → List α → Option α) (sep : Nat → Nat → Sep) :
    ∀ (Bs : List (List (Option α))) (i : Nat) (s : List α) (o : List (Option α)) (rest : List α),
      verifyBlocksM (m := Option) hash sep i Bs s = some (some (o, rest)) →
        o.map Option.isSome = Bs.map (fun b => b.any Option.isSome)
  | [], _, _, _, _, h => by
    simp only [verifyBlocksM, opt_pure_eq, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | b :: bs, i, s, o, rest, h => by
    simp only [verifyBlocksM] at h
    split_ifs at h with hb
    · split at h
      · cases h
      · simp only [opt_bind_eq_some, opt_pure_eq, Option.map_eq_some_iff] at h
        obtain ⟨d, _, t, ht, ⟨o', r'⟩, rfl, e⟩ := h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp [hb, verifyBlocksM_isSome hash sep bs _ _ o' r' ht]
    · simp only [opt_bind_eq_some, opt_pure_eq, Option.map_eq_some_iff] at h
      obtain ⟨_, ht, ⟨o', r'⟩, rfl, e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp only [Bool.not_eq_true] at hb
      simp [hb, verifyBlocksM_isSome hash sep bs _ _ o' r' ht]

section Opening

variable {r : RomConfig κ} {n : Nat} {Lc : DLog κ}
  {hf : Nat → Sep → List (Digest κ) → Option (Digest κ)} {good : Digest κ → Prop}

theorem decodeAt_of_query (hyp : DescentHyp r Lc hf good) {a : Nat} {s : Sep} {ys : List (Digest κ)}
    {d : Digest κ} (hd : hf a s ys = some d) (hgd : good d) :
    r.decodeAt Lc a s ys.length (some d) = ys.map some := by
  have hmem := hyp.fresh a s ys d hd hgd
  have hex : ∃ cs : List (Digest κ), cs.length = ys.length ∧ (r.bytes a s cs, d) ∈ Lc := ⟨ys, rfl, hmem⟩
  unfold RomConfig.decodeAt
  simp only [hex, ↓reduceDIte]
  have hs := Classical.choose_spec hex
  rw [r.bytes_inj hs.1 (hyp.nocoll _ hs.2 _ hmem rfl)]

theorem verifyBlocksM_open (hyp : DescentHyp r Lc hf good) (a : Nat) (sep : Nat → Nat → Sep) :
    ∀ (Bs : List (List (Option (Digest κ)))) (i : Nat) (s : List (Digest κ)) (o : List (Option (Digest κ)))
      (rest : List (Digest κ)) (U V : List (Option (Digest κ))) (Zs : List (List (Bool × Option (Digest κ)))),
      verifyBlocksM (m := Option) (hf a) sep i Bs s = some (some (o, rest)) →
      List.Forall₂ Knows o U → Good good U →
      Zs.map (List.map Prod.fst) = Bs.map (List.map Option.isSome) →
      Zs.map (List.map Prod.snd) = r.extractPieces Lc a sep i (Bs.map List.length) (U ++ V) →
      s.map some = (Zs.map emit).flatten ++ rest.map some
  | [], _, s, o, rest, _, _, Zs, h, _, _, h1, _ => by
    simp only [verifyBlocksM, opt_pure_eq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp only [List.map_nil, List.map_eq_nil_iff] at h1
    subst h1; rfl
  | b :: bs, i, s, o, rest, U, V, Zs, h, hk, hg, h1, h2 => by
    match Zs, h1, h2 with
    | z :: Zs, h1, h2 =>
    simp only [List.map_cons, List.cons.injEq] at h1
    simp only [List.map_cons, RomConfig.extractPieces, List.cons.injEq] at h2
    obtain ⟨hz1, hZ1⟩ := h1
    obtain ⟨hz2, hZ2⟩ := h2
    have hany := any_fst_eq hz1
    simp only [verifyBlocksM] at h
    split_ifs at h with hb
    · split at h
      · cases h
      · rename_i pr hfill
        obtain ⟨ys, s'⟩ := pr
        simp only [opt_bind_eq_some, opt_pure_eq, Option.map_eq_some_iff] at h
        obtain ⟨d, hd, t, ht, ⟨o', r'⟩, rfl, e⟩ := h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        cases hk with
        | cons hu hk' =>
        rename_i u U'
        have hu' : u = some d := hu d rfl
        have hgd : good d := hg u List.mem_cons_self d hu'
        have hlen : ys.length = b.length := fill_length hfill
        have hdec := decodeAt_of_query hyp hd hgd
        rw [hlen] at hdec
        rw [List.cons_append, List.headD_cons, hu', hdec] at hz2
        obtain ⟨t₁, rfl, htm⟩ := fill_emit hfill z hz1 hz2
        have ih := verifyBlocksM_open hyp a sep bs (i + 1) s' o' r' U' V Zs ht hk'
          (fun u hu => hg u (List.mem_cons_of_mem _ hu)) hZ1 (by simpa using hZ2)
        rw [List.map_append, ih, List.map_cons, List.flatten_cons, emit, hany]
        simp only [hb, ↓reduceIte, htm, List.append_assoc]
    · simp only [opt_bind_eq_some, opt_pure_eq, Option.map_eq_some_iff] at h
      obtain ⟨_, ht, ⟨o', r'⟩, rfl, e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      cases hk with
      | cons hu hk' =>
      rename_i u U'
      have ih := verifyBlocksM_open hyp a sep bs (i + 1) s o' r' U' V Zs ht hk'
        (fun u hu => hg u (List.mem_cons_of_mem _ hu)) hZ1 (by simpa using hZ2)
      rw [ih, List.map_cons, List.flatten_cons, emit, hany]
      simp [hb]

theorem stepVerifyM_open (hyp : DescentHyp r Lc hf good) (j a : Nat) (b : Bool) (ha : 0 < a)
    {p : List (Option (Digest κ))} {s : List (Digest κ)} {p' E : List (Option (Digest κ))}
    (h : stepVerifyM (m := Option) a (hf a) (r.sp n j) b p s = some (some p'))
    (hk : List.Forall₂ Knows p' E) (hg : Good good E) :
    s.map some = ((split a b ((p.map Option.isSome).zip (r.stepExtract n Lc j a b p.length E))).1.map
        emit).flatten ∧
      p'.map Option.isSome =
        (split a b ((p.map Option.isSome).zip (r.stepExtract n Lc j a b p.length E))).1.map
          (fun B => B.any (·.1)) ++
        (split a b ((p.map Option.isSome).zip (r.stepExtract n Lc j a b p.length E))).2.map Prod.fst := by
  have hEl := (stepVerifyM_extract hyp j a b ha h hk hg).1
  have hElen := hEl.length_eq
  set El := r.stepExtract n Lc j a b p.length E with hElDef
  simp only [stepVerifyM, opt_bind_eq_some, opt_pure_eq] at h
  obtain ⟨o, hv, ho⟩ := h
  cases o with
  | none => simp at ho
  | some o =>
  obtain ⟨out, rest⟩ := o
  simp only [Option.bind_some] at ho
  split_ifs at ho with hr
  cases ho
  subst hr
  have hlo := verifyBlocksM_length _ _ _ _ _ _ _ hv
  have hk1 := List.forall₂_take out.length hk
  simp only [List.take_left'] at hk1
  set Xs := r.extractPieces Lc a (r.sp n j) 0 (blockSizes a b p.length) E with hXs
  have hEl' : El = Xs.flatten ++ E.drop (blockSizes a b p.length).length := by
    rw [hElDef, RomConfig.stepExtract, extractBlocks_eq]
  have hsplitE : split a b El = (Xs, E.drop (blockSizes a b p.length).length) :=
    split_of_pieces ha b hEl' (by rw [extractPieces_length, ← hElen])
  have hlz : (p.map Option.isSome).length = El.length := by rw [List.length_map, hElen]
  obtain ⟨hf1, hf2⟩ := split_zip_fst a b hlz
  have hs2 := split_zip_snd a b hlz
  rw [hsplitE] at hs2
  rw [split_map] at hf1 hf2
  simp only at hf1 hf2
  have hBs : (split a b p).1.map List.length = blockSizes a b p.length := (blockSizes_eq a b p).symm
  have hsib := verifyBlocksM_open hyp a (r.sp n j) _ 0 s out [] (E.take out.length) (E.drop out.length) _
    hv hk1 (fun u hu => hg u (List.mem_of_mem_take hu)) hf1 (by rw [hs2, hBs, List.take_append_drop])
  refine ⟨by simpa using hsib, ?_⟩
  rw [List.map_append, verifyBlocksM_isSome _ _ _ _ _ _ _ hv, hf2]
  congr 1
  have hW : ∀ W : List (List (Bool × Option (Digest κ))),
      W.map (fun B => B.any (·.1)) = (W.map (List.map Prod.fst)).map (fun c => c.any id) := by
    intro W; simp [List.any_map, Function.comp_def]
  rw [hW, hf1]
  simp [List.any_map, Function.comp_def]

theorem verifyUpM_open (hyp : DescentHyp r Lc hf good)
    (hc : ∀ e ∈ Lc, ∀ c ∈ r.children r.maxArity e.1, good c) :
    ∀ (sh : List (Nat × Nat × Bool)) (p : List (Option (Digest κ))) (ss : List (List (Digest κ)))
      (t U : List (Option (Digest κ))), (∀ e ∈ sh, 0 < e.2.1 ∧ e.2.1 ≤ r.maxArity) →
      verifyUpM (m := Option) id hf (r.sp n) sh p ss = some (some t) →
      List.Forall₂ Knows t U → Good good U →
      ss.map (List.map some) = trapdoorOpen sh (p.map Option.isSome) (r.extractLayers n Lc sh p.length U)
  | [], p, [], t, U, _, _, _, _ => rfl
  | [], p, _ :: _, t, U, _, h, _, _ => by simp [verifyUpM, pure] at h
  | _ :: _, p, [], t, U, _, h, _, _ => by simp [verifyUpM, pure] at h
  | (j, a, b) :: rest, p, s :: ss, t, U, hsh, h, hk, hg => by
    simp only [verifyUpM, opt_bind_eq_some] at h
    obtain ⟨o, hs, h⟩ := h
    cases o with
    | none => simp [pure] at h
    | some p' =>
    simp only at h
    have hrest : ∀ e ∈ rest, 0 < e.2.1 ∧ e.2.1 ≤ r.maxArity := fun e he => hsh e (List.mem_cons_of_mem _ he)
    obtain ⟨ihk, _⟩ := verifyUpM_extract hyp hc rest p' ss t U hrest h hk hg
    have ih := verifyUpM_open hyp hc rest p' ss t U hrest h hk hg
    obtain ⟨ha, _⟩ := hsh _ List.mem_cons_self
    have hl := stepVerifyM_length _ _ _ _ hs
    obtain ⟨hsib, hfl⟩ := stepVerifyM_open hyp j a b ha hs ihk
      (extractUp_good hc rest _ U (fun e he => (hrest e he).2) hg)
    rw [hl] at hsib hfl ih
    rw [hfl] at ih
    simp only [List.map_cons, RomConfig.extractLayers, trapdoorOpen]
    exact congrArg₂ List.cons hsib ih

end Opening

theorem lookup_zip_isSome {α : Type} (i : Nat) : ∀ (qs : List Nat) (vs : List α), vs.length = qs.length →
    ((qs.zip vs).lookup i).isSome = qs.contains i
  | [], [], _ => rfl
  | q :: qs, v :: vs, hl => by
    have ih := lookup_zip_isSome i qs vs (by simpa using hl)
    by_cases hiq : i = q
    · subst hiq; simp
    · have : (i == q) = false := by simpa using hiq
      simp only [List.zip_cons_cons, List.lookup_cons, this, List.contains_cons]
      simpa [hiq, Ne.symm hiq] using ih

/-- **Consistency with the extracted tree** (book, Claim "consistency with the
extracted tree"), proof part: if the commitment-time log `L` has no collision
and every query of an accepting canonical verification of a nonempty batch is
already in `L`, the accepted proof is the canonical opening (`openProof`'s
coset rule) of the extracted trapdoor `r.extractLayers`, whose bottom layer is
the extracted message (`RomConfig.extract`) and whose internal items are the
log's answers. In particular every item of the canonical opening is known
(`some`). -/
theorem extract_opening (r : RomConfig κ) (n : Nat) (L : QueryLog (byteOracle κ))
    (hL : ¬ QueryLog.hasCollision L) {cap : List (Digest κ)} {qs : List Nat} {vs : List (Digest κ)}
    {pf : List (List (Digest κ))} (hq : qs ≠ [])
    (h : AdaptiveComp.evalLog L (romVerify r n cap qs vs pf) = some true) :
    pf.map (List.map some) = trapdoorOpen (r.shape (r.carry n)) ((List.range n).map fun i => qs.contains i)
      (r.extractLayers n L (r.shape (r.carry n)) n (cap.map some)) := by
  rw [evalLog_romVerify] at h
  have hyp : DescentHyp r L (fun a s cs => L.lookup (r.bytes a s cs)) (fun _ => True) := by
    refine ⟨fun a s cs d hd _ => lookup_mem hd, ?_⟩
    intro e₁ h₁ e₂ h₂ he
    by_contra hne
    exact hL ⟨e₁, h₁, e₂, h₂, hne, he⟩
  unfold romCheckM at h
  split_ifs at h with h1 h2
  · simp only [List.isEmpty_iff] at h1
    exact absurd h1 hq
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨⟨⟨hv, _⟩, _⟩, _⟩, hvl⟩ := h2
    rw [opt_bind_eq_some] at h
    obtain ⟨o, hvu, hm⟩ := h
    cases o with
    | none => simp [pure] at hm
    | some top =>
    simp only [opt_pure_eq] at hm
    obtain ⟨hsh, _⟩ := valid_facts r n hv
    have hl0 : (initial n qs vs).length = n := by simp [initial]
    have hfl : (initial n qs vs).map Option.isSome = (List.range n).map fun i => qs.contains i := by
      simp only [initial, List.map_map]
      apply List.map_congr_left
      intro i _
      exact lookup_zip_isSome i qs vs hvl
    have := verifyUpM_open hyp (fun _ _ _ _ => trivial) _ _ _ _ _ hsh hvu (capMatches_knows hm)
      (fun _ _ _ _ => trivial)
    rw [hl0, hfl] at this
    exact this
  · simp [pure] at h

/-! ### The proof is not `openProof` of the extracted message under every consistent oracle

A counterexample: depth 2, arities `[2, 2]`, `n = 4`, one cap entry, `κ = 2`.
The adversary queries the bottom-left vertex (`x₁ ↦ D₁`) and the top vertex
with children `D₁` and a digest `y` nobody queried a preimage of
(`x₂ ↦ c`), and opens position `0` with proof `[[m₁], [y]]`. Every query of
the verification is in the log and the log has no collision, but the right
subtree is not in the log, so `openProof` recomputes its digest from filler
symbols with the oracle, which for an oracle agreeing with the log need not be
`y` (here it never is). The canonical opening of the extracted trapdoor
(`extract_opening`) reads `y` from the trapdoor instead. -/
namespace Counterexample

def dg (a b : Bool) : Digest 2 := ⟨[a, b], rfl⟩

def encEx (d : Digest 2) : List UInt8 := d.toList.map fun x => if x then (1 : UInt8) else 0

def rEx : RomConfig 2 where
  pid := Vector.replicate 32 0
  sid := Vector.replicate 32 0
  arities := [2, 2]
  capWidth := 1
  carry := fun _ => [false, false]
  enc := encEx
  width := 2
  enc_length := fun d => by simp [encEx]
  enc_injective := by
    intro d e h
    apply List.Vector.eq
    refine (List.map_injective_iff.mpr ?_) h
    intro x y hxy
    cases x <;> cases y <;> first | rfl | exact absurd hxy (by decide)

def m₀ : Digest 2 := dg false false
def D₁ : Digest 2 := dg false true
def cEx : Digest 2 := dg true false
def yEx : Digest 2 := dg true true

def x₁ : List UInt8 := rEx.bytes 2 ⟨rEx.pid, rEx.sid, 4, 1, 0, 2⟩ [m₀, m₀]
def x₂ : List UInt8 := rEx.bytes 2 ⟨rEx.pid, rEx.sid, 4, 0, 0, 2⟩ [D₁, yEx]

def LEx : QueryLog (byteOracle 2) := [(x₂, cEx), (x₁, D₁)]

def pfEx : List (List (Digest 2)) := [[m₀], [yEx]]

theorem accepts : AdaptiveComp.evalLog LEx (romVerify rEx 4 [cEx] [0] [m₀] pfEx) = some true := by
  decide +kernel

theorem noColl : ¬ QueryLog.hasCollision LEx := by
  rintro ⟨e₁, h₁, e₂, h₂, hne, heq⟩
  simp only [LEx, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact hne rfl
  · exact absurd heq (show cEx ≠ D₁ by decide)
  · exact absurd heq (show D₁ ≠ cEx by decide)
  · exact hne rfl

/-- An oracle agreeing with the log that never answers `y`. -/
def HEx : List UInt8 → Digest 2 := fun x => if x = x₂ then cEx else D₁

theorem agrees : AdaptiveComp.Agrees HEx LEx := by
  intro x y h
  have hm := lookup_mem h
  simp only [LEx, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h' | h' <;> cases h'
  · exact ite_eq_left_of_eq_true _ _ (eq_self _)
  · have : x₁ ≠ x₂ := by decide +kernel
    exact ite_eq_right_of_eq_false _ _ (eq_false this)

theorem HEx_ne (x : List UInt8) : HEx x ≠ yEx := by
  unfold HEx; split <;> decide

theorem openProof_shape (a b c d : Digest 2) :
    openProof (rEx.at HEx) [a, b, c, d] [0] = [[b], [HEx (rEx.bytes 2 ⟨rEx.pid, rEx.sid, 4, 1, 1, 2⟩ [c, d])]] := by
  simp [openProof, openUp, stepOpen, openBlocks, split, chunks_eq, marks, emit, Config.plan,
    RomConfig.at, rEx, Config.depth, Config.sep, romLevel, RomConfig.bytes, List.range_succ]

/-- **The accepted proof need not be `openProof` of the extracted message**,
for any oracle agreeing with the log: the hypotheses of the book's claim hold
(no collision, nonempty batch, every verification query in the log), yet for
an oracle agreeing with the log the proof differs from `openProof` of every
message of the right length, the extracted one included. -/
theorem opening_ne_openProof :
    ∃ (r : RomConfig 2) (n : Nat) (L : QueryLog (byteOracle 2)) (cap : List (Digest 2)) (qs : List Nat)
      (vs : List (Digest 2)) (pf : List (List (Digest 2))) (H : List UInt8 → Digest 2),
      ¬ QueryLog.hasCollision L ∧ qs ≠ [] ∧
      AdaptiveComp.evalLog L (romVerify r n cap qs vs pf) = some true ∧ AdaptiveComp.Agrees H L ∧
      ∀ msg : Vector (Digest 2) n, pf ≠ openProof (r.at H) msg.toList qs := by
  refine ⟨rEx, 4, LEx, [cEx], [0], [m₀], pfEx, HEx, noColl, by simp, accepts, agrees, fun msg h => ?_⟩
  obtain ⟨⟨l⟩, hl⟩ := msg
  simp only [List.size_toArray] at hl
  match l, hl with
  | [a, b, c, d], _ =>
    change pfEx = openProof (rEx.at HEx) [a, b, c, d] [0] at h
    rw [openProof_shape] at h
    simp only [pfEx, List.cons.injEq, and_true] at h
    exact HEx_ne _ h.2.symm

end Counterexample

end ArkMc
