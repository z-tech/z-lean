import VectorCommitment.Instances.ArkMc.Deterministic.Completeness

/-! # Binding of the ark-mc construction

`colliding_paths` is the book's collision lemma: two accepted openings of one
commitment that disagree at a common position determine two distinct child
lists that one level hasher maps to the same digest, under one separator of
the configuration. It holds for every shape (any arities, caps, ragged
vertices, promotions) and for queries sets that differ.

Disagreement is tracked as a pair `(some x, some y)` with `x ≠ y` in the zip of
the two runs' partial layers, so no position arithmetic is needed: promotion
keeps the pair, and a hashed block either collides or passes a disagreeing
pair of digests up.
-/
namespace ArkMc

variable {α β : Type}

/-! ## Blocks cover the layer -/

theorem chunks_flatten (a : Nat) (ha : 0 < a) (xs : List β) : (chunks a xs).flatten = xs := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ m ih =>
    rw [chunks_eq]
    split_ifs with hc
    · have hlt : (xs.drop a).length < m := by
        have := List.length_pos_of_ne_nil hc.2
        simp only [List.length_drop]; omega
      rw [List.flatten_cons, ih _ hlt _ rfl, List.take_append_drop]
    · have : xs = [] := by
        by_contra hx; exact hc ⟨ha, hx⟩
      simp [this]

theorem mem_split (a : Nat) (ha : 0 < a) (b : Bool) (xs : List β) (e : β) (he : e ∈ xs) :
    (∃ B ∈ (split a b xs).1, e ∈ B) ∨ e ∈ (split a b xs).2 := by
  unfold split
  cases b
  · left
    have : e ∈ (chunks a xs).flatten := by rw [chunks_flatten a ha]; exact he
    simpa [List.mem_flatten] using this
  · rw [← List.take_append_drop (xs.length / a * a) xs, List.mem_append] at he
    rcases he with he | he
    · left
      have : e ∈ (chunks a (xs.take (xs.length / a * a))).flatten := by
        rw [chunks_flatten a ha]; exact he
      simpa [List.mem_flatten] using this
    · right; exact he

/-! ## Filling and verifying blocks -/

theorem fill_length {b : List (Option α)} {s ys s' : List α} (h : fill b s = some (ys, s')) :
    ys.length = b.length := by
  induction b generalizing s ys s' with
  | nil => simp [fill] at h; simp [← h.1]
  | cons o b ih =>
    cases o with
    | some x =>
      simp only [fill, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, e⟩ := h
      cases e; simp [ih hr]
    | none =>
      cases s with
      | nil => simp [fill] at h
      | cons y s =>
        simp only [fill, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, e⟩ := h
        cases e; simp [ih hr]

/-- Two fillings of one pair of blocks keep a disagreeing pair. -/
theorem fill_zip (B : List (Option α × Option α)) {s₁ s₂ ys₁ ys₂ r₁ r₂ : List α}
    (h₁ : fill (B.map Prod.fst) s₁ = some (ys₁, r₁)) (h₂ : fill (B.map Prod.snd) s₂ = some (ys₂, r₂))
    {x y : α} (hm : (some x, some y) ∈ B) : (x, y) ∈ ys₁.zip ys₂ := by
  induction B generalizing s₁ s₂ ys₁ ys₂ r₁ r₂ with
  | nil => simp at hm
  | cons p B ih =>
    obtain ⟨o₁, o₂⟩ := p
    -- one step of each filling
    have step : ∀ (o : Option α) (b : List (Option α)) (s ys r : List α),
        fill (o :: b) s = some (ys, r) →
        ∃ v ys' s' r', ys = v :: ys' ∧ fill b s' = some (ys', r') ∧ (∀ z, o = some z → v = z) := by
      intro o b s ys r h
      cases o with
      | some z =>
        simp only [fill, Option.map_eq_some_iff] at h
        obtain ⟨t, ht, e⟩ := h
        cases e; exact ⟨z, t.1, s, t.2, rfl, ht, fun _ e => Option.some.inj e⟩
      | none =>
        cases s with
        | nil => simp [fill] at h
        | cons w s =>
          simp only [fill, Option.map_eq_some_iff] at h
          obtain ⟨t, ht, e⟩ := h
          cases e; exact ⟨w, t.1, s, t.2, rfl, ht, fun _ e => by cases e⟩
    obtain ⟨v₁, ys₁', s₁', r₁', rfl, hf₁, hv₁⟩ := step _ _ _ _ _ h₁
    obtain ⟨v₂, ys₂', s₂', r₂', rfl, hf₂, hv₂⟩ := step _ _ _ _ _ h₂
    rw [List.zip_cons_cons, List.mem_cons]
    rcases List.mem_cons.mp hm with e | hm
    · left
      simp only [Prod.mk.injEq] at e
      rw [hv₁ x e.1.symm, hv₂ y e.2.symm]
    · right; exact ih hf₁ hf₂ hm

theorem verifyBlocks_length (L : Level α) (sep : Nat → Nat → Sep) {i : Nat}
    {bs : List (List (Option α))} {s o r : List _} (h : verifyBlocks L sep i bs s = some (o, r)) :
    o.length = bs.length := by
  induction bs generalizing i s o r with
  | nil => simp [verifyBlocks] at h; simp [← h.1]
  | cons b bs ih =>
    simp only [verifyBlocks] at h
    split_ifs at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, t, ht, e⟩ := h
      cases e; simp [ih ht]
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, ht, e⟩ := h
      cases e; simp [ih ht]

/-- A level hasher that maps two distinct real-child lists to one digest under
one separator of this configuration. -/
def Collides (c : Config α) (n : Nat) (L : Level α) : Prop :=
  ∃ (j i : Nat) (cs cs' : List α), cs ≠ cs' ∧ cs.length = cs'.length ∧
    L.hash (c.sep n j i cs.length) cs = L.hash (c.sep n j i cs.length) cs'

/-- A disagreeing pair of known items. -/
def Disagree (p₁ p₂ : List (Option α)) : Prop :=
  ∃ x y, x ≠ y ∧ (some x, some y) ∈ p₁.zip p₂

theorem verifyBlocks_cons {L : Level α} {sep : Nat → Nat → Sep} {i : Nat} {b : List (Option α)}
    {bs : List (List (Option α))} {s : List α} {o : List (Option α)} {r : List α}
    (h : verifyBlocks L sep i (b :: bs) s = some (o, r)) :
    ∃ hd s' t, verifyBlocks L sep (i + 1) bs s' = some t ∧ o = hd :: t.1 ∧
      (b.any Option.isSome = true →
        ∃ ys, fill b s = some (ys, s') ∧ hd = some (L.hash (sep i ys.length) ys)) := by
  simp only [verifyBlocks] at h
  split_ifs at h with hb
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨ys, s'⟩, hf, t, ht, e⟩ := h
    cases e
    exact ⟨_, s', t, ht, rfl, fun _ => ⟨ys, hf, rfl⟩⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, e⟩ := h
    cases e
    exact ⟨none, s, t, ht, rfl, fun h => absurd h hb⟩

theorem any_fst {B : List (Option α × Option α)} {x : α} {w : Option α} (h : (some x, w) ∈ B) :
    (B.map Prod.fst).any Option.isSome = true :=
  List.any_eq_true.mpr ⟨some x, List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩

theorem any_snd {B : List (Option α × Option α)} {y : α} {w : Option α} (h : (w, some y) ∈ B) :
    (B.map Prod.snd).any Option.isSome = true :=
  List.any_eq_true.mpr ⟨some y, List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩

theorem eq_of_mem_zip_self {l : List α} {x y : α} (h : (x, y) ∈ l.zip l) : x = y := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  simp only [List.getElem_zip, Prod.mk.injEq] at e
  rw [← e.1, ← e.2]

theorem Disagree.cons {t₁ t₂ : List (Option α)} (a b : Option α) (h : Disagree t₁ t₂) :
    Disagree (a :: t₁) (b :: t₂) := by
  obtain ⟨u, v, huv, hm⟩ := h
  exact ⟨u, v, huv, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm⟩

theorem verifyBlocks_disagree (c : Config α) (n j : Nat) (L : Level α) {x y : α} (hxy : x ≠ y) :
    ∀ (Bs : List (List (Option α × Option α))) (i : Nat) (s₁ s₂ : List α) {o₁ o₂ r₁ r₂},
      verifyBlocks L (c.sep n j) i (Bs.map (List.map Prod.fst)) s₁ = some (o₁, r₁) →
      verifyBlocks L (c.sep n j) i (Bs.map (List.map Prod.snd)) s₂ = some (o₂, r₂) →
      (∃ B ∈ Bs, (some x, some y) ∈ B) → Collides c n L ∨ Disagree o₁ o₂
  | [], _, _, _, _, _, _, _, _, _, hB => by simp at hB
  | B :: Bs, i, s₁, s₂, o₁, o₂, r₁, r₂, h₁, h₂, hB => by
    rw [List.map_cons] at h₁ h₂
    obtain ⟨hd₁, s₁', t₁, ht₁, rfl, hf₁⟩ := verifyBlocks_cons h₁
    obtain ⟨hd₂, s₂', t₂, ht₂, rfl, hf₂⟩ := verifyBlocks_cons h₂
    obtain ⟨B', hB', hm⟩ := hB
    rcases List.mem_cons.mp hB' with rfl | hB'
    · obtain ⟨ys₁, hfill₁, rfl⟩ := hf₁ (any_fst hm)
      obtain ⟨ys₂, hfill₂, rfl⟩ := hf₂ (any_snd hm)
      have hz := fill_zip B' hfill₁ hfill₂ hm
      have hne : ys₁ ≠ ys₂ := by
        rintro rfl; exact hxy (eq_of_mem_zip_self hz)
      have hlen : ys₁.length = ys₂.length := by
        rw [fill_length hfill₁, fill_length hfill₂, List.length_map, List.length_map]
      by_cases he : L.hash (c.sep n j i ys₁.length) ys₁ = L.hash (c.sep n j i ys₁.length) ys₂
      · exact Or.inl ⟨j, i, ys₁, ys₂, hne, hlen, he⟩
      · refine Or.inr ⟨_, _, he, ?_⟩
        rw [List.zip_cons_cons, ← hlen]
        exact List.mem_cons_self
    · rcases verifyBlocks_disagree c n j L hxy Bs (i + 1) s₁' s₂' ht₁ ht₂ ⟨B', hB', hm⟩ with h | h
      · exact Or.inl h
      · exact Or.inr (h.cons _ _)

/-- One level: a disagreement below gives a collision at this level or a
disagreement above. -/
theorem stepVerify_disagree (c : Config α) (n j : Nat) (L : Level α) (b : Bool) (ha : 0 < L.arity)
    {p₁ p₂ p₁' p₂' : List (Option α)} {s₁ s₂ : List α} (hlen : p₁.length = p₂.length)
    (h₁ : stepVerify L (c.sep n j) b p₁ s₁ = some p₁')
    (h₂ : stepVerify L (c.sep n j) b p₂ s₂ = some p₂') (hd : Disagree p₁ p₂) :
    p₁'.length = p₂'.length ∧ (Collides c n L ∨ Disagree p₁' p₂') := by
  obtain ⟨x, y, hxy, hm⟩ := hd
  set pz := p₁.zip p₂ with hpz
  have e₁ : p₁ = pz.map Prod.fst := by simp [hpz, List.map_fst_zip, hlen]
  have e₂ : p₂ = pz.map Prod.snd := by simp [hpz, List.map_snd_zip, hlen]
  rw [e₁] at h₁; rw [e₂] at h₂
  simp only [stepVerify, split_map, Option.bind_eq_some_iff] at h₁ h₂
  obtain ⟨⟨o₁, r₁⟩, hv₁, h₁⟩ := h₁
  obtain ⟨⟨o₂, r₂⟩, hv₂, h₂⟩ := h₂
  split_ifs at h₁ h₂
  cases h₁; cases h₂
  have l₁ := verifyBlocks_length L _ hv₁
  have l₂ := verifyBlocks_length L _ hv₂
  simp only [List.length_map] at l₁ l₂
  refine ⟨by simp [l₁, l₂], ?_⟩
  rcases mem_split L.arity ha b pz _ hm with hB | hP
  · rcases verifyBlocks_disagree c n j L hxy _ 0 s₁ s₂ hv₁ hv₂ hB with h | ⟨u, v, huv, hm'⟩
    · exact Or.inl h
    · refine Or.inr ⟨u, v, huv, ?_⟩
      rw [List.zip_append (by rw [l₁, l₂])]
      exact List.mem_append_left _ hm'
  · refine Or.inr ⟨x, y, hxy, ?_⟩
    have hzz : ((split L.arity b pz).2.map Prod.fst).zip ((split L.arity b pz).2.map Prod.snd) =
        (split L.arity b pz).2 := by
      rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    rw [List.zip_append (by rw [l₁, l₂]), hzz, List.mem_append]
    exact Or.inr hP

/-- All levels. -/
theorem verifyUp_disagree (c : Config α) (n : Nat) :
    ∀ (plan : List (Nat × Level α × Bool)), (∀ e ∈ plan, 0 < e.2.1.arity) →
      ∀ {p₁ p₂ t₁ t₂ : List (Option α)} {ss₁ ss₂ : List (List α)}, p₁.length = p₂.length →
      verifyUp c n plan p₁ ss₁ = some t₁ → verifyUp c n plan p₂ ss₂ = some t₂ →
      Disagree p₁ p₂ → (∃ e ∈ plan, Collides c n e.2.1) ∨ (t₁.length = t₂.length ∧ Disagree t₁ t₂)
  | [], _, p₁, p₂, t₁, t₂, ss₁, ss₂, hlen, h₁, h₂, hd => by
    cases ss₁ <;> cases ss₂ <;> simp [verifyUp] at h₁ h₂
    subst h₁; subst h₂
    exact Or.inr ⟨hlen, hd⟩
  | (j, L, b) :: rest, ha, p₁, p₂, t₁, t₂, ss₁, ss₂, hlen, h₁, h₂, hd => by
    cases ss₁ with
    | nil => simp [verifyUp] at h₁
    | cons s₁ ss₁ =>
    cases ss₂ with
    | nil => simp [verifyUp] at h₂
    | cons s₂ ss₂ =>
    simp only [verifyUp, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨p₁', hs₁, h₁⟩ := h₁
    obtain ⟨p₂', hs₂, h₂⟩ := h₂
    obtain ⟨hlen', hstep⟩ := stepVerify_disagree c n j L b (ha _ List.mem_cons_self) hlen hs₁ hs₂ hd
    rcases hstep with hc | hd'
    · exact Or.inl ⟨_, List.mem_cons_self, hc⟩
    · rcases verifyUp_disagree c n rest (fun e he => ha e (List.mem_cons_of_mem _ he)) hlen' h₁ h₂ hd'
        with ⟨e, he, hc⟩ | h
      · exact Or.inl ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · exact Or.inr h

/-! ## The collision lemma -/

theorem lookup_of_mem_zip [BEq Nat] [LawfulBEq Nat] {qs : List Nat} {vs : List α} {i : Nat} {x : α}
    (hnd : qs.Nodup) (h : (i, x) ∈ qs.zip vs) : (qs.zip vs).lookup i = some x := by
  induction qs generalizing vs with
  | nil => simp at h
  | cons q qs ih =>
    cases vs with
    | nil => simp at h
    | cons v vs =>
      rw [List.zip_cons_cons, List.mem_cons] at h
      rw [List.zip_cons_cons, List.lookup_cons]
      rcases h with e | h
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp
      · have hiq : i ≠ q := by
          rintro rfl
          exact (List.nodup_cons.mp hnd).1 (List.of_mem_zip h).1
        have : (i == q) = false := by simpa using hiq
        simp only [this]
        exact ih (List.nodup_cons.mp hnd).2 h

theorem initial_disagree {n : Nat} {qs₁ qs₂ : List Nat} {vs₁ vs₂ : List α}
    (hs₁ : qs₁.Pairwise (· < ·)) (hs₂ : qs₂.Pairwise (· < ·)) (hr : ∀ q ∈ qs₁, q < n)
    {i : Nat} {x y : α} (hx : (i, x) ∈ qs₁.zip vs₁) (hy : (i, y) ∈ qs₂.zip vs₂) (hxy : x ≠ y) :
    Disagree (initial n qs₁ vs₁) (initial n qs₂ vs₂) := by
  refine ⟨x, y, hxy, ?_⟩
  have hi : i < n := hr i (List.of_mem_zip hx).1
  rw [initial, initial, List.zip_map', List.mem_map]
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [lookup_of_mem_zip (hs₁.imp fun h => Nat.ne_of_lt h).nodup hx,
    lookup_of_mem_zip (hs₂.imp fun h => Nat.ne_of_lt h).nodup hy]

theorem mem_plan {c : Config α} {carry : List Bool} {e : Nat × Level α × Bool} (h : e ∈ c.plan carry) :
    e.2.1 ∈ c.levels := by
  rw [Config.plan, List.mem_reverse] at h
  exact (List.of_mem_zip (List.of_mem_zip h).2).1

theorem not_disagree_of_capMatches [DecidableEq α] {t₁ t₂ : List (Option α)} {cap : List α}
    (h₁ : capMatches t₁ cap = true) (h₂ : capMatches t₂ cap = true) : ¬ Disagree t₁ t₂ := by
  rintro ⟨u, v, huv, hm⟩
  simp only [capMatches, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h₁ h₂
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hm
  simp only [List.getElem_zip, Prod.mk.injEq, List.length_zip] at e hk
  have hk₁ : k < t₁.length := by omega
  have hk₂ : k < t₂.length := by omega
  have hc : k < cap.length := by omega
  have a₁ := h₁.2 (t₁[k], cap[k]) (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩)
  have a₂ := h₂.2 (t₂[k], cap[k]) (List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩)
  rw [e.1] at a₁; rw [e.2] at a₂
  simp only [Option.all_some, beq_iff_eq] at a₁ a₂
  exact huv (a₁.trans a₂.symm)

/-- **Colliding paths** (book, Lemma "colliding paths", direct construction).
Two accepted openings of one commitment `(cap, n)` that claim different values
at a common position determine a collision of one of the configuration's
level hashers, under one of its separators for this `n`. -/
theorem colliding_paths [DecidableEq α] (c : Config α) (cap : List α) (n : Nat)
    {qs₁ qs₂ : List Nat} {vs₁ vs₂ : List α} {pf₁ pf₂ : List (List α)}
    (h₁ : verify c cap n qs₁ vs₁ pf₁ = true) (h₂ : verify c cap n qs₂ vs₂ pf₂ = true)
    {i : Nat} {x y : α} (hx : (i, x) ∈ qs₁.zip vs₁) (hy : (i, y) ∈ qs₂.zip vs₂) (hxy : x ≠ y) :
    ∃ L ∈ c.levels, Collides c n L := by
  simp only [verify, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h₁ h₂
  obtain ⟨⟨⟨⟨⟨hv, _⟩, hs₁⟩, hr₁⟩, _⟩, hm₁⟩ := h₁
  obtain ⟨⟨⟨⟨⟨_, _⟩, hs₂⟩, _⟩, _⟩, hm₂⟩ := h₂
  have ha : ∀ e ∈ c.plan (c.carry n), 0 < e.2.1.arity := by
    intro e he
    simp only [Config.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
    exact hv.1.2 _ (mem_plan he)
  split at hm₁ <;> rename_i t₁ ht₁
  · split at hm₂ <;> rename_i t₂ ht₂
    · rcases verifyUp_disagree c n _ ha (by simp [initial]) ht₁ ht₂
          (initial_disagree hs₁ hs₂ hr₁ hx hy hxy) with ⟨e, he, hc⟩ | ⟨_, hd⟩
      · exact ⟨e.2.1, mem_plan he, hc⟩
      · exact absurd hd (not_disagree_of_capMatches hm₁ hm₂)
    · simp at hm₂
  · simp at hm₁

/-- With collision-free level hashers, no two accepted openings of one
commitment disagree. (A real hash function is not collision-free; the
quantitative statement is `colliding_paths`, which turns any break into an
explicit collision.) -/
theorem no_conflict [DecidableEq α] (c : Config α) (cap : List α) (n : Nat)
    (hcf : ∀ L ∈ c.levels, ¬ Collides c n L)
    {qs₁ qs₂ : List Nat} {vs₁ vs₂ : List α} {pf₁ pf₂ : List (List α)}
    (h₁ : verify c cap n qs₁ vs₁ pf₁ = true) (h₂ : verify c cap n qs₂ vs₂ pf₂ = true)
    {i : Nat} {x y : α} (hx : (i, x) ∈ qs₁.zip vs₁) (hy : (i, y) ∈ qs₂.zip vs₂) : x = y := by
  by_contra hxy
  obtain ⟨L, hL, hc⟩ := colliding_paths c cap n h₁ h₂ hx hy hxy
  exact hcf L hL hc

end ArkMc
