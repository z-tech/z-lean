import VectorCommitment.Instances.ArkMc.RomVerify

/-! # Binding in the random-oracle model

`binding_rom_canonical`: the canonical verifier (`romVerifier`) is position
binding with error `q(q-1)/2^(κ+1)` against experiments of at most `q`
distinct oracle inputs. A win leaves a final lazy-oracle log that answers every
query of both verifications (`evalLog_of_run`); the colliding-paths argument,
run on the log-answered verification (`verifyUpO_disagree`), gives two distinct
child lists under one separator whose bytes are both logged with one answer,
i.e. a collision of the log; `coupling_trace_le_collisionBound` bounds that.

`Security.binding_rom` quantifies over every faithful verifier; the
canonical restatement is the one proved here (see `binding_rom_canonical`'s
docstring).
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {α β : Type} {κ : Nat}

/-! ## Colliding paths for a partial hash -/

/-- A partial hash maps two distinct child lists of one length to one value
under one separator. -/
def PCollides (h : Sep → List α → Option α) : Prop :=
  ∃ (s : Sep) (cs cs' : List α) (d : α), cs ≠ cs' ∧ cs.length = cs'.length ∧
    h s cs = some d ∧ h s cs' = some d

section Partial

variable (h : Sep → List α → Option α) (sep : Nat → Nat → Sep)

theorem verifyBlocksO_cons {i : Nat} {b : List (Option α)} {bs : List (List (Option α))}
    {s : List α} {o : List (Option α)} {r : List α}
    (hv : verifyBlocksM (m := Option) h sep i (b :: bs) s = some (some (o, r))) :
    ∃ hd s' t, verifyBlocksM (m := Option) h sep (i + 1) bs s' = some (some t) ∧ o = hd :: t.1 ∧
      (b.any Option.isSome = true →
        ∃ ys d, fill b s = some (ys, s') ∧ h (sep i ys.length) ys = some d ∧ hd = some d) := by
  simp only [verifyBlocksM] at hv
  split_ifs at hv with hb
  · split at hv
    · cases hv
    · rename_i rr hf
      change (h (sep i rr.1.length) rr.1).bind (fun d =>
        (verifyBlocksM (m := Option) h sep (i + 1) bs rr.2).bind fun t =>
          some (t.map fun t => (some d :: t.1, t.2))) = _ at hv
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Option.map_eq_some_iff] at hv
      obtain ⟨d, hd, t', ht', t, rfl, e⟩ := hv
      cases e
      exact ⟨some d, rr.2, t, ht', rfl, fun _ => ⟨rr.1, d, hf, hd, rfl⟩⟩
  · change (verifyBlocksM (m := Option) h sep (i + 1) bs s).bind (fun t =>
        some (t.map fun t => (none :: t.1, t.2))) = _ at hv
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Option.map_eq_some_iff] at hv
    obtain ⟨t', ht', t, rfl, e⟩ := hv
    cases e
    exact ⟨none, s, t, ht', rfl, fun hh => absurd hh hb⟩

theorem verifyBlocksO_length : ∀ {i : Nat} {bs : List (List (Option α))} {s : List α}
    {o : List (Option α)} {r : List α},
    verifyBlocksM (m := Option) h sep i bs s = some (some (o, r)) → o.length = bs.length
  | i, [], s, o, r, hv => by
    simp only [verifyBlocksM] at hv
    cases hv; rfl
  | i, b :: bs, s, o, r, hv => by
    obtain ⟨hd, s', t, ht, rfl, _⟩ := verifyBlocksO_cons h sep hv
    simp [verifyBlocksO_length ht]

theorem verifyBlocksO_disagree {x y : α} (hxy : x ≠ y) :
    ∀ (Bs : List (List (Option α × Option α))) (i : Nat) (s₁ s₂ : List α) {o₁ o₂ r₁ r₂},
      verifyBlocksM (m := Option) h sep i (Bs.map (List.map Prod.fst)) s₁ = some (some (o₁, r₁)) →
      verifyBlocksM (m := Option) h sep i (Bs.map (List.map Prod.snd)) s₂ = some (some (o₂, r₂)) →
      (∃ B ∈ Bs, (some x, some y) ∈ B) → PCollides h ∨ Disagree o₁ o₂
  | [], _, _, _, _, _, _, _, _, _, hB => by simp at hB
  | B :: Bs, i, s₁, s₂, o₁, o₂, r₁, r₂, h₁, h₂, hB => by
    rw [List.map_cons] at h₁ h₂
    obtain ⟨hd₁, s₁', t₁, ht₁, rfl, hf₁⟩ := verifyBlocksO_cons h sep h₁
    obtain ⟨hd₂, s₂', t₂, ht₂, rfl, hf₂⟩ := verifyBlocksO_cons h sep h₂
    obtain ⟨B', hB', hm⟩ := hB
    rcases List.mem_cons.mp hB' with rfl | hB'
    · obtain ⟨ys₁, d₁, hfill₁, hh₁, rfl⟩ := hf₁ (any_fst hm)
      obtain ⟨ys₂, d₂, hfill₂, hh₂, rfl⟩ := hf₂ (any_snd hm)
      have hz := fill_zip B' hfill₁ hfill₂ hm
      have hne : ys₁ ≠ ys₂ := by
        rintro rfl; exact hxy (eq_of_mem_zip_self hz)
      have hlen : ys₁.length = ys₂.length := by
        rw [fill_length hfill₁, fill_length hfill₂, List.length_map, List.length_map]
      by_cases he : d₁ = d₂
      · subst he
        exact Or.inl ⟨sep i ys₁.length, ys₁, ys₂, d₁, hne, hlen, hh₁, hlen ▸ hh₂⟩
      · refine Or.inr ⟨_, _, he, ?_⟩
        rw [List.zip_cons_cons]
        exact List.mem_cons_self
    · rcases verifyBlocksO_disagree hxy Bs (i + 1) s₁' s₂' ht₁ ht₂ ⟨B', hB', hm⟩ with hc | hc
      · exact Or.inl hc
      · exact Or.inr (hc.cons _ _)

theorem stepVerifyO_eq {a : Nat} {carry : Bool} {p : List (Option α)} {s : List α}
    {p' : List (Option α)} (hv : stepVerifyM (m := Option) a h sep carry p s = some (some p')) :
    ∃ o, verifyBlocksM (m := Option) h sep 0 (split a carry p).1 s = some (some (o, [])) ∧
      p' = o ++ (split a carry p).2 := by
  change (verifyBlocksM (m := Option) h sep 0 (split a carry p).1 s).bind (fun o =>
    some (o.bind fun r => if r.2 = [] then some (r.1 ++ (split a carry p).2) else none)) = _ at hv
  cases ho : verifyBlocksM (m := Option) h sep 0 (split a carry p).1 s with
  | none => rw [ho] at hv; cases hv
  | some o =>
    rw [ho] at hv
    cases o with
    | none => cases hv
    | some rr =>
      obtain ⟨o, r⟩ := rr
      change some (if r = [] then some (o ++ (split a carry p).2) else none) = some (some p') at hv
      split_ifs at hv with hr
      · cases hv
        subst hr
        exact ⟨o, rfl, rfl⟩
      · cases hv

theorem stepVerifyO_disagree {a : Nat} (carry : Bool) (ha : 0 < a)
    {p₁ p₂ p₁' p₂' : List (Option α)} {s₁ s₂ : List α} (hlen : p₁.length = p₂.length)
    (h₁ : stepVerifyM (m := Option) a h sep carry p₁ s₁ = some (some p₁'))
    (h₂ : stepVerifyM (m := Option) a h sep carry p₂ s₂ = some (some p₂')) (hd : Disagree p₁ p₂) :
    p₁'.length = p₂'.length ∧ (PCollides h ∨ Disagree p₁' p₂') := by
  obtain ⟨x, y, hxy, hm⟩ := hd
  set pz := p₁.zip p₂ with hpz
  have e₁ : p₁ = pz.map Prod.fst := by simp [hpz, List.map_fst_zip, hlen]
  have e₂ : p₂ = pz.map Prod.snd := by simp [hpz, List.map_snd_zip, hlen]
  rw [e₁] at h₁; rw [e₂] at h₂
  obtain ⟨o₁, hv₁, rfl⟩ := stepVerifyO_eq h sep h₁
  obtain ⟨o₂, hv₂, rfl⟩ := stepVerifyO_eq h sep h₂
  rw [split_map] at hv₁ hv₂ ⊢
  rw [split_map]
  have l₁ := verifyBlocksO_length h sep hv₁
  have l₂ := verifyBlocksO_length h sep hv₂
  simp only [List.length_map] at l₁ l₂
  refine ⟨by simp [l₁, l₂], ?_⟩
  rcases mem_split a ha carry pz _ hm with hB | hP
  · rcases verifyBlocksO_disagree h sep hxy _ 0 s₁ s₂ hv₁ hv₂ hB with hc | ⟨u, v, huv, hm'⟩
    · exact Or.inl hc
    · refine Or.inr ⟨u, v, huv, ?_⟩
      rw [List.zip_append (by rw [l₁, l₂])]
      exact List.mem_append_left _ hm'
  · refine Or.inr ⟨x, y, hxy, ?_⟩
    have hzz : ((split a carry pz).2.map Prod.fst).zip ((split a carry pz).2.map Prod.snd) =
        (split a carry pz).2 := by
      rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
    rw [List.zip_append (by rw [l₁, l₂]), hzz, List.mem_append]
    exact Or.inr hP

end Partial

theorem verifyUpO_disagree (arity : β → Nat) (hash : β → Sep → List α → Option α)
    (sp : Nat → Nat → Nat → Sep) :
    ∀ (plan : List (Nat × β × Bool)), (∀ e ∈ plan, 0 < arity e.2.1) →
      ∀ {p₁ p₂ t₁ t₂ : List (Option α)} {ss₁ ss₂ : List (List α)}, p₁.length = p₂.length →
      verifyUpM (m := Option) arity hash sp plan p₁ ss₁ = some (some t₁) →
      verifyUpM (m := Option) arity hash sp plan p₂ ss₂ = some (some t₂) →
      Disagree p₁ p₂ → (∃ e ∈ plan, PCollides (hash e.2.1)) ∨ Disagree t₁ t₂
  | [], _, p₁, p₂, t₁, t₂, [], [], hlen, h₁, h₂, hd => by
    simp only [verifyUpM] at h₁ h₂; cases h₁; cases h₂; exact Or.inr hd
  | [], _, _, _, _, _, _ :: _, _, _, h₁, _, _ => by simp only [verifyUpM] at h₁; cases h₁
  | [], _, _, _, _, _, [], _ :: _, _, _, h₂, _ => by simp only [verifyUpM] at h₂; cases h₂
  | (j, L, b) :: rest, ha, p₁, p₂, t₁, t₂, ss₁, ss₂, hlen, h₁, h₂, hd => by
    cases ss₁ with
    | nil => simp only [verifyUpM] at h₁; cases h₁
    | cons s₁ ss₁ =>
    cases ss₂ with
    | nil => simp only [verifyUpM] at h₂; cases h₂
    | cons s₂ ss₂ =>
    simp only [verifyUpM] at h₁ h₂
    change (stepVerifyM (m := Option) (arity L) (hash L) (sp j) b p₁ s₁).bind (fun o =>
      match o with
      | none => some none
      | some p' => verifyUpM (m := Option) arity hash sp rest p' ss₁) = _ at h₁
    change (stepVerifyM (m := Option) (arity L) (hash L) (sp j) b p₂ s₂).bind (fun o =>
      match o with
      | none => some none
      | some p' => verifyUpM (m := Option) arity hash sp rest p' ss₂) = _ at h₂
    simp only [Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨o₁, hs₁, h₁⟩ := h₁
    obtain ⟨o₂, hs₂, h₂⟩ := h₂
    cases o₁ with
    | none => cases h₁
    | some p₁' =>
    cases o₂ with
    | none => cases h₂
    | some p₂' =>
    obtain ⟨hlen', hstep⟩ := stepVerifyO_disagree (hash L) (sp j) b (ha _ List.mem_cons_self)
      hlen hs₁ hs₂ hd
    rcases hstep with hc | hd'
    · exact Or.inl ⟨_, List.mem_cons_self, hc⟩
    · rcases verifyUpO_disagree arity hash sp rest (fun e he => ha e (List.mem_cons_of_mem _ he))
        hlen' h₁ h₂ hd' with ⟨e, he, hc⟩ | hc
      · exact Or.inl ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · exact Or.inr hc

/-! ## From a log-answered acceptance to a log collision -/

instance : DecidableEq (byteOracle κ).Range := inferInstanceAs (DecidableEq (Digest κ))

theorem RomConfig.flatten_inj (r : RomConfig κ) : ∀ {cs ds : List (Digest κ)}, cs.length = ds.length →
    (cs.map r.enc).flatten = (ds.map r.enc).flatten → cs = ds
  | [], [], _, _ => rfl
  | c :: cs, d :: ds, hl, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [r.enc_length, r.enc_length])
    rw [r.enc_injective h1, RomConfig.flatten_inj r (by simpa using hl) h2]

theorem RomConfig.flatten_length (r : RomConfig κ) (cs : List (Digest κ)) :
    (cs.map r.enc).flatten.length = cs.length * r.width := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, r.enc_length, Nat.succ_mul, Nat.add_comm]

/-- Under one separator and arity, the hashed bytes determine the children. -/
theorem RomConfig.bytes_inj (r : RomConfig κ) (a : Nat) (s : Sep) {cs ds : List (Digest κ)}
    (hl : cs.length = ds.length) (h : r.bytes a s cs = r.bytes a s ds) : cs = ds := by
  simp only [RomConfig.bytes, List.append_assoc] at h
  have h := List.append_cancel_left h
  rw [hl] at h
  exact r.flatten_inj hl (List.append_inj h (by rw [r.flatten_length, r.flatten_length, hl])).1

theorem QueryLog.mem_of_lookup {σ : OracleSpec} {L : QueryLog σ} {x : σ.Domain} {y : σ.Range}
    (h : L.lookup x = some y) : (x, y) ∈ L := by
  simp only [QueryLog.lookup, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some he
  have hx := List.find?_some he
  simp only [decide_eq_true_eq] at hx
  rw [← hx]
  exact hm

theorem hasCollision_of_pcollides (r : RomConfig κ) (L : QueryLog (byteOracle κ)) (a : Nat)
    (h : PCollides fun s cs => L.lookup (r.bytes a s cs)) : QueryLog.hasCollision L := by
  obtain ⟨s, cs, cs', d, hne, hl, h₁, h₂⟩ := h
  exact ⟨_, QueryLog.mem_of_lookup h₁, _, QueryLog.mem_of_lookup h₂,
    fun e => hne (r.bytes_inj a s hl e), rfl⟩

theorem RomConfig.arity_pos (r : RomConfig κ) {n : Nat} (hv : r.valid n = true)
    {e : Nat × Nat × Bool} (he : e ∈ r.shape (r.carry n)) : 0 < e.2.1 := by
  have hv' := hv
  simp only [RomConfig.valid, Config.valid, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hv'
  have hm : (e.1, romLevel r.enc r.width (zeroOracle κ) e.2.1, e.2.2) ∈
      (r.at (zeroOracle κ)).plan ((r.at (zeroOracle κ)).carry n) := by
    rw [RomConfig.plan_at]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  exact hv'.1.2 _ (mem_plan hm)

/-- What a log-answered acceptance gives. -/
theorem romCheckO_true {r : RomConfig κ} {n : Nat} {L : QueryLog (byteOracle κ)}
    {cap : List (Digest κ)} {qs : List Nat} {vs : List (Digest κ)} {pf : List (List (Digest κ))}
    (hne : qs ≠ [])
    (h : romCheckM (m := Option) r n (fun a s cs => L.lookup (r.bytes a s cs)) cap qs vs pf = some true) :
    r.valid n = true ∧ qs.Pairwise (· < ·) ∧ (∀ q ∈ qs, q < n) ∧
      ∃ top, verifyUpM (m := Option) id (fun a s cs => L.lookup (r.bytes a s cs)) (r.sp n)
        (r.shape (r.carry n)) (initial n qs vs) pf = some (some top) ∧ capMatches top cap = true := by
  have hqe : qs.isEmpty = false := by cases qs <;> simp_all
  unfold romCheckM at h
  rw [hqe] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨hv, _⟩, hs⟩, hr⟩, _⟩ := hc
    refine ⟨hv, hs, hr, ?_⟩
    change (verifyUpM (m := Option) id (fun a s cs => L.lookup (r.bytes a s cs)) (r.sp n)
      (r.shape (r.carry n)) (initial n qs vs) pf).bind (fun o => some (match o with
        | some top => capMatches top cap
        | none => false)) = _ at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, ho, e⟩ := h
    cases o with
    | none => cases e
    | some top => exact ⟨top, ho, e⟩
  · cases h

/-- **Colliding paths in the log.** Two log-answered acceptances of one
commitment that disagree at a common position give a collision of the log. -/
theorem log_colliding_paths (r : RomConfig κ) (n : Nat) (L : QueryLog (byteOracle κ))
    (cap : List (Digest κ)) {qs₁ qs₂ : List Nat} {vs₁ vs₂ : List (Digest κ)}
    {pf₁ pf₂ : List (List (Digest κ))}
    (h₁ : romCheckM (m := Option) r n (fun a s cs => L.lookup (r.bytes a s cs)) cap qs₁ vs₁ pf₁ = some true)
    (h₂ : romCheckM (m := Option) r n (fun a s cs => L.lookup (r.bytes a s cs)) cap qs₂ vs₂ pf₂ = some true)
    {i : Nat} {x y : Digest κ} (hx : (i, x) ∈ qs₁.zip vs₁) (hy : (i, y) ∈ qs₂.zip vs₂) (hxy : x ≠ y) :
    QueryLog.hasCollision L := by
  have ne₁ : qs₁ ≠ [] := by rintro rfl; simp at hx
  have ne₂ : qs₂ ≠ [] := by rintro rfl; simp at hy
  obtain ⟨hv, hs₁, hr₁, t₁, ht₁, hm₁⟩ := romCheckO_true ne₁ h₁
  obtain ⟨_, hs₂, _, t₂, ht₂, hm₂⟩ := romCheckO_true ne₂ h₂
  rcases verifyUpO_disagree id _ (r.sp n) _ (fun e he => r.arity_pos hv he) (by simp [initial])
      ht₁ ht₂ (initial_disagree hs₁ hs₂ hr₁ hx hy hxy) with ⟨e, _, hc⟩ | hd
  · exact hasCollision_of_pcollides r L _ hc
  · exact absurd hd (not_disagree_of_capMatches hm₁ hm₂)

/-! ## The binding bound -/

theorem toOuterMeasure_true_le {σ : OracleSpec} (c : AdaptiveComp σ Bool) (S : Set (Bool × QueryLog σ))
    (hS : ∀ p ∈ (c.run QueryLog.empty).support, p.1 = true → p ∈ S) :
    AdaptiveComp.simulateQ c true ≤ (c.run QueryLog.empty).toOuterMeasure S := by
  rw [AdaptiveComp.simulateQ, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_mono
  rintro p ⟨hp1, hp2⟩
  exact hS p hp2 hp1

/-- **The binding game from collisions.** If every finished run of the binding
game that outputs `true` ends with a log that has a collision, the verifier is
position binding with error `q(q-1)/2^(κ+1)`. -/
theorem positionBinding_of_run_collision {V : Type} [VectorCommitment V] {I : Instance V}
    (vm : VerifierModel I (byteOracle κ)) (q : Nat)
    (h : ∀ attack, ∀ p ∈ ((bindingGame vm attack).run QueryLog.empty).support, p.1 = true →
      QueryLog.hasCollision p.2) :
    PositionBinding vm q ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1)) :=
  fun attack hbud => le_trans (toOuterMeasure_true_le _ {p | QueryLog.hasCollision p.2} (h attack))
    (coupling_trace_le_collisionBound _ q hbud)

/-- The same, for a verifier whose accepted breaks, answered from a log, give a
collision of that log: an instance proves only "a conflict gives a
collision". -/
theorem positionBinding_of_log_collision {V : Type} [VectorCommitment V] {I : Instance V}
    (vm : VerifierModel I (byteOracle κ)) (q : Nat)
    (h : ∀ (L : QueryLog (byteOracle κ)) (b : Break I),
      AdaptiveComp.evalLog L (vm.verify b.cm b.first) = some true →
      AdaptiveComp.evalLog L (vm.verify b.cm b.second) = some true →
      b.first.disagrees b.second → QueryLog.hasCollision L) :
    PositionBinding vm q ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1)) := by
  classical
  refine positionBinding_of_run_collision vm q fun attack ⟨v, L⟩ hp hv => ?_
  simp only at hv
  subst hv
  have hg := (AdaptiveComp.evalLog_of_run _ _ _ hp).1
  simp only [bindingGame, AdaptiveComp.evalLog_bind] at hg
  change (AdaptiveComp.evalLog L attack).bind (fun b =>
    (AdaptiveComp.evalLog L (vm.verify b.cm b.first)).bind fun f =>
    (AdaptiveComp.evalLog L (vm.verify b.cm b.second)).bind fun s =>
    some (f && s && decide (b.first.disagrees b.second))) = some true at hg
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨b, _, f, hf, s, hs, ⟨rfl, rfl⟩, hd⟩ := hg
  exact h L b hf hs hd

/-- **Binding** (book, Lemma "MT is binding", random-oracle bound), direct
construction, for the canonical verifier: every attack whose binding
experiment (the attack and both verifications, sharing one lazy oracle) makes
at most `q` distinct oracle queries wins with probability at most
`q(q-1)/2^(κ+1)`.

This is the canonical-verifier form of `Security.binding_rom`, which
quantifies over every faithful `VerifierModel`. Faithfulness fixes only the
verifier's value under each total oracle, not which queries it makes, so the
log of a lazy run need not contain the verification's hash inputs and this
proof does not apply to it. (A faithful verifier still has to query enough to
determine its verdict; whether the general statement holds is not settled
here. For `κ = 0` it holds trivially: `Digest 0` has one element, so no two
claims disagree.) No assumption on `n`, the depth or the arities is needed:
under one separator and one arity the hashed bytes already determine the
children. -/
theorem binding_rom_canonical (r : RomConfig κ) (n : Nat) (H₀ : List UInt8 → Digest κ) (q : Nat) :
    PositionBinding (romVerifier r n H₀) q ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1)) := by
  refine positionBinding_of_log_collision _ q fun L b hf hs hd => ?_
  simp only [romVerifier, evalLog_romVerify] at hf hs
  obtain ⟨i, x, y, hx, hy, hxy⟩ := hd
  exact log_colliding_paths r n L b.cm hf hs (mem_zip_val hx) (mem_zip_val hy) hxy


/-! ## Binding of an honest commitment -/

namespace AdaptiveComp

variable {σ : OracleSpec} {γ : Type}

theorem evalLog_mono {L L' : QueryLog σ} (hL : ∀ x y, L.lookup x = some y → L'.lookup x = some y) :
    ∀ (c : AdaptiveComp σ γ) {a : γ}, evalLog L c = some a → evalLog L' c = some a
  | .ret a, a', h => h
  | .call x k, a, h => by
    simp only [evalLog, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨y, hy, h⟩ := h
    exact ⟨y, hL x y hy, evalLog_mono hL (k y) h⟩

end AdaptiveComp

/-- Two experiments with a common prefix `P`: if after every reachable prefix
outcome the first continuation outputs `true` with at most the probability of
the second, so do the experiments. -/
theorem simulateQ_bind_le {σ : OracleSpec} {X : Type} (P : AdaptiveComp σ X)
    (f g : X → AdaptiveComp σ Bool)
    (h : ∀ p ∈ (P.run QueryLog.empty).support,
      ((f p.1).run p.2).map Prod.fst true ≤ ((g p.1).run p.2).map Prod.fst true) :
    AdaptiveComp.simulateQ (P >>= f) true ≤ AdaptiveComp.simulateQ (P >>= g) true := by
  simp only [AdaptiveComp.simulateQ]
  change ((P.bind f).run _).map _ true ≤ ((P.bind g).run _).map _ true
  rw [AdaptiveComp.run_bind, AdaptiveComp.run_bind, PMF.map_bind, PMF.map_bind, PMF.bind_apply,
    PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : p ∈ (P.run QueryLog.empty).support
  · gcongr
    exact h p hp
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hp]
    simp

theorem mem_zip_map_self {γ δ : Type} {f : γ → δ} : ∀ {l : List γ} {i : γ}, i ∈ l →
    (i, f i) ∈ l.zip (l.map f)
  | a :: l, i, h => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (mem_zip_map_self h)

/-- A deterministic honest-prover program for `r` and `n`: under every fixed
oracle it computes the cap of `r.at H` and the canonical opening of a batch
(as `ProverModel.faithful`, without coins). -/
structure HonestProgram (r : RomConfig κ) (n : Nat) where
  prog : Vector (Digest κ) n → Batch n →
    AdaptiveComp (byteOracle κ) (List (Digest κ) × List (List (Digest κ)))
  faithful : ∀ H msg qs, evalAt H (prog msg qs) =
    ((commit (r.at H) msg.toList).1, openProof (r.at H) msg.toList (qs.val.map Fin.val))

/-- The message's values at a batch, as claim answers. -/
def honestAnswers {n : Nat} (msg : Vector (Digest κ) n) (qs : Batch n) :
    Vector (Digest κ) qs.val.length :=
  ⟨(qs.val.map msg.get).toArray, by simp⟩

variable {r : RomConfig κ} {n : Nat} {H₀ : List UInt8 → Digest κ}

/-- The break built from an adversary that outputs a message and a claim: the
honest cap of the message, the adversary's claim, and the honest opening of the
message at the claim's positions. -/
def honestBreak (hp : HonestProgram r n)
    (attack : AdaptiveComp (byteOracle κ) (Vector (Digest κ) n × Claim (instanceFor (r.at H₀) n))) :
    AdaptiveComp (byteOracle κ) (Break (instanceFor (r.at H₀) n)) :=
  attack >>= fun mc => hp.prog mc.1 mc.2.qs >>= fun cp =>
    pure ⟨cp.1, mc.2, ⟨mc.2.qs, honestAnswers mc.1 mc.2.qs, cp.2⟩⟩

/-- The honest-commitment binding experiment (book, Lemma "binding of an
honest commitment"): the adversary outputs a message and a claim; the cap is
computed honestly from the message, in the same oracle; the adversary wins if
its claim is accepted against that cap and claims a value different from the
message at one of its positions. -/
noncomputable def honestBindingGame (hp : HonestProgram r n)
    (attack : AdaptiveComp (byteOracle κ) (Vector (Digest κ) n × Claim (instanceFor (r.at H₀) n))) :
    AdaptiveComp (byteOracle κ) Bool := by
  classical
  exact attack >>= fun mc => hp.prog mc.1 mc.2.qs >>= fun cp =>
    (romVerifier r n H₀).verify cp.1 mc.2 >>= fun ok =>
      pure (ok && decide (∃ ix ∈ mc.2.qs.val.zip mc.2.answers.toList, ix.2 ≠ mc.1.get ix.1))

theorem checkBatch_valid {c : Config (Digest κ)} {cap : List (Digest κ)} {qs : List Nat}
    {vs : List (Digest κ)} {pf : List (List (Digest κ))} (hne : qs ≠ [])
    (h : checkBatch (c, n) cap qs vs pf = true) : c.valid n = true := by
  have hqe : qs.isEmpty = false := by cases qs <;> simp_all
  simp only [checkBatch, hqe, Bool.false_eq_true, ite_false, verify, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- **Binding of an honest commitment** (book, Lemma "binding of an honest
commitment"), random-oracle bound, for the canonical verifier and any honest
prover program. The budget `q` bounds the distinct oracle inputs of the binding
experiment on `honestBreak`: the adversary's queries, the honest commitment and
opening program's, and both verifications' (the adversary's claim and the
honest opening). The proof uses the honest opening as the second claim of
`binding_rom_canonical`; it is accepted under every oracle by `complete`. -/
theorem honest_binding_rom (hp : HonestProgram r n)
    (attack : AdaptiveComp (byteOracle κ) (Vector (Digest κ) n × Claim (instanceFor (r.at H₀) n)))
    (q : Nat) (hbud : AdaptiveComp.QueryBudget (bindingGame (romVerifier r n H₀) (honestBreak hp attack)) q) :
    AdaptiveComp.simulateQ (honestBindingGame hp attack) true ≤ (q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) := by
  classical
  refine le_trans ?_ (binding_rom_canonical r n H₀ q _ hbud)
  set vm := romVerifier r n H₀
  -- the common prefix: the adversary, the honest program, the first verification
  let P : AdaptiveComp (byteOracle κ) ((Vector (Digest κ) n × Claim (instanceFor (r.at H₀) n)) ×
      (List (Digest κ) × List (List (Digest κ))) × Bool) :=
    attack >>= fun mc => hp.prog mc.1 mc.2.qs >>= fun cp => vm.verify cp.1 mc.2 >>= fun ok =>
      pure (mc, cp, ok)
  have e₁ : honestBindingGame hp attack = P >>= fun x =>
      pure (x.2.2 && decide (∃ ix ∈ x.1.2.qs.val.zip x.1.2.answers.toList, ix.2 ≠ x.1.1.get ix.1)) := by
    simp only [honestBindingGame, P]
    change _ = ((attack.bind _).bind _)
    rw [bind_assoc']
    congr 1; funext mc
    change _ = (((hp.prog mc.1 mc.2.qs).bind _).bind _)
    rw [bind_assoc']
    congr 1; funext cp
    change _ = (((vm.verify cp.1 mc.2).bind _).bind _)
    rw [bind_assoc']
    rfl
  have e₂ : bindingGame vm (honestBreak hp attack) = P >>= fun x =>
      vm.verify x.2.1.1 ⟨x.1.2.qs, honestAnswers x.1.1 x.1.2.qs, x.2.1.2⟩ >>= fun s =>
        pure (x.2.2 && s && decide (x.1.2.disagrees ⟨x.1.2.qs, honestAnswers x.1.1 x.1.2.qs, x.2.1.2⟩)) := by
    simp only [bindingGame, honestBreak, P]
    change ((attack.bind _).bind _) = ((attack.bind _).bind _)
    rw [bind_assoc', bind_assoc']
    congr 1; funext mc
    change (((hp.prog mc.1 mc.2.qs).bind _).bind _) = (((hp.prog mc.1 mc.2.qs).bind _).bind _)
    rw [bind_assoc', bind_assoc']
    congr 1; funext cp
    change _ = (((vm.verify cp.1 mc.2).bind _).bind _)
    rw [bind_assoc']
    rfl
  rw [e₁, e₂]
  apply simulateQ_bind_le
  rintro ⟨⟨⟨msg, cl⟩, ⟨cap, pf⟩, ok⟩, L⟩ hp'
  simp only
  by_cases hw : (ok && decide (∃ ix ∈ cl.qs.val.zip cl.answers.toList, ix.2 ≠ msg.get ix.1)) = true
  swap
  · simp only [Bool.not_eq_true] at hw
    rw [hw]
    have h0 : (((pure false : AdaptiveComp (byteOracle κ) Bool).run L).map Prod.fst) true = 0 := by
      change ((PMF.pure (false, L)).map Prod.fst) true = 0
      simp [PMF.pure_map]
    rw [h0]
    exact zero_le
  rw [hw]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨rfl, ⟨i, x⟩, hix, hne⟩ := hw
  -- what the prefix's final log answers
  have hP := (AdaptiveComp.evalLog_of_run _ _ _ hp').1
  simp only [P, AdaptiveComp.evalLog_bind] at hP
  change (AdaptiveComp.evalLog L attack).bind (fun mc =>
    (AdaptiveComp.evalLog L (hp.prog mc.1 mc.2.qs)).bind fun cp =>
    (AdaptiveComp.evalLog L (vm.verify cp.1 mc.2)).bind fun ok =>
      some (mc, cp, ok)) = _ at hP
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hP
  obtain ⟨mc, _, cp, hcp, ok', hok, rfl, rfl, rfl⟩ := hP
  -- every run of the honest verification from `L` accepts
  have hall : ∀ p ∈ ((vm.verify cap ⟨cl.qs, honestAnswers msg cl.qs, pf⟩).run L).support, p.1 = true := by
    rintro ⟨s, L'⟩ hs
    obtain ⟨hs1, hext⟩ := AdaptiveComp.evalLog_of_run _ _ _ hs
    have hag := AdaptiveComp.logOracle_agrees L'
    have hcp' := AdaptiveComp.evalAt_of_evalLog hag _ (AdaptiveComp.evalLog_mono hext _ hcp)
    have hok' := AdaptiveComp.evalAt_of_evalLog hag _ (AdaptiveComp.evalLog_mono hext _ hok)
    have hs' := AdaptiveComp.evalAt_of_evalLog hag _ hs1
    dsimp only at hcp' hok'
    have hf : (cap, pf) = _ := hcp'.symm.trans (hp.faithful _ msg cl.qs)
    simp only [Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp only [vm, romVerifier] at hok' hs'
    erw [evalAt_romVerify] at hok' hs'
    have hqne : cl.qs.val.map Fin.val ≠ [] := by
      intro h0
      rw [List.map_eq_nil_iff] at h0
      have := (List.of_mem_zip hix).1
      rw [h0] at this
      simp at this
    have hv := checkBatch_valid hqne hok'
    have hc := contract_complete (r.at (AdaptiveComp.logOracle L')) n hv msg cl.qs
    change checkBatch (r.at (AdaptiveComp.logOracle L'), n)
      (ArkMc.commit (r.at (AdaptiveComp.logOracle L')) msg.toList).1 (cl.qs.val.map Fin.val)
      (cl.qs.val.map msg.get)
      (openProof (r.at (AdaptiveComp.logOracle L')) msg.toList (cl.qs.val.map Fin.val)) = true at hc
    rw [← hs']
    exact hc
  -- so the second continuation outputs `true` with probability one
  have hdis : cl.disagrees ⟨cl.qs, honestAnswers msg cl.qs, pf⟩ :=
    ⟨i, x, msg.get i, hix, by
      change (i, msg.get i) ∈ cl.qs.val.zip (cl.qs.val.map msg.get)
      exact mem_zip_map_self (List.of_mem_zip hix).1, hne⟩
  have hone : ((vm.verify cap ⟨cl.qs, honestAnswers msg cl.qs, pf⟩ >>= fun s =>
      pure (true && s && decide (cl.disagrees ⟨cl.qs, honestAnswers msg cl.qs, pf⟩))).run L).map
        Prod.fst true = 1 := by
    rw [PMF.apply_eq_one_iff]
    apply Set.Subset.antisymm
    · rintro b hb
      change ((AdaptiveComp.bind _ _).run L).map Prod.fst b ≠ 0 at hb
      rw [AdaptiveComp.run_bind, PMF.map_bind, ← PMF.mem_support_iff, PMF.support_bind] at hb
      simp only [Set.mem_iUnion] at hb
      obtain ⟨p, hp1, hp2⟩ := hb
      rw [hall p hp1] at hp2
      change (PMF.map Prod.fst (PMF.pure (_, p.2))) b ≠ 0 at hp2
      rw [PMF.pure_map, PMF.pure_apply] at hp2
      split_ifs at hp2 with he
      · rw [Set.mem_singleton_iff, he]
        simp [hdis]
      · exact absurd rfl hp2
    · intro b hb
      rw [Set.mem_singleton_iff] at hb
      subst hb
      obtain ⟨p, hp1⟩ := ((vm.verify cap ⟨cl.qs, honestAnswers msg cl.qs, pf⟩).run L).support_nonempty
      change ((AdaptiveComp.bind _ _).run L).map Prod.fst true ≠ 0
      rw [AdaptiveComp.run_bind, PMF.map_bind, ← PMF.mem_support_iff, PMF.support_bind]
      simp only [Set.mem_iUnion]
      refine ⟨p, hp1, ?_⟩
      rw [hall p hp1]
      change (PMF.map Prod.fst (PMF.pure (_, p.2))) true ≠ 0
      rw [PMF.pure_map, PMF.pure_apply]
      simp [hdis]
  rw [hone]
  exact PMF.coe_le_one _ _

end ArkMc
