import VectorCommitment.Instances.ArkMc.Rom.RomVerify
import VectorCommitment.Properties.Probability.LazyOracle

/-! # Straightline extraction for ark-mc: the extractor and the descent

Decoding vertex bytes, the extractor `RomConfig.extract`, and the descent from
the cap to the leaves that `Extract.lean` uses for consistency with the
extracted tree.
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

variable {κ : Nat}

/-! ## Decoding vertex bytes -/

theorem flatten_enc_length (r : RomConfig κ) (cs : List (Digest κ)) :
    (cs.map r.enc).flatten.length = cs.length * r.width := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, r.enc_length, Nat.succ_mul, Nat.add_comm]

theorem flatten_enc_inj (r : RomConfig κ) : ∀ {cs ds : List (Digest κ)}, cs.length = ds.length →
    (cs.map r.enc).flatten = (ds.map r.enc).flatten → cs = ds
  | [], [], _, _ => rfl
  | c :: cs, d :: ds, hl, h => by
    simp only [List.map_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [r.enc_length])
    rw [r.enc_injective h1, flatten_enc_inj r (by simpa using hl) h2]

/-- Under one separator and arity, the vertex bytes determine children of a given count. -/
theorem RomConfig.bytes_inj (r : RomConfig κ) {a : Nat} {s : Sep} {cs ds : List (Digest κ)}
    (hl : cs.length = ds.length) (h : r.bytes a s cs = r.bytes a s ds) : cs = ds := by
  simp only [RomConfig.bytes, List.append_assoc] at h
  obtain ⟨_, h⟩ := List.append_inj h rfl
  rw [hl] at h
  exact flatten_enc_inj r hl (List.append_inj h (by rw [flatten_enc_length, flatten_enc_length, hl])).1

/-- A left inverse of the child encoding. -/
noncomputable def RomConfig.dec (r : RomConfig κ) (bs : List UInt8) : Option (Digest κ) := by
  classical
  exact if h : ∃ c, r.enc c = bs then some (Classical.choose h) else none

theorem RomConfig.dec_enc (r : RomConfig κ) (c : Digest κ) : r.dec (r.enc c) = some c := by
  have h : ∃ c', r.enc c' = r.enc c := ⟨c, rfl⟩
  simp only [RomConfig.dec, h, ↓reduceDIte]
  exact congrArg some (r.enc_injective (Classical.choose_spec h))

/-- The digests a byte string mentions as children: chunk `t < M` after the
83 separator bytes, decoded. At most `M` of them. -/
noncomputable def RomConfig.children (r : RomConfig κ) (M : Nat) (x : List UInt8) : List (Digest κ) :=
  (List.range M).filterMap fun t => r.dec ((x.drop (83 + t * r.width)).take r.width)

theorem RomConfig.children_length (r : RomConfig κ) (M : Nat) (x : List UInt8) :
    (r.children M x).length ≤ M := by
  unfold RomConfig.children
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem drop_flatten_enc (r : RomConfig κ) : ∀ (t : Nat) (cs : List (Digest κ)),
    (cs.map r.enc).flatten.drop (t * r.width) = ((cs.drop t).map r.enc).flatten
  | 0, cs => by simp
  | t + 1, [] => by simp
  | t + 1, c :: cs => by
    rw [List.map_cons, List.flatten_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
      List.drop_left' (r.enc_length c), drop_flatten_enc r t cs, List.drop_succ_cons]

theorem RomConfig.mem_children (r : RomConfig κ) {M a : Nat} {s : Sep} {cs : List (Digest κ)}
    (hM : cs.length ≤ M) {c : Digest κ} (hc : c ∈ cs) : c ∈ r.children M (r.bytes a s cs) := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hc
  unfold RomConfig.children
  rw [List.mem_filterMap]
  refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
  have : ((r.bytes a s cs).drop (83 + t * r.width)).take r.width = r.enc cs[t] := by
    rw [RomConfig.bytes, List.append_assoc, ← List.drop_drop, List.drop_left' (Sep.bytes_length s),
      List.drop_append_of_le_length (by rw [flatten_enc_length]; exact Nat.mul_le_mul_right _ ht.le),
      drop_flatten_enc, List.drop_eq_getElem_cons ht, List.map_cons, List.flatten_cons,
      List.append_assoc, List.take_left' (r.enc_length _)]
  rw [this, r.dec_enc]

/-! ## The extractor -/

/-- A query log of `byteOracle κ`, at the digest type. -/
abbrev DLog (κ : Nat) := List (List UInt8 × Digest κ)

/-- The children of vertex `s` (with `k` children, at a level of arity `a`) whose
digest is `u`: a log entry with key `r.bytes a s cs`, `cs` of length `k`, and
answer `u`, decoded; unknown children where there is none. -/
noncomputable def RomConfig.decodeAt (r : RomConfig κ) (L : DLog κ) (a : Nat) (s : Sep)
    (k : Nat) (u : Option (Digest κ)) : List (Option (Digest κ)) := by
  classical
  exact match u with
  | none => List.replicate k none
  | some d =>
    if h : ∃ cs : List (Digest κ), cs.length = k ∧ (r.bytes a s cs, d) ∈ L then
      (Classical.choose h).map some
    else List.replicate k none

theorem RomConfig.decodeAt_length (r : RomConfig κ) (L : DLog κ) (a : Nat) (s : Sep)
    (k : Nat) (u : Option (Digest κ)) : (r.decodeAt L a s k u).length = k := by
  unfold RomConfig.decodeAt
  cases u with
  | none => simp
  | some d =>
    simp only
    split_ifs with h
    · simp [(Classical.choose_spec h).1]
    · simp

/-- Decode the blocks `i, i + 1, …` of sizes `ks` from the digests `us` of the level above. -/
noncomputable def RomConfig.extractBlocks (r : RomConfig κ) (L : DLog κ) (a : Nat)
    (sep : Nat → Nat → Sep) : Nat → List Nat → List (Option (Digest κ)) → List (Option (Digest κ))
  | _, [], _ => []
  | i, k :: ks, us => r.decodeAt L a (sep i k) k (us.headD none) ++ r.extractBlocks L a sep (i + 1) ks us.tail

/-- The block sizes of a level of width `w`. -/
def blockSizes (a : Nat) (b : Bool) (w : Nat) : List Nat :=
  (split a b (List.replicate w ())).1.map List.length

/-- One level down: the items of level `j` (width `w`) from those of the level above. -/
noncomputable def RomConfig.stepExtract (r : RomConfig κ) (n : Nat) (L : DLog κ)
    (j a : Nat) (b : Bool) (w : Nat) (U : List (Option (Digest κ))) : List (Option (Digest κ)) :=
  r.extractBlocks L a (r.sp n j) 0 (blockSizes a b w) U ++ U.drop (blockSizes a b w).length

/-- All levels down, over a shape (bottom level first) whose bottom width is `w`. -/
noncomputable def RomConfig.extractUp (r : RomConfig κ) (n : Nat) (L : DLog κ) :
    List (Nat × Nat × Bool) → Nat → List (Option (Digest κ)) → List (Option (Digest κ))
  | [], _, U => U
  | (j, a, b) :: rest, w, U => r.stepExtract n L j a b w (r.extractUp n L rest (nextWidth a b w) U)

/-- **The extractor** (book, Construction "extractor"), direct construction:
from the commitment-time log `L` and the cap, descend the public shape; at a
known digest of vertex `(j, i)` with `k` children find a log entry whose key is
that vertex's bytes (`sep(n, j, i, k) ‖ children ‖ padding`) and whose answer
is the digest, and decode its children; promoted items move down unchanged.
Message positions nobody reached get the default symbol. -/
noncomputable def RomConfig.extract (r : RomConfig κ) (n : Nat) (L : DLog κ)
    (cap : List (Digest κ)) : Vector (Digest κ) n :=
  Vector.ofFn fun i => ((r.extractUp n L (r.shape (r.carry n)) n (cap.map some))[i.val]?).join.getD default

/-! ## Consistency, one block at a time

`Knows o e`: every digest the verification knows (`o = some y`) is the
extracted one. -/

def Knows {α : Type} (o e : Option α) : Prop := ∀ y, o = some y → e = some y

theorem fill_knows {α : Type} : ∀ {b : List (Option α)} {s ys s' : List α}, fill b s = some (ys, s') →
    List.Forall₂ Knows b (ys.map some)
  | [], s, ys, s', h => by
    simp only [fill, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact List.Forall₂.nil
  | some x :: b, s, ys, s', h => by
    simp only [fill, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, e⟩ := h
    cases e
    exact List.Forall₂.cons (fun y hy => by cases hy; rfl) (fill_knows ht)
  | none :: b, [], ys, s', h => by simp [fill] at h
  | none :: b, y :: s, ys, s', h => by
    simp only [fill, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, e⟩ := h
    cases e
    exact List.Forall₂.cons (fun _ hy => by cases hy) (fill_knows ht)

theorem knows_of_none {α : Type} : ∀ {b : List (Option α)} {l : List (Option α)},
    b.any Option.isSome = false → l.length = b.length → List.Forall₂ Knows b l
  | [], [], _, _ => List.Forall₂.nil
  | o :: b, e :: l, h, hl => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    refine List.Forall₂.cons (fun y hy => by simp [hy] at h) (knows_of_none h.2 (by simpa using hl))

section Descent

variable (r : RomConfig κ) (n : Nat) (Lc : DLog κ)
  (hf : Nat → Sep → List (Digest κ) → Option (Digest κ)) (good : Digest κ → Prop)

/-- The hypotheses of the descent, for a verification that hashes with `hf`
(answers from a log): every answer that is a `good` digest is a
commitment-time entry, and the commitment-time log has no two keys with one
answer. -/
structure DescentHyp : Prop where
  fresh : ∀ a s cs d, hf a s cs = some d → good d → (r.bytes a s cs, d) ∈ Lc
  nocoll : ∀ e₁ ∈ Lc, ∀ e₂ ∈ Lc, e₁.2 = e₂.2 → e₁.1 = e₂.1

variable {r n Lc hf good}

theorem verifyBlocksM_extract (hyp : DescentHyp r Lc hf good) (a : Nat) (sep : Nat → Nat → Sep) :
    ∀ (Bs : List (List (Option (Digest κ)))) (i : Nat) (s : List (Digest κ)) (o : List (Option (Digest κ)))
      (rest : List (Digest κ)) (U V : List (Option (Digest κ))),
      verifyBlocksM (m := Option) (hf a) sep i Bs s = some (some (o, rest)) →
      List.Forall₂ Knows o U → (∀ u ∈ U, ∀ d, u = some d → good d) →
      List.Forall₂ Knows Bs.flatten (r.extractBlocks Lc a sep i (Bs.map List.length) (U ++ V))
  | [], _, _, _, _, _, _, _, _, _ => by simp [RomConfig.extractBlocks]
  | b :: bs, i, s, o, rest, U, V, h, hk, hg => by
    simp only [verifyBlocksM] at h
    split_ifs at h with hb
    · split at h
      · cases h
      · rename_i pr hf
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
        have hlen : ys.length = b.length := fill_length hf
        have hmem : (r.bytes a (sep i b.length) ys, d) ∈ Lc := by
          rw [← hlen]; exact hyp.fresh a _ ys d hd hgd
        have hex : ∃ cs : List (Digest κ), cs.length = b.length ∧ (r.bytes a (sep i b.length) cs, d) ∈ Lc :=
          ⟨ys, hlen, hmem⟩
        have hdec : r.decodeAt Lc a (sep i b.length) b.length (some d) = ys.map some := by
          unfold RomConfig.decodeAt
          simp only [hex, ↓reduceDIte]
          have hs := Classical.choose_spec hex
          have := hyp.nocoll _ hs.2 _ hmem rfl
          rw [r.bytes_inj (hs.1.trans hlen.symm) this]
        simp only [List.flatten_cons, List.map_cons, RomConfig.extractBlocks, List.cons_append,
          List.headD_cons, List.tail_cons, hu', hdec]
        exact List.rel_append (fill_knows hf) (verifyBlocksM_extract hyp a sep bs (i + 1) s' o' r' U' V ht hk'
          (fun u hu => hg u (List.mem_cons_of_mem _ hu)))
    · simp only [opt_bind_eq_some, opt_pure_eq, Option.map_eq_some_iff] at h
      obtain ⟨_, ht, ⟨o', r'⟩, rfl, e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      cases hk with
      | cons hu hk' =>
      rename_i u U'
      simp only [List.flatten_cons, List.map_cons, RomConfig.extractBlocks, List.cons_append,
        List.headD_cons, List.tail_cons]
      exact List.rel_append (knows_of_none (by simpa using hb) (r.decodeAt_length _ _ _ _ _))
        (verifyBlocksM_extract hyp a sep bs (i + 1) s o' r' U' V ht hk'
          (fun u hu => hg u (List.mem_cons_of_mem _ hu)))

theorem verifyBlocksM_length {α : Type} (hash : Sep → List α → Option α) (sep : Nat → Nat → Sep) :
    ∀ (Bs : List (List (Option α))) (i : Nat) (s : List α) (o : List (Option α)) (rest : List α),
      verifyBlocksM (m := Option) hash sep i Bs s = some (some (o, rest)) → o.length = Bs.length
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
        simp [verifyBlocksM_length hash sep bs _ _ o' r' ht]
    · simp only [opt_bind_eq_some, opt_pure_eq, Option.map_eq_some_iff] at h
      obtain ⟨_, ht, ⟨o', r'⟩, rfl, e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [verifyBlocksM_length hash sep bs _ _ o' r' ht]

theorem split_flatten {β : Type} (a : Nat) (ha : 0 < a) (b : Bool) (xs : List β) :
    (split a b xs).1.flatten ++ (split a b xs).2 = xs := by
  unfold split
  cases b
  · simp [chunks_flatten a ha]
  · simp [chunks_flatten a ha]

theorem blockSizes_eq {β : Type} (a : Nat) (b : Bool) (p : List β) :
    blockSizes a b p.length = (split a b p).1.map List.length := by
  unfold blockSizes
  rw [← List.map_const', split_map]
  simp [Function.comp_def]

theorem nextWidth_eq {β : Type} (a : Nat) (b : Bool) (p : List β) :
    nextWidth a b p.length = (split a b p).1.length + (split a b p).2.length := by
  unfold nextWidth
  rw [← List.map_const', split_map]
  simp

theorem stepVerifyM_extract (hyp : DescentHyp r Lc hf good) (j a : Nat) (b : Bool) (ha : 0 < a)
    {p : List (Option (Digest κ))} {s : List (Digest κ)} {p' E : List (Option (Digest κ))}
    (h : stepVerifyM (m := Option) a (hf a) (r.sp n j) b p s = some (some p'))
    (hk : List.Forall₂ Knows p' E) (hg : ∀ u ∈ E, ∀ d, u = some d → good d) :
    List.Forall₂ Knows p (r.stepExtract n Lc j a b p.length E) ∧ p'.length = nextWidth a b p.length := by
  simp only [stepVerifyM, opt_bind_eq_some, opt_pure_eq] at h
  obtain ⟨o, hv, ho⟩ := h
  cases o with
  | none => simp at ho
  | some o =>
  obtain ⟨out, rest⟩ := o
  simp only [Option.bind_some] at ho
  split_ifs at ho with hr
  cases ho
  have hlo := verifyBlocksM_length _ _ _ _ _ _ _ hv
  have hk1 := List.forall₂_take out.length hk
  have hk2 := List.forall₂_drop out.length hk
  simp only [List.take_left', List.drop_left'] at hk1 hk2
  have hb := verifyBlocksM_extract hyp a (r.sp n j) _ 0 s out rest (E.take out.length) (E.drop out.length)
    hv hk1 (fun u hu => hg u (List.mem_of_mem_take hu))
  rw [List.take_append_drop] at hb
  refine ⟨?_, by rw [nextWidth_eq, List.length_append, hlo]⟩
  unfold RomConfig.stepExtract
  rw [blockSizes_eq, List.length_map, ← hlo]
  conv => lhs; rw [← split_flatten a ha b p]
  exact List.rel_append hb hk2

/-- Every known digest of a layer is `good`. -/
def Good (good : Digest κ → Prop) (U : List (Option (Digest κ))) : Prop :=
  ∀ u ∈ U, ∀ d, u = some d → good d

theorem chunks_length_le {β : Type} (a : Nat) (xs : List β) : ∀ B ∈ chunks a xs, B.length ≤ a := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs with
  | _ m ih =>
    rw [chunks_eq]
    split_ifs with hc
    · have hlt : (xs.drop a).length < m := by
        have := List.length_pos_of_ne_nil hc.2
        simp only [List.length_drop]; omega
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · simp
      · exact ih _ hlt _ rfl B hB
    · simp

theorem blockSizes_le {a : Nat} {b : Bool} {w k : Nat} (hk : k ∈ blockSizes a b w) : k ≤ a := by
  unfold blockSizes split at hk
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hk
  cases b <;> exact chunks_length_le a _ B hB

theorem decodeAt_good (hc : ∀ e ∈ Lc, ∀ c ∈ r.children r.maxArity e.1, good c) {a k : Nat} {s : Sep}
    (hkM : k ≤ r.maxArity) (u : Option (Digest κ)) : Good good (r.decodeAt Lc a s k u) := by
  intro u' hu' d hd
  subst hd
  unfold RomConfig.decodeAt at hu'
  cases u with
  | none => simp at hu'
  | some e =>
    simp only at hu'
    split_ifs at hu' with h
    · obtain ⟨hl, hm⟩ := Classical.choose_spec h
      obtain ⟨c, hc', e'⟩ := List.mem_map.mp hu'
      cases e'
      exact hc _ hm d (r.mem_children (by omega) hc')
    · simp at hu'

theorem extractBlocks_good (hc : ∀ e ∈ Lc, ∀ c ∈ r.children r.maxArity e.1, good c) (a : Nat)
    (sep : Nat → Nat → Sep) : ∀ (i : Nat) (ks : List Nat) (U : List (Option (Digest κ))),
      (∀ k ∈ ks, k ≤ r.maxArity) → Good good (r.extractBlocks Lc a sep i ks U)
  | _, [], _, _ => by simp [Good, RomConfig.extractBlocks]
  | i, k :: ks, U, hks => by
    intro u hu
    simp only [RomConfig.extractBlocks, List.mem_append] at hu
    rcases hu with hu | hu
    · exact decodeAt_good hc (hks k List.mem_cons_self) _ u hu
    · exact extractBlocks_good hc a sep (i + 1) ks _ (fun k hk => hks k (List.mem_cons_of_mem _ hk)) u hu

theorem extractUp_good (hc : ∀ e ∈ Lc, ∀ c ∈ r.children r.maxArity e.1, good c) :
    ∀ (sh : List (Nat × Nat × Bool)) (w : Nat) (U : List (Option (Digest κ))),
      (∀ e ∈ sh, e.2.1 ≤ r.maxArity) → Good good U → Good good (r.extractUp n Lc sh w U)
  | [], _, _, _, hU => hU
  | (j, a, b) :: rest, w, U, hsh, hU => by
    have ih := extractUp_good hc rest (nextWidth a b w) U (fun e he => hsh e (List.mem_cons_of_mem _ he)) hU
    have ha := hsh _ List.mem_cons_self
    intro u hu
    simp only [RomConfig.extractUp, RomConfig.stepExtract, List.mem_append] at hu
    rcases hu with hu | hu
    · exact extractBlocks_good hc a _ 0 _ _ (fun k hk => (blockSizes_le hk).trans ha) u hu
    · exact ih u (List.mem_of_mem_drop hu)

theorem verifyUpM_extract (hyp : DescentHyp r Lc hf good)
    (hc : ∀ e ∈ Lc, ∀ c ∈ r.children r.maxArity e.1, good c) :
    ∀ (sh : List (Nat × Nat × Bool)) (p : List (Option (Digest κ))) (ss : List (List (Digest κ)))
      (t U : List (Option (Digest κ))), (∀ e ∈ sh, 0 < e.2.1 ∧ e.2.1 ≤ r.maxArity) →
      verifyUpM (m := Option) id hf (r.sp n) sh p ss = some (some t) →
      List.Forall₂ Knows t U → Good good U →
      List.Forall₂ Knows p (r.extractUp n Lc sh p.length U) ∧
        t.length = sh.foldl (fun w e => nextWidth e.2.1 e.2.2 w) p.length
  | [], p, [], t, U, _, h, hk, _ => by
    simp only [verifyUpM, opt_pure_eq, Option.some.injEq] at h
    subst h
    exact ⟨hk, rfl⟩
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
    obtain ⟨ih, ihl⟩ := verifyUpM_extract hyp hc rest p' ss t U hrest h hk hg
    obtain ⟨ha, haM⟩ := hsh _ List.mem_cons_self
    obtain ⟨hstep, hl⟩ := stepVerifyM_extract hyp j a b ha hs ih
      (extractUp_good hc rest _ U (fun e he => (hrest e he).2) hg)
    rw [hl] at hstep ihl
    exact ⟨hstep, ihl⟩

/-! ## The top and the bottom of the descent -/

theorem capMatches_knows : ∀ {top : List (Option (Digest κ))} {cap : List (Digest κ)},
    capMatches top cap = true → List.Forall₂ Knows top (cap.map some)
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp [capMatches] at h
  | _ :: _, [], h => by simp [capMatches] at h
  | o :: top, c :: cap, h => by
    simp only [capMatches, List.length_cons, beq_iff_eq, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hl, ho, hr⟩ := h
    refine List.Forall₂.cons (fun y hy => ?_) (capMatches_knows ?_)
    · subst hy; simp only [Option.all_some, beq_iff_eq] at ho; rw [ho]
    · simp [capMatches, hl, hr]

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {i : Nat} {o : α}, l[i]? = some o →
      ∃ e, l'[i]? = some e ∧ R o e
  | [], [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, List.Forall₂.cons hab hr, 0, o, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact ⟨_, rfl, hab⟩
  | _ :: _, _ :: _, List.Forall₂.cons _ hr, i + 1, o, h => by
    simp only [List.getElem?_cons_succ] at h ⊢
    exact forall₂_getElem? hr h

theorem le_foldr_max : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.foldr max 0
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

theorem le_maxArity (r : RomConfig κ) {a : Nat} (h : a ∈ r.arities) : a ≤ r.maxArity :=
  le_foldr_max h

theorem stepVerifyM_length {α : Type} (a : Nat) (hash : Sep → List α → Option α) (sep : Nat → Nat → Sep)
    (b : Bool) {p : List (Option α)} {s : List α} {p' : List (Option α)}
    (h : stepVerifyM (m := Option) a hash sep b p s = some (some p')) :
    p'.length = nextWidth a b p.length := by
  simp only [stepVerifyM, opt_bind_eq_some, opt_pure_eq] at h
  obtain ⟨o, hv, ho⟩ := h
  cases o with
  | none => simp at ho
  | some o =>
  obtain ⟨out, rest⟩ := o
  simp only [Option.bind_some] at ho
  split_ifs at ho with hr
  cases ho
  rw [nextWidth_eq, List.length_append, verifyBlocksM_length _ _ _ _ _ _ _ hv]

theorem verifyUpM_length {α : Type} (hash : Nat → Sep → List α → Option α) (sp : Nat → Nat → Nat → Sep) :
    ∀ (sh : List (Nat × Nat × Bool)) (p : List (Option α)) (ss : List (List α)) (t : List (Option α)),
      verifyUpM (m := Option) id hash sp sh p ss = some (some t) →
        t.length = sh.foldl (fun w e => nextWidth e.2.1 e.2.2 w) p.length
  | [], p, [], t, h => by
    simp only [verifyUpM, opt_pure_eq, Option.some.injEq] at h
    subst h; rfl
  | [], p, _ :: _, t, h => by simp [verifyUpM, pure] at h
  | _ :: _, p, [], t, h => by simp [verifyUpM, pure] at h
  | (j, a, b) :: rest, p, s :: ss, t, h => by
    simp only [verifyUpM, opt_bind_eq_some] at h
    obtain ⟨o, hs, h⟩ := h
    cases o with
    | none => simp [pure] at h
    | some p' =>
    simp only at h
    rw [verifyUpM_length hash sp rest p' ss t h, stepVerifyM_length _ _ _ _ hs]
    rfl

theorem mem_shape (r : RomConfig κ) {carry : List Bool} {e : Nat × Nat × Bool} (h : e ∈ r.shape carry) :
    e.2.1 ∈ r.arities := by
  rw [RomConfig.shape, List.mem_reverse] at h
  exact (List.of_mem_zip (List.of_mem_zip h).2).1

theorem topWidth_at (r : RomConfig κ) (H : List UInt8 → Digest κ) (n : Nat) :
    (r.at H).topWidth n = (r.shape (r.carry n)).foldl (fun w e => nextWidth e.2.1 e.2.2 w) n := by
  simp only [Config.topWidth, RomConfig.plan_at, List.foldl_map]
  rfl

theorem valid_facts (r : RomConfig κ) (n : Nat) (h : r.valid n = true) :
    (∀ e ∈ r.shape (r.carry n), 0 < e.2.1 ∧ e.2.1 ≤ r.maxArity) ∧
      (r.shape (r.carry n)).foldl (fun w e => nextWidth e.2.1 e.2.2 w) n ≤ r.capWidth := by
  have h' := h
  simp only [RomConfig.valid, Config.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨_, hpos⟩, htop⟩ := h'
  refine ⟨fun e he => ⟨?_, le_maxArity r (mem_shape r he)⟩, ?_⟩
  · have := hpos (romLevel r.enc r.width (zeroOracle κ) e.2.1)
      (List.mem_map.mpr ⟨_, mem_shape r he, rfl⟩)
    simpa [romLevel] using this
  · rw [topWidth_at] at htop
    exact htop

/-- The descent, assembled: an accepted verification that hashes with `hf`
claims the extracted values. -/
theorem romCheckM_extract (hyp : DescentHyp r Lc hf good)
    (hc : ∀ e ∈ Lc, ∀ c ∈ r.children r.maxArity e.1, good c) {cap : List (Digest κ)}
    (hcap : ∀ c ∈ cap.take r.capWidth, good c) {qs : List Nat} {vs : List (Digest κ)}
    {pf : List (List (Digest κ))} (h : romCheckM (m := Option) r n hf cap qs vs pf = some true) :
    ∀ (i : Fin n) (v : Digest κ), (i.val, v) ∈ qs.zip vs → (r.extract n Lc cap).get i = v := by
  intro i v hiv
  unfold romCheckM at h
  split_ifs at h with h1 h2
  · simp only [List.isEmpty_iff] at h1
    simp [h1] at hiv
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨⟨⟨hv, _⟩, hs⟩, _⟩, _⟩ := h2
    rw [opt_bind_eq_some] at h
    obtain ⟨o, hvu, hm⟩ := h
    cases o with
    | none => simp [pure] at hm
    | some top =>
    simp only [opt_pure_eq] at hm
    obtain ⟨hsh, htw⟩ := valid_facts r n hv
    have hl0 : (initial n qs vs).length = n := by simp [initial]
    -- the widths: the cap has at most `capWidth` entries
    have hk := capMatches_knows hm
    have hcapl : cap.length ≤ r.capWidth := by
      have := verifyUpM_length _ _ _ _ _ _ hvu
      rw [hl0] at this
      rw [← List.length_map (f := some), ← hk.length_eq, this]
      exact htw
    have hg : Good good (cap.map some) := by
      intro u hu d hd
      subst hd
      obtain ⟨c, hc', e⟩ := List.mem_map.mp hu
      cases e
      exact hcap d (by rw [List.take_of_length_le hcapl]; exact hc')
    have hd := (verifyUpM_extract hyp hc _ _ _ _ _ hsh hvu hk hg).1
    rw [hl0] at hd
    have hnd : qs.Nodup := hs.imp (fun h => Nat.ne_of_lt h) |>.nodup
    have hi : (initial n qs vs)[i.val]? = some (some v) := by
      rw [initial, List.getElem?_map, List.getElem?_range i.isLt]
      simp only [Option.map_some, Option.some.injEq]
      exact lookup_of_mem_zip hnd hiv
    obtain ⟨e, he, hke⟩ := forall₂_getElem? hd hi
    have := hke v rfl
    subst this
    show (r.extract n Lc cap)[i.val] = v
    rw [RomConfig.extract, Vector.getElem_ofFn, he]
    rfl
  · simp [pure] at h

end Descent

end ArkMc
