import VectorCommitment.Instances.ArkMc.RomVerify

/-! # Straightline extraction for ark-mc in the random-oracle model

The book's extractor (Construction "extractor"), its deterministic core
(Claim "consistency with the extracted tree") and the extractability bound
(Lemma "MT is extractable"), for the canonical verifier `romVerifier`.

`Security.lean`'s `extractable_rom` quantifies over every faithful verifier;
faithfulness fixes a verifier's result for every oracle but not which points
it queries, and the proof needs the verification's queries in the final log
(to compare them with the commitment-time log). The statement is therefore
proved for the canonical verifier (`extractable_rom_canonical`), with the same
bound. The proof gives the sharper
`q(q-1)/2^(κ+1) + q·(capWidth + q·maxArity)/2^κ`
(`extractable_rom_canonical_tight`): a collision in the final log, or a query
first answered after the commitment phase whose answer is one of the at most
`capWidth + |log|·maxArity` digests the commitment-time log and the cap
mention (`RomConfig.mentioned`).

The book's claim has two parts: the claimed values are the extracted message's
(`extract_consistent`), and the accepted proof is the canonical opening of the
extracted trapdoor (`extract_opening`, with the trapdoor the extracted layers
`RomConfig.extractLayers` and the opening `trapdoorOpen`). The trapdoor must
be the extracted tree, not the message re-hashed: `openProof` of the extracted
message under an oracle agreeing with the log can differ from the accepted
proof (`Counterexample.opening_ne_openProof`).
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability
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

theorem opt_bind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ a, x = some a ∧ f a = some y := by
  cases x <;> simp

theorem opt_pure_eq {α : Type} {a b : α} : (pure a : Option α) = some b ↔ a = b := by
  simp [pure]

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

/-! ## Lazy-oracle facts -/

section Lazy

variable {σ : OracleSpec} {α : Type}

theorem lookup_mem {L : QueryLog σ} {x : σ.Domain} {y : σ.Range} (h : L.lookup x = some y) : (x, y) ∈ L := by
  simp only [QueryLog.lookup, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hx := List.find?_some he
  simp only [decide_eq_true_eq] at hx
  rw [← hx]
  exact List.mem_of_find?_eq_some he

theorem lookup_append' (L : QueryLog σ) (d x : σ.Domain) (r : σ.Range) :
    (L.append d r).lookup x = if d = x then some r else L.lookup x := by
  by_cases h : d = x
  · subst h; simp [QueryLog.lookup, QueryLog.append]
  · simp [QueryLog.lookup, QueryLog.append, h]

/-- The final log of a lazy run extends the starting one. -/
theorem run_suffix (c : AdaptiveComp σ α) :
    ∀ (L : QueryLog σ) (p : α × QueryLog σ), p ∈ (c.run L).support → L <:+ p.2 := by
  induction c with
  | ret a =>
    intro L p hp
    simp only [AdaptiveComp.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact List.suffix_refl _
  | call d k ih =>
    intro L p hp
    rw [AdaptiveComp.run] at hp
    cases hlk : L.lookup d with
    | some r => rw [hlk] at hp; exact ih r L p hp
    | none =>
      rw [hlk] at hp
      simp only [PMF.support_bind, Set.mem_iUnion] at hp
      obtain ⟨r, _, hpr⟩ := hp
      exact (List.suffix_cons _ _).trans (ih r (L.append d r) p hpr)

/-- A query first answered after the log `L₀` whose answer lies in `D`. -/
def FreshHit (L₀ L : QueryLog σ) (D : Finset σ.Range) : Prop :=
  ∃ x d, L₀.lookup x = none ∧ L.lookup x = some d ∧ d ∈ D

/-- **A fresh answer hitting a fixed set.** Run from a log `L` that extends
`L₀` (on lookups) and has no fresh hit yet, with every final log of length at
most `q`, a program gives a fresh hit of `D` with probability at most
`(q - |L|)·|D|/|R|`. -/
theorem run_freshHit_le (L₀ : QueryLog σ) (D : Finset σ.Range) (q : Nat) (c : AdaptiveComp σ α) :
    ∀ (L : QueryLog σ), (∀ x y, L₀.lookup x = some y → L.lookup x = some y) → ¬ FreshHit L₀ L D →
      (∀ p ∈ (c.run L).support, p.2.length ≤ q) →
      (c.run L).toOuterMeasure {p | FreshHit L₀ p.2 D}
        ≤ ((q - L.length : ℕ) : ℝ≥0∞) * D.card / Fintype.card σ.Range := by
  induction c with
  | ret a =>
    intro L _ hL _
    simp only [AdaptiveComp.run_ret, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split
    · rename_i h; exact False.elim (hL h)
    · exact zero_le
  | call d k ih =>
    intro L hpre hL hbud
    cases hlk : L.lookup d with
    | some r =>
      have hrun : (AdaptiveComp.call d k).run L = (k r).run L := by rw [AdaptiveComp.run, hlk]
      rw [hrun] at hbud ⊢
      exact ih r L hpre hL hbud
    | none =>
      have hrun : (AdaptiveComp.call d k).run L
          = (uniformAnswer σ.Range).bind (fun r => (k r).run (L.append d r)) := by
        rw [AdaptiveComp.run, hlk]
      rw [hrun] at hbud ⊢
      classical
      set N : ℝ≥0∞ := (Fintype.card σ.Range : ℝ≥0∞) with hN
      have hcard : N ≠ 0 := by rw [hN]; simp [Fintype.card_ne_zero]
      have hcardtop : N ≠ ⊤ := by rw [hN]; exact ENNReal.natCast_ne_top _
      have hmlt : L.length < q := by
        obtain ⟨r₀⟩ := (inferInstance : Nonempty σ.Range)
        obtain ⟨p₀, hp₀⟩ := ((k r₀).run (L.append d r₀)).support_nonempty
        have hmem : p₀ ∈ ((uniformAnswer σ.Range).bind (fun r => (k r).run (L.append d r))).support := by
          rw [PMF.support_bind]
          exact Set.mem_iUnion₂.mpr ⟨r₀, by simp [support_uniformAnswer], hp₀⟩
        have h1 := hbud p₀ hmem
        have h2 := run_length_le (k r₀) (L.append d r₀) p₀ hp₀
        simp only [QueryLog.length_append] at h2
        omega
      set C : ℝ≥0∞ := ((q - (L.length + 1) : ℕ) : ℝ≥0∞) * D.card / N with hC
      have hterm : ∀ r, ((k r).run (L.append d r)).toOuterMeasure {p | FreshHit L₀ p.2 D}
          ≤ (if r ∈ D then (1 : ℝ≥0∞) else 0) + C := by
        intro r
        by_cases hr : r ∈ D
        · simp only [hr, ↓reduceIte]
          calc ((k r).run (L.append d r)).toOuterMeasure {p | FreshHit L₀ p.2 D}
              ≤ ((k r).run (L.append d r)).toOuterMeasure Set.univ :=
                ((k r).run (L.append d r)).toOuterMeasure_mono (Set.subset_univ _)
            _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)
            _ ≤ 1 + C := le_add_right le_rfl
        · simp only [hr, ↓reduceIte, zero_add]
          have hpre' : ∀ x y, L₀.lookup x = some y → (L.append d r).lookup x = some y :=
            fun x y h => AdaptiveComp.lookup_append_of_lookup hlk (hpre x y h)
          have hL' : ¬ FreshHit L₀ (L.append d r) D := by
            rintro ⟨x, e, h0, h1, he⟩
            rw [lookup_append'] at h1
            split_ifs at h1 with hdx
            · cases h1; exact hr he
            · exact hL ⟨x, e, h0, h1, he⟩
          have hbud' : ∀ p ∈ ((k r).run (L.append d r)).support, p.2.length ≤ q := by
            intro p hp
            refine hbud p ?_
            rw [PMF.support_bind]
            exact Set.mem_iUnion₂.mpr ⟨r, by simp [support_uniformAnswer], hp⟩
          have := ih r (L.append d r) hpre' hL' hbud'
          simpa only [QueryLog.length_append, hC] using this
      rw [PMF.toOuterMeasure_bind_apply]
      calc ∑' r, (uniformAnswer σ.Range) r
              * ((k r).run (L.append d r)).toOuterMeasure {p | FreshHit L₀ p.2 D}
          ≤ ∑' r, (uniformAnswer σ.Range) r * ((if r ∈ D then (1 : ℝ≥0∞) else 0) + C) :=
            ENNReal.tsum_le_tsum (fun r => by gcongr; exact hterm r)
        _ = ∑' r, ((uniformAnswer σ.Range) r * (if r ∈ D then (1 : ℝ≥0∞) else 0)
              + (uniformAnswer σ.Range) r * C) := by simp_rw [mul_add]
        _ = (∑' r, (uniformAnswer σ.Range) r * (if r ∈ D then (1 : ℝ≥0∞) else 0))
              + (∑' r, (uniformAnswer σ.Range) r * C) := ENNReal.tsum_add
        _ = (D.card : ℝ≥0∞) / N + C := by
            congr 1
            · rw [tsum_fintype]
              simp_rw [uniformAnswer_apply, ← hN]
              rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
              congr 1
              simp
            · rw [tsum_fintype]
              simp_rw [uniformAnswer_apply, ← hN]
              rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN,
                ENNReal.mul_inv_cancel hcard hcardtop, one_mul]
        _ = ((q - L.length : ℕ) : ℝ≥0∞) * D.card / N := by
            rw [hC, ENNReal.div_add_div_same]
            congr 1
            rw [show q - L.length = (q - (L.length + 1)) + 1 by omega]
            push_cast
            ring

end Lazy

/-! ## Consistency with the extracted tree -/

/-- **Consistency with the extracted tree** (book, Claim "consistency with the
extracted tree"), values part: if the commitment-time log `L` has no collision
and every query of an accepting canonical verification is already in `L`
(it is answered from `L` alone), the claimed values are the extracted
message's entries. -/
theorem extract_consistent (r : RomConfig κ) (n : Nat) (L : QueryLog (byteOracle κ))
    (hL : ¬ QueryLog.hasCollision L) {cap : List (Digest κ)} {qs : List Nat} {vs : List (Digest κ)}
    {pf : List (List (Digest κ))} (h : AdaptiveComp.evalLog L (romVerify r n cap qs vs pf) = some true) :
    ∀ (i : Fin n) (v : Digest κ), (i.val, v) ∈ qs.zip vs → (r.extract n L cap).get i = v := by
  rw [evalLog_romVerify] at h
  refine romCheckM_extract (good := fun _ => True) ⟨fun a s cs d hd _ => lookup_mem hd, ?_⟩
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) h
  intro e₁ h₁ e₂ h₂ he
  by_contra hne
  exact hL ⟨e₁, h₁, e₂, h₂, hne, he⟩

/-- The same, for a claim of the contract: no claimed value contradicts the
extracted message. -/
theorem extract_consistent_claim (r : RomConfig κ) (n : Nat) {H₀ : List UInt8 → Digest κ}
    (L : QueryLog (byteOracle κ)) (hL : ¬ QueryLog.hasCollision L) (cm : List (Digest κ))
    (claim : Claim (instanceFor (r.at H₀) n))
    (h : AdaptiveComp.evalLog L ((romVerifier r n H₀).verify cm claim) = some true) :
    ∀ ix ∈ claim.qs.val.zip claim.answers.toList, ix.2 = (r.extract n L cm).get ix.1 := by
  intro ix hix
  exact (extract_consistent r n L hL h ix.1 ix.2 (mem_zip_val hix)).symm

/-- The digests the commitment-time log `L` and the cap mention: the first
`capWidth` cap entries and the decoded children of every logged key. -/
noncomputable def RomConfig.mentioned (r : RomConfig κ) (L : QueryLog (byteOracle κ))
    (cap : List (Digest κ)) : Finset (Digest κ) :=
  (cap.take r.capWidth).toFinset ∪ (L.flatMap fun e => r.children r.maxArity e.1).toFinset

theorem RomConfig.mentioned_card (r : RomConfig κ) (L : QueryLog (byteOracle κ)) (cap : List (Digest κ)) :
    (r.mentioned L cap).card ≤ r.capWidth + L.length * r.maxArity := by
  unfold RomConfig.mentioned
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (List.toFinset_card_le _).trans (by simp)
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ r.maxArity ?_).trans (by simp; rfl)
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact r.children_length _ _

/-- The two-log form used by the extraction game: an accepting verification
answered from the final log `Lf`, claiming a value other than the one
extracted from the commitment-time log `Lc`, gives a collision in `Lf` or a
query first answered after `Lc` with an answer `Lc` and the cap mention. -/
theorem extract_consistent_or_bad (r : RomConfig κ) (n : Nat) {Lc Lf : QueryLog (byteOracle κ)}
    (hsuf : Lc <:+ Lf) (hpre : ∀ x y, Lc.lookup x = some y → Lf.lookup x = some y)
    {cap : List (Digest κ)} {qs : List Nat} {vs : List (Digest κ)} {pf : List (List (Digest κ))}
    (h : AdaptiveComp.evalLog Lf (romVerify r n cap qs vs pf) = some true) {i : Fin n} {v : Digest κ}
    (hiv : (i.val, v) ∈ qs.zip vs) (hne : (r.extract n Lc cap).get i ≠ v) :
    QueryLog.hasCollision Lf ∨ FreshHit Lc Lf (r.mentioned Lc cap) := by
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hcoll, hfresh⟩ := hcon
  rw [evalLog_romVerify] at h
  apply hne
  refine romCheckM_extract (good := (· ∈ r.mentioned Lc cap)) ⟨?_, ?_⟩ ?_ ?_ h i v hiv
  · intro a s cs d hd hg
    cases hc : Lc.lookup (r.bytes a s cs) with
    | none => exact absurd ⟨_, d, hc, hd, hg⟩ hfresh
    | some y =>
      have := hpre _ _ hc
      rw [hd] at this
      cases this
      exact lookup_mem hc
  · intro e₁ h₁ e₂ h₂ he
    by_contra hne'
    exact hcoll ⟨e₁, hsuf.subset h₁, e₂, hsuf.subset h₂, hne', he⟩
  · intro e he c hc
    unfold RomConfig.mentioned
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, hc⟩))
  · intro c hc
    unfold RomConfig.mentioned
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr hc)

/-! ## The extraction game -/

section Game

variable {σ : OracleSpec} {α β γ : Type}

theorem run_map_snd_bind_ret (c : AdaptiveComp σ α) (g : α → β) (L : QueryLog σ) :
    ((c >>= fun a => pure (g a)).run L).map Prod.snd = (c.run L).map Prod.snd := by
  change ((c.bind fun a => AdaptiveComp.ret (g a)).run L).map Prod.snd = _
  rw [AdaptiveComp.run_bind, PMF.map_bind]
  simp only [AdaptiveComp.run_ret, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

theorem run_map_snd_bind_congr (X : AdaptiveComp σ α) (f₁ : α → AdaptiveComp σ β)
    (f₂ : α → AdaptiveComp σ γ) (h : ∀ a L, ((f₁ a).run L).map Prod.snd = ((f₂ a).run L).map Prod.snd)
    (L : QueryLog σ) : ((X >>= f₁).run L).map Prod.snd = ((X >>= f₂).run L).map Prod.snd := by
  change ((X.bind f₁).run L).map Prod.snd = ((X.bind f₂).run L).map Prod.snd
  rw [AdaptiveComp.run_bind, AdaptiveComp.run_bind, PMF.map_bind, PMF.map_bind]
  simp only [h]

theorem toOuterMeasure_eq_map (μ : PMF (α × QueryLog σ)) (P : QueryLog σ → Prop) :
    μ.toOuterMeasure {x | P x.2} = (μ.map Prod.snd).toOuterMeasure {l | P l} := by
  rw [PMF.toOuterMeasure_map_apply]; rfl

theorem toOuterMeasure_logs_eq {μ : PMF (α × QueryLog σ)} {ν : PMF (β × QueryLog σ)}
    (h : μ.map Prod.snd = ν.map Prod.snd) (P : QueryLog σ → Prop) :
    μ.toOuterMeasure {x | P x.2} = ν.toOuterMeasure {x | P x.2} := by
  have e1 : μ.toOuterMeasure {x | P x.2} = (μ.map Prod.snd).toOuterMeasure {l | P l} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  have e2 : ν.toOuterMeasure {x | P x.2} = (ν.map Prod.snd).toOuterMeasure {l | P l} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  rw [e1, e2, h]

theorem og_logs (X : AdaptiveComp σ α) (f : α → AdaptiveComp σ Bool) (g : α → Bool → Bool)
    (L : QueryLog σ) (P : QueryLog σ → Prop) :
    ((X >>= fun a => f a >>= fun ok => pure (g a ok)).run L).toOuterMeasure {x | P x.2} =
      ((X >>= f).run L).toOuterMeasure {x | P x.2} :=
  toOuterMeasure_logs_eq (run_map_snd_bind_congr _ _ _ (fun _ L => run_map_snd_bind_ret _ _ L) _) P

end Game

/-- **The extraction game from collisions and fresh hits.** Let `E` be a
candidate extractor and `D L cm` a set of at most `c + |L|·M` digests. If every
accepted opening that contradicts `E` (commitment-time log `Lc`, final log
`Lf`) gives a collision of `Lf` or a query first answered after `Lc` with an
answer in `D Lc cm`, then `E` extracts with error
`q(q-1)/2^(κ+1) + q·(c + q·M)/2^κ`. -/
theorem extractable_of_collision_or_freshHit {V : Type} [VectorCommitment V] {I : Instance V}
    (vm : VerifierModel I (byteOracle κ)) (q c M : Nat)
    (E : QueryLog (byteOracle κ) → Commitment V → Message I)
    (D : QueryLog (byteOracle κ) → Commitment V → Finset (byteOracle κ).Range)
    (hD : ∀ L cm, (D L cm).card ≤ c + L.length * M)
    (h : ∀ (Lc Lf : QueryLog (byteOracle κ)) (cm : Commitment V) (claim : Claim I),
      Lc <:+ Lf → (∀ x y, Lc.lookup x = some y → Lf.lookup x = some y) →
      AdaptiveComp.evalLog Lf (vm.verify cm claim) = some true →
      ∀ ix ∈ claim.qs.val.zip claim.answers.toList, ix.2 ≠ (E Lc cm).get ix.1 →
      QueryLog.hasCollision Lf ∨ FreshHit Lc Lf (D Lc cm)) :
    Extractable vm q ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) + ((q * (c + q * M) : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  classical
  refine ⟨E, fun S cp op hbud => ?_⟩
  unfold extractionGame
  -- the open phase with the verification, as budgeted
  let G2 : (Commitment V × S) → AdaptiveComp (byteOracle κ) Bool :=
    fun v => op v.2 >>= fun claim => vm.verify v.1 claim
  let A : (Commitment V × S) × QueryLog (byteOracle κ) → ℝ≥0∞ :=
    fun p => ((G2 p.1).run p.2).toOuterMeasure {x | QueryLog.hasCollision x.2}
  let B : (Commitment V × S) × QueryLog (byteOracle κ) → ℝ≥0∞ :=
    fun p => ((G2 p.1).run p.2).toOuterMeasure {x | FreshHit p.2 x.2 (D p.2 p.1.1)}
  rw [PMF.bind_apply]
  calc ∑' p, (cp.run QueryLog.empty) p * _
      ≤ ∑' p, (cp.run QueryLog.empty) p * (A p + B p) := by
        refine ENNReal.tsum_le_tsum fun p => mul_le_mul_right ?_ _
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        calc _ ≤ _ := PMF.toOuterMeasure_mono _ (t := {x | QueryLog.hasCollision x.2} ∪
                {x | FreshHit p.2 x.2 (D p.2 p.1.1)}) ?_
          _ ≤ _ := MeasureTheory.measure_union_le _ _
          _ = A p + B p := by
            congr 1
            · convert og_logs (op p.1.2) (fun claim => vm.verify p.1.1 claim) _ p.2
                (fun l => QueryLog.hasCollision l) using 2
            · convert og_logs (op p.1.2) (fun claim => vm.verify p.1.1 claim) _ p.2
                (fun l => FreshHit p.2 l (D p.2 p.1.1)) using 2
        rintro x ⟨hx, hsupp⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
        obtain ⟨hev, hpre⟩ := AdaptiveComp.evalLog_of_run _ p.2 x hsupp
        have hsuf := run_suffix _ p.2 x hsupp
        rw [hx, AdaptiveComp.evalLog_bind, opt_bind_eq_some] at hev
        obtain ⟨cl, _, hev⟩ := hev
        rw [AdaptiveComp.evalLog_bind, opt_bind_eq_some] at hev
        obtain ⟨ok, hok, hev⟩ := hev
        rw [AdaptiveComp.evalLog_pure, opt_pure_eq, Bool.and_eq_true, decide_eq_true_eq] at hev
        obtain ⟨rfl, ix, hix, hne⟩ := hev
        exact h _ _ _ _ hsuf hpre hok ix hix hne
    _ = ∑' p, (cp.run QueryLog.empty) p * A p + ∑' p, (cp.run QueryLog.empty) p * B p := by
        simp_rw [mul_add]; exact ENNReal.tsum_add
    _ ≤ (q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) + ((q * (c + q * M) : ℕ) : ℝ≥0∞) / 2 ^ κ := by
        gcongr
        · have hG := coupling_trace_le_collisionBound _ q hbud
          refine le_of_eq_of_le ?_ hG
          change _ = ((cp.bind fun p => op p.2 >>= fun claim => vm.verify p.1 claim).run _).toOuterMeasure _
          rw [AdaptiveComp.run_bind, PMF.toOuterMeasure_bind_apply]
        · have hcard : Fintype.card (byteOracle κ).Range = 2 ^ κ := by
            show Fintype.card (List.Vector Bool κ) = 2 ^ κ
            rw [Fintype.card_congr (Equiv.vectorEquivFin Bool κ), Fintype.card_fun,
              Fintype.card_fin, Fintype.card_bool]
          calc ∑' p, (cp.run QueryLog.empty) p * B p
              ≤ ∑' p, (cp.run QueryLog.empty) p * (((q * (c + q * M) : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
                refine ENNReal.tsum_le_tsum fun p => ?_
                by_cases hp : p ∈ (cp.run QueryLog.empty).support
                · refine mul_le_mul_right ?_ _
                  have hb := run_freshHit_le p.2 (D p.2 p.1.1) q (G2 p.1) p.2 (fun _ _ h => h)
                    (fun ⟨x, d, h0, h1, _⟩ => by rw [h0] at h1; cases h1) ?_
                  · refine hb.trans ?_
                    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_mul]
                    have H : (q - p.2.length) * (D p.2 p.1.1).card ≤ q * (c + q * M) := by
                      rcases le_or_gt p.2.length q with hl | hl
                      · exact Nat.mul_le_mul (Nat.sub_le _ _) ((hD _ _).trans (Nat.add_le_add_left
                          (Nat.mul_le_mul_right _ hl) _))
                      · rw [Nat.sub_eq_zero_of_le hl.le, zero_mul]; exact Nat.zero_le _
                    exact ENNReal.div_le_div_right (by exact_mod_cast H) _
                  · intro y hy
                    apply hbud
                    change y ∈ ((cp.bind fun p => op p.2 >>= fun claim => vm.verify p.1 claim).run _).support
                    rw [AdaptiveComp.run_bind, PMF.mem_support_bind_iff]
                    exact ⟨p, hp, hy⟩
                · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, zero_mul, zero_mul]
            _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem extractable_rom_canonical_tight (r : RomConfig κ) (n : Nat) (H₀ : List UInt8 → Digest κ) (q : Nat) :
    Extractable (romVerifier r n H₀) q
      ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) + ((q * (r.capWidth + q * r.maxArity) : ℕ) : ℝ≥0∞) / 2 ^ κ) :=
  extractable_of_collision_or_freshHit _ q _ _ (r.extract n) r.mentioned r.mentioned_card
    fun _ _ _ _ hsuf hpre hok _ hix hne =>
      extract_consistent_or_bad r n hsuf hpre hok (mem_zip_val hix) (Ne.symm hne)

theorem extract_bound_le (κ q c M : Nat) :
    (q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) + ((q * (c + q * M) : ℕ) : ℝ≥0∞) / 2 ^ κ ≤
      ((q + c : ℝ≥0∞) ^ 2 * (M + 1)) / 2 ^ κ := by
  have h1 : (q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) ≤ ((q * q : ℕ) : ℝ≥0∞) / 2 ^ κ := by
    rw [Nat.cast_mul]
    exact ENNReal.div_le_div (mul_le_mul_right tsub_le_self _)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  refine (add_le_add h1 le_rfl).trans ?_
  rw [ENNReal.div_add_div_same, ← Nat.cast_add]
  have h2 : q * q + q * (c + q * M) ≤ (q + c) ^ 2 * (M + 1) := by
    have e : (q + c) ^ 2 * (M + 1) = q * q + q * (c + q * M) + (q * c + c * c + 2 * q * c * M + c * c * M) := by
      ring
    omega
  have h3 : ((q + c : ℝ≥0∞) ^ 2 * (M + 1)) = (((q + c) ^ 2 * (M + 1) : ℕ) : ℝ≥0∞) := by push_cast; ring
  rw [h3]
  exact ENNReal.div_le_div_right (by exact_mod_cast h2) _

/-- **Extractability** (book, Lemma "MT is extractable"), direct construction,
for the canonical verifier, with the bound of `Security.lean`'s
`extractable_rom`: error at most `(q + capWidth)²·(maxArity + 1)/2^κ`. -/
theorem extractable_rom_canonical (r : RomConfig κ) (n : Nat) (H₀ : List UInt8 → Digest κ) (q : Nat) :
    Extractable (romVerifier r n H₀) q (((q + r.capWidth : ℝ≥0∞) ^ 2 * (r.maxArity + 1)) / 2 ^ κ) :=
  (extractable_rom_canonical_tight r n H₀ q).mono (extract_bound_le κ q r.capWidth r.maxArity)

/-- **Multi-extractability** (book, Lemmas "MT is multi-extractable" and "…
across configurations") for two commitments under the canonical verifiers:
`multi_extractable_rom` applied to `extractable_rom_canonical`. -/
theorem multi_extractable_rom_canonical (r₁ r₂ : RomConfig κ) (n₁ n₂ : Nat) (H₀ : List UInt8 → Digest κ)
    (q : Nat) :
    ∃ E₁ E₂, ∀ (S : Type) (commitPhase : AdaptiveComp (byteOracle κ) ((List (Digest κ) × List (Digest κ)) × S))
      (openPhase₁ : S → AdaptiveComp (byteOracle κ) (Claim (instanceFor (r₁.at H₀) n₁)))
      (openPhase₂ : S → AdaptiveComp (byteOracle κ) (Claim (instanceFor (r₂.at H₀) n₂))),
      AdaptiveComp.QueryBudget
        (commitPhase >>= fun p => openPhase₁ p.2 >>= fun cl => (romVerifier r₁ n₁ H₀).verify p.1.1 cl) q →
      AdaptiveComp.QueryBudget
        (commitPhase >>= fun p => openPhase₂ p.2 >>= fun cl => (romVerifier r₂ n₂ H₀).verify p.1.2 cl) q →
      extractionGame (romVerifier r₁ n₁ H₀) (commitPhase.bind fun p => .ret (p.1.1, p.2)) openPhase₁ E₁ true +
        extractionGame (romVerifier r₂ n₂ H₀) (commitPhase.bind fun p => .ret (p.1.2, p.2)) openPhase₂ E₂ true ≤
        ((q + r₁.capWidth : ℝ≥0∞) ^ 2 * (r₁.maxArity + 1)) / 2 ^ κ +
          ((q + r₂.capWidth : ℝ≥0∞) ^ 2 * (r₂.maxArity + 1)) / 2 ^ κ :=
  multi_extractable_rom r₁ r₂ n₁ n₂ (romVerifier r₁ n₁ H₀) (romVerifier r₂ n₂ H₀) q _ _
    (extractable_rom_canonical r₁ n₁ H₀ q) (extractable_rom_canonical r₂ n₂ H₀ q)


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

theorem extract_eq_layers (r : RomConfig κ) (n : Nat) (L : DLog κ) (cap : List (Digest κ)) :
    (r.extractLayers n L (r.shape (r.carry n)) n (cap.map some)).head? =
      some (r.extractUp n L (r.shape (r.carry n)) n (cap.map some)) := by
  cases h : r.shape (r.carry n) with
  | nil => rfl
  | cons e rest => obtain ⟨j, a, b⟩ := e; rfl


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
