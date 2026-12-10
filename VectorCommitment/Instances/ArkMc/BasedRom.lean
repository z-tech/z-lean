import VectorCommitment.Instances.ArkMc.BindingRom
import VectorCommitment.Instances.ArkMc.Security

/-! # Salted trees in the random oracle model: the canonical verifier and binding

The canonical verifier of a salted (based) tree queries the oracle once per
opened leaf, on the bytes `leafSep ‖ salt ‖ symbol` that `romLeaf` hashes, and
then runs the canonical direct verifier (`romVerify`) on the leaf digests.

Binding: two accepted openings that disagree at a position either give equal
leaf digests for different leaf inputs, or leaf digests that disagree, and
then `log_colliding_paths` applies. Either way the log has a collision.
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {κ m s : Nat}

/-- The separator of leaf `i` of an `n`-symbol salted tree. -/
def RomConfig.leafSep (r : RomConfig κ) (n i : Nat) : Sep := ⟨r.pid, r.sid, n, r.arities.length, i, 1⟩

theorem RomConfig.sep_leaf (r : RomConfig κ) (H : List UInt8 → Digest κ) (n i : Nat) :
    (r.at H).sep n (r.at H).depth i 1 = r.leafSep n i := by
  simp [Config.sep, Config.depth, RomConfig.at, RomConfig.leafSep]

/-- The bytes `romLeaf` hashes for leaf `p.1` with symbol `p.2.1` and salt `p.2.2`. -/
def leafBytes (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (p : Nat × Vector UInt8 m × List.Vector Bool s) : List UInt8 :=
  (r.leafSep n p.1).bytes ++ saltBytes p.2.2 ++ p.2.1.toList

theorem leafBytes_symbol {r : RomConfig κ} {n : Nat} {saltBytes : List.Vector Bool s → List UInt8}
    {p p' : Nat × Vector UInt8 m × List.Vector Bool s}
    (h : leafBytes r n saltBytes p = leafBytes r n saltBytes p') : p.2.1 = p'.2.1 := by
  unfold leafBytes at h
  exact Vector.toList_inj.mp (List.append_inj_right' h (by simp))

section Generic

variable {M : Type → Type} [Monad M] {X : Type}

/-- Hash each item of a list, in order. -/
def leavesM (hash : List UInt8 → M (Digest κ)) (f : X → List UInt8) : List X → M (List (Digest κ))
  | [] => pure []
  | p :: ps => hash (f p) >>= fun d => leavesM hash f ps >>= fun ds => pure (d :: ds)

/-- The canonical salted check, over any monad. -/
def romCheckBasedM (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (hash : List UInt8 → M (Digest κ)) (cap : List (Digest κ)) (qs : List Nat)
    (xs : List (Vector UInt8 m)) (pf : List (List.Vector Bool s) × List (List (Digest κ))) : M Bool :=
  if qs.isEmpty then pure xs.isEmpty
  else if (xs.length == qs.length && pf.1.length == qs.length) = true then
    leavesM hash (leafBytes r n saltBytes) (qs.zip (xs.zip pf.1)) >>= fun ls =>
      romCheckM r n (fun a s cs => hash (r.bytes a s cs)) cap qs ls pf.2
  else pure false

variable {N : Type → Type} [Monad N] (F : ∀ {γ : Type}, M γ → N γ)
    (hpure : ∀ {γ : Type} (a : γ), F (pure a : M γ) = pure a)
    (hbind : ∀ {γ δ : Type} (x : M γ) (f : γ → M δ), F (x >>= f) = F x >>= fun a => F (f a))
include hpure hbind

theorem leavesM_hom (hash : List UInt8 → M (Digest κ)) (f : X → List UInt8) :
    ∀ l : List X, F (leavesM hash f l) = leavesM (fun b => F (hash b)) f l
  | [] => hpure _
  | p :: ps => by
    simp only [leavesM, hbind, hpure]
    congr 1; funext d
    rw [leavesM_hom hash f ps]

theorem romCheckBasedM_hom (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (hash : List UInt8 → M (Digest κ)) (cap : List (Digest κ)) (qs : List Nat)
    (xs : List (Vector UInt8 m)) (pf : List (List.Vector Bool s) × List (List (Digest κ))) :
    F (romCheckBasedM r n saltBytes hash cap qs xs pf) =
      romCheckBasedM r n saltBytes (fun b => F (hash b)) cap qs xs pf := by
  unfold romCheckBasedM
  split_ifs
  · exact hpure _
  · rw [hbind, leavesM_hom F hpure hbind]
    congr 1; funext ls
    exact romCheckM_hom F hpure hbind r n _ cap qs ls pf.2
  · exact hpure _

end Generic

theorem leavesM_id (H : List UInt8 → Digest κ) {X : Type} (f : X → List UInt8) :
    ∀ l : List X, leavesM (M := _root_.Id) (fun b => pure (H b)) f l = l.map fun p => H (f p)
  | [] => rfl
  | p :: ps => by
    change (H (f p) :: leavesM (M := _root_.Id) (fun b => pure (H b)) f ps) = _
    rw [leavesM_id H f ps]; rfl

/-- The salted key of `r` under the oracle `H`. -/
abbrev RomConfig.basedKey (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (fixed : List.Vector Bool s) (H : List UInt8 → Digest κ) :
    BasedKey (Digest κ) (Vector UInt8 m) (List.Vector Bool s) :=
  ⟨r.at H, romLeaf H saltBytes, n, fixed⟩

theorem romCheckBasedM_id (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (fixed : List.Vector Bool s) (H : List UInt8 → Digest κ) (cap : List (Digest κ)) (qs : List Nat)
    (xs : List (Vector UInt8 m)) (pf : List (List.Vector Bool s) × List (List (Digest κ))) :
    romCheckBasedM (M := _root_.Id) r n saltBytes (fun b => pure (H b)) cap qs xs pf =
      checkBased (r.basedKey n saltBytes fixed H) cap qs xs pf := by
  unfold romCheckBasedM checkBased verifyBased
  by_cases he : qs.isEmpty = true
  · simp only [he, ite_true]; rfl
  · simp only [he, Bool.false_eq_true, ite_false]
    split_ifs with hl
    · simp only [Bool.and_eq_true] at hl
      simp only [hl.1, hl.2, Bool.true_and]
      change romCheckM (m := _root_.Id) r n (fun a s cs => pure (H (r.bytes a s cs))) cap qs
        (leavesM (M := _root_.Id) (fun b => pure (H b)) (leafBytes r n saltBytes) (qs.zip (xs.zip pf.1)))
        pf.2 = _
      rw [leavesM_id, romCheckM_id]
      simp only [checkBatch, he, Bool.false_eq_true, ite_false]
      congr 1
      unfold queriedLeaves
      refine List.map_congr_left fun p _ => ?_
      simp only [romLeaf, RomConfig.sep_leaf, leafBytes]
    · simp only [Bool.and_eq_true, not_and] at hl
      by_cases h1 : (xs.length == qs.length) = true
      · have h2 := hl h1
        simp only [h1, Bool.true_and, Bool.not_eq_true] at h2 ⊢
        simp [h2]; rfl
      · simp only [Bool.not_eq_true] at h1
        simp [h1]; rfl

/-- **The canonical verifier of a salted tree**: one oracle query per opened
leaf, of exactly the bytes `romLeaf` hashes, then the canonical direct
verifier on the leaf digests. -/
def romVerifierBased (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ) :
    VerifierModel (basedInstance (r.basedKey (m := m) n saltBytes fixed H₀)) (byteOracle κ) where
  vkAt H := r.basedKey n saltBytes fixed H
  reference := H₀
  reference_eq := rfl
  verify cm claim := romCheckBasedM r n saltBytes (fun b => AdaptiveComp.query b) cm (claim.qs.val.map Fin.val)
    claim.answers.toList claim.proof
  faithful H cm claim := by
    have h := romCheckBasedM_hom (M := AdaptiveComp (byteOracle κ)) (N := _root_.Id)
      (fun {γ} (c : AdaptiveComp (byteOracle κ) γ) => (evalAt H c : _root_.Id γ))
      (fun a => AdaptiveComp.evalAt_pure (σ := byteOracle κ) H a)
      (fun x f => AdaptiveComp.evalAt_bind' (σ := byteOracle κ) H x f)
      r n saltBytes (fun b => AdaptiveComp.query b) cm (claim.qs.val.map Fin.val) claim.answers.toList claim.proof
    exact h.trans (romCheckBasedM_id r n saltBytes fixed H _ _ _ _)

theorem evalLog_query (L : QueryLog (byteOracle κ)) (x : List UInt8) :
    AdaptiveComp.evalLog L (AdaptiveComp.query x : AdaptiveComp (byteOracle κ) (Digest κ)) = L.lookup x := by
  change (L.lookup x).bind some = _
  cases L.lookup x <;> rfl

theorem evalLog_romCheckBasedM (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (L : QueryLog (byteOracle κ)) (cap : List (Digest κ)) (qs : List Nat)
    (xs : List (Vector UInt8 m)) (pf : List (List.Vector Bool s) × List (List (Digest κ))) :
    AdaptiveComp.evalLog L (romCheckBasedM r n saltBytes (fun b => AdaptiveComp.query b) cap qs xs pf) =
      romCheckBasedM (M := Option) r n saltBytes (fun b => L.lookup b) cap qs xs pf := by
  refine (romCheckBasedM_hom (M := AdaptiveComp (byteOracle κ)) (N := Option)
    (fun {γ} (c : AdaptiveComp (byteOracle κ) γ) => AdaptiveComp.evalLog L c)
    (fun a => AdaptiveComp.evalLog_pure L a) (fun x f => AdaptiveComp.evalLog_bind L x f)
    r n saltBytes (fun b => AdaptiveComp.query b) cap qs xs pf).trans ?_
  congr 1
  funext b
  exact evalLog_query L b

/-- What a log-answered hashing of a list gives, item by item. -/
theorem leavesM_some {X : Type} {h : List UInt8 → Option (Digest κ)} {f : X → List UInt8} :
    ∀ {l : List X} {ls : List (Digest κ)}, leavesM h f l = some ls →
      ls.length = l.length ∧ ∀ (k : Nat) (hk : k < l.length) (hk' : k < ls.length),
        h (f l[k]) = some ls[k]
  | [], ls, e => by
    simp only [leavesM] at e
    cases e; exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | p :: ps, ls, e => by
    simp only [leavesM] at e
    change (h (f p)).bind (fun d => (leavesM h f ps).bind fun ds => some (d :: ds)) = some ls at e
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨d, hd, ds, hds, rfl⟩ := e
    obtain ⟨hl, hk⟩ := leavesM_some hds
    refine ⟨by simp [hl], fun k hk₁ hk₂ => ?_⟩
    cases k with
    | zero => exact hd
    | succ k => exact hk k (by simpa using hk₁) (by simpa using hk₂)

/-- What a log-answered salted acceptance gives at one opened position. -/
theorem romCheckBasedO_at {r : RomConfig κ} {n : Nat} {saltBytes : List.Vector Bool s → List UInt8}
    {L : QueryLog (byteOracle κ)} {cap : List (Digest κ)} {qs : List Nat}
    {xs : List (Vector UInt8 m)} {pf : List (List.Vector Bool s) × List (List (Digest κ))}
    (h : romCheckBasedM (M := Option) r n saltBytes (fun b => L.lookup b) cap qs xs pf = some true)
    {i : Nat} {x : Vector UInt8 m} (hx : (i, x) ∈ qs.zip xs) :
    ∃ ls : List (Digest κ),
      romCheckM (m := Option) r n (fun a s cs => L.lookup (r.bytes a s cs)) cap qs ls pf.2 = some true ∧
      ∃ (salt : List.Vector Bool s) (d : Digest κ),
        L.lookup (leafBytes r n saltBytes (i, x, salt)) = some d ∧ (i, d) ∈ qs.zip ls := by
  have hne : qs.isEmpty = false := by
    cases qs with
    | nil => simp at hx
    | cons _ _ => rfl
  unfold romCheckBasedM at h
  simp only [hne, Bool.false_eq_true, ite_false] at h
  split_ifs at h with hl
  · simp only [Bool.and_eq_true, beq_iff_eq] at hl
    change (leavesM (fun b => L.lookup b) (leafBytes r n saltBytes) (qs.zip (xs.zip pf.1))).bind
      (fun ls => romCheckM (m := Option) r n (fun a s cs => L.lookup (r.bytes a s cs)) cap qs ls pf.2) =
        some true at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ls, hls, hc⟩ := h
    obtain ⟨hlen, hk⟩ := leavesM_some hls
    obtain ⟨k, hk₁, hk₂⟩ := List.mem_iff_getElem.mp hx
    have hkq : k < qs.length := by simp at hk₁; omega
    have hkx : k < xs.length := by omega
    have hkr : k < pf.1.length := by omega
    have hkl : k < (qs.zip (xs.zip pf.1)).length := by simp; omega
    have hkls : k < ls.length := by rw [hlen]; exact hkl
    simp only [List.getElem_zip, Prod.mk.injEq] at hk₂
    refine ⟨ls, hc, pf.1[k], ls[k], ?_, ?_⟩
    · have e := hk k hkl hkls
      simp only [List.getElem_zip] at e
      rw [hk₂.1, hk₂.2] at e
      exact e
    · rw [← hk₂.1]
      exact List.mem_iff_getElem.mpr ⟨k, by simp; omega, by simp⟩
  · cases h

/-- **Colliding paths, salted, in the log.** Two log-answered salted
acceptances of one commitment that disagree at a common position give a
collision of the log. -/
theorem log_colliding_paths_based (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (L : QueryLog (byteOracle κ)) (cap : List (Digest κ)) {qs₁ qs₂ : List Nat}
    {xs₁ xs₂ : List (Vector UInt8 m)} {pf₁ pf₂ : List (List.Vector Bool s) × List (List (Digest κ))}
    (h₁ : romCheckBasedM (M := Option) r n saltBytes (fun b => L.lookup b) cap qs₁ xs₁ pf₁ = some true)
    (h₂ : romCheckBasedM (M := Option) r n saltBytes (fun b => L.lookup b) cap qs₂ xs₂ pf₂ = some true)
    {i : Nat} {x y : Vector UInt8 m} (hx : (i, x) ∈ qs₁.zip xs₁) (hy : (i, y) ∈ qs₂.zip xs₂) (hxy : x ≠ y) :
    QueryLog.hasCollision L := by
  obtain ⟨ls₁, hc₁, r₁, d₁, hd₁, hm₁⟩ := romCheckBasedO_at h₁ hx
  obtain ⟨ls₂, hc₂, r₂, d₂, hd₂, hm₂⟩ := romCheckBasedO_at h₂ hy
  by_cases hd : d₁ = d₂
  · subst hd
    exact ⟨_, QueryLog.mem_of_lookup hd₁, _, QueryLog.mem_of_lookup hd₂,
      fun e => hxy (leafBytes_symbol e), rfl⟩
  · exact log_colliding_paths r n L cap hc₁ hc₂ hm₁ hm₂ hd

/-- **Binding of salted trees** (book, Lemma "MT is binding", random-oracle
bound), for the canonical salted verifier: every attack whose binding
experiment makes at most `q` distinct oracle queries wins with probability at
most `q(q-1)/2^(κ+1)`, as for unsalted trees. -/
theorem binding_rom_based (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ) (q : Nat) :
    PositionBinding (romVerifierBased (m := m) r n saltBytes fixed H₀) q
      ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1)) := by
  classical
  intro attack hbud
  refine le_trans (toOuterMeasure_true_le _ {p | QueryLog.hasCollision p.2} ?_)
    (coupling_trace_le_collisionBound _ q hbud)
  rintro ⟨v, L⟩ hp hv
  simp only at hv
  subst hv
  have h := (AdaptiveComp.evalLog_of_run _ _ _ hp).1
  simp only at h
  simp only [bindingGame, AdaptiveComp.evalLog_bind] at h
  change (AdaptiveComp.evalLog L attack).bind (fun b =>
    (AdaptiveComp.evalLog L ((romVerifierBased r n saltBytes fixed H₀).verify b.cm b.first)).bind fun f =>
    (AdaptiveComp.evalLog L ((romVerifierBased r n saltBytes fixed H₀).verify b.cm b.second)).bind fun s =>
    some (f && s && decide (b.first.disagrees b.second))) = some true at h
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨b, _, f, hf, s, hs, ⟨rfl, rfl⟩, hd⟩ := h
  simp only [romVerifierBased, evalLog_romCheckBasedM] at hf hs
  obtain ⟨i, x, y, hx, hy, hxy⟩ := hd
  exact log_colliding_paths_based r n saltBytes L b.cm hf hs (mem_zip_val hx) (mem_zip_val hy) hxy

end ArkMc
