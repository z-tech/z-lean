import VectorCommitment.Instances.ArkMc.Security

/-! # The canonical random-oracle verifier

`Security.lean`'s statements quantify over every faithful `VerifierModel`.
Faithfulness fixes a verifier's value under every total oracle but not which
queries it makes, and the random-oracle proofs read the verification's hash
inputs off the lazy oracle's log, so binding and extractability are stated for
the canonical verifier: the spec's verification
(`Tree.lean`) with every level hash replaced by one oracle query of exactly the
bytes `romLevel` hashes.

The verification is written once over an arbitrary monad (`verifyUpM`); a
monad morphism commutes with it (`verifyUpM_hom`). Two instances matter:

* `evalAt H : AdaptiveComp → Id` gives back the pure verification of `r.at H`
  (`romVerifier`'s `faithful`);
* `evalLog L : AdaptiveComp → Option` answers from a log only; a finished
  lazy run's final log answers every query of the run (`evalLog_of_run`).
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability
open scoped ENNReal

variable {α β : Type} {κ : Nat}

/-! ## Verification over a monad -/

section Monadic

variable {m : Type → Type} [Monad m]

/-- `verifyBlocks`, with the level hash in a monad. -/
def verifyBlocksM (hash : Sep → List α → m α) (sep : Nat → Nat → Sep) :
    Nat → List (List (Option α)) → List α → m (Option (List (Option α) × List α))
  | _, [], s => pure (some ([], s))
  | i, b :: bs, s =>
    if b.any Option.isSome then
      match fill b s with
      | none => pure none
      | some r =>
        hash (sep i r.1.length) r.1 >>= fun d =>
          verifyBlocksM hash sep (i + 1) bs r.2 >>= fun t =>
            pure (t.map fun t => (some d :: t.1, t.2))
    else
      verifyBlocksM hash sep (i + 1) bs s >>= fun t => pure (t.map fun t => (none :: t.1, t.2))

/-- `stepVerify`, with the level hash in a monad. -/
def stepVerifyM (a : Nat) (hash : Sep → List α → m α) (sep : Nat → Nat → Sep) (carry : Bool)
    (p : List (Option α)) (s : List α) : m (Option (List (Option α))) :=
  verifyBlocksM hash sep 0 (split a carry p).1 s >>= fun o =>
    pure (o.bind fun r => if r.2 = [] then some (r.1 ++ (split a carry p).2) else none)

/-- `verifyUp`, over a plan whose levels are described by `β` (an arity and a
hash each); `sp j i k` is the separator of vertex `(j, i)` with `k` children. -/
def verifyUpM (arity : β → Nat) (hash : β → Sep → List α → m α) (sp : Nat → Nat → Nat → Sep) :
    List (Nat × β × Bool) → List (Option α) → List (List α) → m (Option (List (Option α)))
  | [], p, [] => pure (some p)
  | (j, L, b) :: rest, p, s :: ss =>
    stepVerifyM (arity L) (hash L) (sp j) b p s >>= fun o =>
      match o with
      | none => pure none
      | some p' => verifyUpM arity hash sp rest p' ss
  | [], _, _ :: _ => pure none
  | _ :: _, _, [] => pure none

end Monadic

/-! ## Monad morphisms commute with the verification -/

section Hom

variable {m n : Type → Type} [Monad m] [Monad n] (F : ∀ {γ : Type}, m γ → n γ)
  (hpure : ∀ {γ : Type} (a : γ), F (pure a : m γ) = pure a)
  (hbind : ∀ {γ δ : Type} (x : m γ) (f : γ → m δ), F (x >>= f) = F x >>= fun a => F (f a))
include hpure hbind

theorem verifyBlocksM_hom (hash : Sep → List α → m α) (sep : Nat → Nat → Sep) :
    ∀ (i : Nat) (bs : List (List (Option α))) (s : List α),
      F (verifyBlocksM hash sep i bs s) = verifyBlocksM (fun s cs => F (hash s cs)) sep i bs s
  | i, [], s => by simp only [verifyBlocksM, hpure]
  | i, b :: bs, s => by
    simp only [verifyBlocksM]
    split_ifs
    · split
      · simp only [hpure]
      · simp only [hbind, hpure, verifyBlocksM_hom hash sep (i + 1) bs]
    · simp only [hbind, hpure, verifyBlocksM_hom hash sep (i + 1) bs]

theorem stepVerifyM_hom (a : Nat) (hash : Sep → List α → m α) (sep : Nat → Nat → Sep) (carry : Bool)
    (p : List (Option α)) (s : List α) :
    F (stepVerifyM a hash sep carry p s) = stepVerifyM a (fun s cs => F (hash s cs)) sep carry p s := by
  simp only [stepVerifyM, hbind, hpure, verifyBlocksM_hom F hpure hbind]

theorem verifyUpM_hom (arity : β → Nat) (hash : β → Sep → List α → m α) (sp : Nat → Nat → Nat → Sep) :
    ∀ (plan : List (Nat × β × Bool)) (p : List (Option α)) (ss : List (List α)),
      F (verifyUpM arity hash sp plan p ss) = verifyUpM arity (fun L s cs => F (hash L s cs)) sp plan p ss
  | [], p, [] => by simp only [verifyUpM, hpure]
  | [], p, _ :: _ => by simp only [verifyUpM, hpure]
  | _ :: _, p, [] => by simp only [verifyUpM, hpure]
  | (j, L, b) :: rest, p, s :: ss => by
    simp only [verifyUpM, hbind, stepVerifyM_hom F hpure hbind]
    congr 1
    funext o
    cases o with
    | none => simp only [hpure]
    | some p' => exact verifyUpM_hom arity hash sp rest p' ss

end Hom

/-! ## The `Id` instance is the pure verification -/

theorem verifyBlocksM_id (L : Level α) (sep : Nat → Nat → Sep) :
    ∀ (i : Nat) (bs : List (List (Option α))) (s : List α),
      (verifyBlocksM (m := _root_.Id) (fun s cs => pure (L.hash s cs)) sep i bs s) = verifyBlocks L sep i bs s
  | i, [], s => rfl
  | i, b :: bs, s => by
    simp only [verifyBlocksM, verifyBlocks]
    split_ifs
    · cases fill b s with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        rw [← verifyBlocksM_id L sep (i + 1) bs r.2]
        rfl
    · rw [← verifyBlocksM_id L sep (i + 1) bs s]
      rfl

theorem stepVerifyM_id (L : Level α) (sep : Nat → Nat → Sep) (carry : Bool)
    (p : List (Option α)) (s : List α) :
    (stepVerifyM (m := _root_.Id) L.arity (fun s cs => pure (L.hash s cs)) sep carry p s) =
      stepVerify L sep carry p s := by
  simp only [stepVerifyM, stepVerify, verifyBlocksM_id]
  rfl

/-! ## The random-oracle configuration's shape -/

/-- The bytes `romLevel` hashes for a vertex with separator `s` and children `cs`
at a level of arity `a`. -/
def RomConfig.bytes (r : RomConfig κ) (a : Nat) (s : Sep) (cs : List (Digest κ)) : List UInt8 :=
  s.bytes ++ (cs.map r.enc).flatten ++ List.replicate ((a - cs.length) * r.width) 0

theorem RomConfig.romLevel_hash (r : RomConfig κ) (H : List UInt8 → Digest κ) (a : Nat) (s : Sep)
    (cs : List (Digest κ)) : (romLevel r.enc r.width H a).hash s cs = H (r.bytes a s cs) := rfl

/-- The plan of `r.at H` without its hashers: `(level number, arity, carry bit)`,
bottom level first. -/
def RomConfig.shape (r : RomConfig κ) (carry : List Bool) : List (Nat × Nat × Bool) :=
  ((List.range r.arities.length).zip (r.arities.zip carry)).reverse

theorem RomConfig.plan_at (r : RomConfig κ) (H : List UInt8 → Digest κ) (carry : List Bool) :
    (r.at H).plan carry =
      (r.shape carry).map fun e => (e.1, romLevel r.enc r.width H e.2.1, e.2.2) := by
  simp only [Config.plan, RomConfig.shape, RomConfig.at, Config.depth, List.length_map,
    List.zip_map_left, List.zip_map_right, List.map_reverse]
  rfl

/-- The separator function of `r` for messages of `n` symbols. -/
def RomConfig.sp (r : RomConfig κ) (n : Nat) : Nat → Nat → Nat → Sep :=
  fun j i k => ⟨r.pid, r.sid, n, j, i, k⟩

theorem verifyUpM_id_at (r : RomConfig κ) (H : List UInt8 → Digest κ) (n : Nat) :
    ∀ (sh : List (Nat × Nat × Bool)) (p : List (Option (Digest κ))) (ss : List (List (Digest κ))),
      (verifyUpM (m := _root_.Id) id (fun a s cs => pure (H (r.bytes a s cs))) (r.sp n) sh p ss) =
        verifyUp (r.at H) n (sh.map fun e => (e.1, romLevel r.enc r.width H e.2.1, e.2.2)) p ss
  | [], p, [] => rfl
  | [], p, _ :: _ => rfl
  | _ :: _, p, [] => rfl
  | (j, a, b) :: rest, p, s :: ss => by
    simp only [verifyUpM, List.map_cons, verifyUp, id]
    have := stepVerifyM_id (romLevel r.enc r.width H a) ((r.at H).sep n j) b p s
    change (stepVerifyM (m := _root_.Id) a (fun s cs => pure (H (r.bytes a s cs))) (r.sp n j) b p s) = _ at this
    erw [this]
    cases stepVerify (romLevel r.enc r.width H a) ((r.at H).sep n j) b p s with
    | none => rfl
    | some p' => exact verifyUpM_id_at r H n rest p' ss

/-- A fixed oracle, used only to read off oracle-independent facts. -/
def zeroOracle (κ : Nat) : List UInt8 → Digest κ := fun _ => List.Vector.replicate κ false

/-- Validity of the shape for `n` (it depends on the arities only). -/
def RomConfig.valid (r : RomConfig κ) (n : Nat) : Bool := (r.at (zeroOracle κ)).valid n

theorem RomConfig.valid_at (r : RomConfig κ) (H : List UInt8 → Digest κ) (n : Nat) :
    (r.at H).valid n = r.valid n := by
  simp only [RomConfig.valid, Config.valid, Config.topWidth, RomConfig.plan_at, List.foldl_map]
  simp only [RomConfig.at, Config.depth, List.length_map, List.all_map, romLevel, Function.comp_def]
  rfl

/-! ## The canonical check over a monad -/

section Check

variable {m : Type → Type} [Monad m]

/-- The contract's check (`checkBatch` of `(r.at H, n)`) with level hash `hash a s cs`
(`a` the level's arity). -/
def romCheckM (r : RomConfig κ) (n : Nat) (hash : Nat → Sep → List (Digest κ) → m (Digest κ))
    (cap : List (Digest κ)) (qs : List Nat) (vs : List (Digest κ)) (pf : List (List (Digest κ))) :
    m Bool :=
  if qs.isEmpty then pure vs.isEmpty
  else if (r.valid n && !qs.isEmpty && qs.Pairwise (· < ·) && qs.all (· < n) &&
      vs.length == qs.length) = true then
    verifyUpM id hash (r.sp n) (r.shape (r.carry n)) (initial n qs vs) pf >>= fun o =>
      pure (match o with
        | some top => capMatches top cap
        | none => false)
  else pure false

theorem romCheckM_hom {m n' : Type → Type} [Monad m] [Monad n'] (F : ∀ {γ : Type}, m γ → n' γ)
    (hpure : ∀ {γ : Type} (a : γ), F (pure a : m γ) = pure a)
    (hbind : ∀ {γ δ : Type} (x : m γ) (f : γ → m δ), F (x >>= f) = F x >>= fun a => F (f a))
    (r : RomConfig κ) (n : Nat) (hash : Nat → Sep → List (Digest κ) → m (Digest κ))
    (cap : List (Digest κ)) (qs : List Nat) (vs : List (Digest κ)) (pf : List (List (Digest κ))) :
    F (romCheckM r n hash cap qs vs pf) = romCheckM r n (fun a s cs => F (hash a s cs)) cap qs vs pf := by
  unfold romCheckM
  split_ifs
  · exact hpure _
  · rw [hbind, verifyUpM_hom F hpure hbind]
    congr 1
    funext o
    exact hpure _
  · exact hpure _

end Check

/-! ## Answering from a log -/

namespace AdaptiveComp

variable {σ : OracleSpec} {γ δ : Type}

/-- Run a query program answering from the log `L` only; `none` if a query is
not in `L`. -/
def evalLog (L : QueryLog σ) : AdaptiveComp σ γ → Option γ
  | .ret a => some a
  | .call x k => (L.lookup x).bind fun y => evalLog L (k y)

theorem evalLog_pure (L : QueryLog σ) (a : γ) : evalLog L (pure a : AdaptiveComp σ γ) = pure a := rfl

theorem evalLog_bind (L : QueryLog σ) (c : AdaptiveComp σ γ) (f : γ → AdaptiveComp σ δ) :
    evalLog L (c >>= f) = evalLog L c >>= fun a => evalLog L (f a) := by
  induction c with
  | ret a => rfl
  | call x k ih =>
    change ((L.lookup x).bind fun y => evalLog L ((k y).bind f)) = _
    simp only [evalLog]
    cases L.lookup x with
    | none => rfl
    | some y => exact ih y

theorem evalAt_pure (H : σ.Domain → σ.Range) (a : γ) :
    evalAt H (pure a : AdaptiveComp σ γ) = (pure a : _root_.Id γ) := rfl

theorem evalAt_bind' (H : σ.Domain → σ.Range) (c : AdaptiveComp σ γ) (f : γ → AdaptiveComp σ δ) :
    evalAt H (c >>= f) = ((evalAt H c : _root_.Id γ) >>= fun a => evalAt H (f a)) :=
  VCContract.evalAt_bind H c f

theorem lookup_append_of_lookup {L : QueryLog σ} {d : σ.Domain} {r : σ.Range} {x : σ.Domain}
    {y : σ.Range} (hd : L.lookup d = none) (h : L.lookup x = some y) :
    (L.append d r).lookup x = some y := by
  have hne : d ≠ x := by
    rintro rfl; rw [hd] at h; cases h
  simp only [QueryLog.lookup, QueryLog.append, List.find?_cons] at h ⊢
  simp [hne, h]

theorem lookup_append_self (L : QueryLog σ) (d : σ.Domain) (r : σ.Range) :
    (L.append d r).lookup d = some r := by
  simp [QueryLog.lookup, QueryLog.append]

/-- A finished lazy run: the final log extends the starting one, and answers
every query of the run with the run's answers. -/
theorem evalLog_of_run (c : AdaptiveComp σ γ) :
    ∀ (L₀ : QueryLog σ) (p : γ × QueryLog σ), p ∈ (c.run L₀).support →
      evalLog p.2 c = some p.1 ∧ ∀ x y, L₀.lookup x = some y → p.2.lookup x = some y := by
  induction c with
  | ret a =>
    intro L₀ p hp
    simp only [_root_.AdaptiveComp.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, fun _ _ h => h⟩
  | call d k ih =>
    intro L₀ p hp
    rw [_root_.AdaptiveComp.run] at hp
    cases hlk : L₀.lookup d with
    | some r =>
      rw [hlk] at hp
      obtain ⟨h1, h2⟩ := ih r L₀ p hp
      refine ⟨?_, h2⟩
      simp only [evalLog, h2 d r hlk, Option.bind_some, h1]
    | none =>
      rw [hlk] at hp
      simp only [PMF.support_bind, Set.mem_iUnion] at hp
      obtain ⟨r, _, hpr⟩ := hp
      obtain ⟨h1, h2⟩ := ih r (L₀.append d r) p hpr
      refine ⟨?_, fun x y hxy => h2 x y (lookup_append_of_lookup hlk hxy)⟩
      simp only [evalLog, h2 d r (lookup_append_self L₀ d r), Option.bind_some, h1]

/-- An oracle that agrees with the log. -/
def Agrees (H : σ.Domain → σ.Range) (L : QueryLog σ) : Prop := ∀ x y, L.lookup x = some y → H x = y

/-- The log, extended by the default answer. -/
def logOracle (L : QueryLog σ) : σ.Domain → σ.Range := fun x => (L.lookup x).getD default

theorem logOracle_agrees (L : QueryLog σ) : Agrees (logOracle L) L := by
  intro x y h; simp [logOracle, h]

theorem evalAt_of_evalLog {L : QueryLog σ} {H : σ.Domain → σ.Range} (hH : Agrees H L) :
    ∀ (c : AdaptiveComp σ γ) {a : γ}, evalLog L c = some a → evalAt H c = a
  | .ret a, a', h => by cases h; rfl
  | .call x k, a, h => by
    simp only [evalLog, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, h⟩ := h
    change evalAt H (k (H x)) = a
    rw [hH x y hy]
    exact evalAt_of_evalLog hH (k y) h

end AdaptiveComp

/-! ## The canonical verifier -/

/-- The canonical verification program: the contract's check with each level
hash replaced by one query of the bytes `romLevel` hashes. -/
def romVerify (r : RomConfig κ) (n : Nat) (cap : List (Digest κ)) (qs : List Nat)
    (vs : List (Digest κ)) (pf : List (List (Digest κ))) : AdaptiveComp (byteOracle κ) Bool :=
  romCheckM r n (fun a s cs => AdaptiveComp.query (r.bytes a s cs)) cap qs vs pf

/-- The pure instance of `romCheckM` is the contract's check. -/
theorem romCheckM_id (r : RomConfig κ) (n : Nat) (H : List UInt8 → Digest κ) (cap : List (Digest κ))
    (qs : List Nat) (vs : List (Digest κ)) (pf : List (List (Digest κ))) :
    (romCheckM (m := _root_.Id) r n (fun a s cs => pure (H (r.bytes a s cs))) cap qs vs pf) =
      checkBatch (r.at H, n) cap qs vs pf := by
  unfold romCheckM checkBatch
  split_ifs with h1 h2
  · rfl
  · simp only at h2 ⊢
    rw [verify, RomConfig.valid_at, h2, Bool.true_and, RomConfig.plan_at, ← verifyUpM_id_at]
    have e : (r.at H).carry = r.carry := rfl
    rw [e]
    generalize verifyUpM (m := _root_.Id) _ _ _ _ _ _ = o
    cases o <;> rfl
  · simp only at h2 ⊢
    rw [verify, RomConfig.valid_at]
    simp only [Bool.not_eq_true] at h2
    simp [h2]
    rfl

theorem evalAt_romVerify (r : RomConfig κ) (n : Nat) (H : List UInt8 → Digest κ)
    (cap : List (Digest κ)) (qs : List Nat) (vs : List (Digest κ)) (pf : List (List (Digest κ))) :
    evalAt H (romVerify r n cap qs vs pf) = checkBatch (r.at H, n) cap qs vs pf := by
  have h := romCheckM_hom (m := AdaptiveComp (byteOracle κ)) (n' := _root_.Id)
    (fun {γ} (c : AdaptiveComp (byteOracle κ) γ) => (evalAt H c : _root_.Id γ))
    (fun a => AdaptiveComp.evalAt_pure (σ := byteOracle κ) H a)
    (fun x f => AdaptiveComp.evalAt_bind' (σ := byteOracle κ) H x f)
    r n (fun a s cs => AdaptiveComp.query (r.bytes a s cs)) cap qs vs pf
  exact h.trans (romCheckM_id r n H cap qs vs pf)

/-- The log instance of the canonical verification: hash by looking up the log. -/
theorem evalLog_romVerify (r : RomConfig κ) (n : Nat) (L : QueryLog (byteOracle κ))
    (cap : List (Digest κ)) (qs : List Nat) (vs : List (Digest κ)) (pf : List (List (Digest κ))) :
    AdaptiveComp.evalLog L (romVerify r n cap qs vs pf) =
      romCheckM (m := Option) r n (fun a s cs => L.lookup (r.bytes a s cs)) cap qs vs pf := by
  refine (romCheckM_hom (m := AdaptiveComp (byteOracle κ)) (n' := Option)
    (fun {γ} (c : AdaptiveComp (byteOracle κ) γ) => AdaptiveComp.evalLog L c)
    (fun a => AdaptiveComp.evalLog_pure L a) (fun x f => AdaptiveComp.evalLog_bind L x f)
    r n (fun a s cs => AdaptiveComp.query (r.bytes a s cs)) cap qs vs pf).trans ?_
  congr 1
  funext a s cs
  change (L.lookup (r.bytes a s cs)).bind some = _
  cases L.lookup (r.bytes a s cs) <;> rfl

/-- **The canonical verifier** of `r` for messages of `n` symbols: a faithful
`VerifierModel` whose program queries the oracle on exactly the bytes each
level hash of the spec's verification hashes. -/
def romVerifier (r : RomConfig κ) (n : Nat) (H₀ : List UInt8 → Digest κ) :
    VerifierModel (instanceFor (r.at H₀) n) (byteOracle κ) where
  vkAt H := (r.at H, n)
  reference := H₀
  reference_eq := rfl
  verify cm claim := romVerify r n cm (claim.qs.val.map Fin.val) claim.answers.toList claim.proof
  faithful H cm _ := evalAt_romVerify r n H cm _ _ _

end ArkMc
