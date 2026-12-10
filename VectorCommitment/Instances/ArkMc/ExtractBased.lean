import VectorCommitment.Instances.ArkMc.BasedRom
import VectorCommitment.Instances.ArkMc.Extract
import VectorCommitment.Properties.Probability.LazyOracle

/-! # Straightline extraction for salted trees

The extractor first extracts the leaf digests, as for an unsalted tree
(`RomConfig.extract`). For leaf `i` with extracted digest `eᵢ`, it then looks in
the commitment-time log for a query of leaf `i`'s bytes (`leafSep ‖ salt ‖
symbol`, for some symbol and salt) answered with `eᵢ`, and outputs that symbol.

An accepted opening that contradicts the extracted message gives a collision
of the final log, or a query first answered after commitment whose answer is a
digest the commitment-time log, the cap or the extracted leaves mention.
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

variable {κ m s : Nat}

/-- **The extractor of a salted tree.** -/
noncomputable def RomConfig.extractBased (r : RomConfig κ) (n : Nat)
    (saltBytes : List.Vector Bool s → List UInt8) (L : DLog κ) (cap : List (Digest κ)) :
    Vector (Vector UInt8 m) n := by
  classical
  exact Vector.ofFn fun i =>
    if h : ∃ (x : Vector UInt8 m) (ρ : List.Vector Bool s),
        (leafBytes r n saltBytes (i.val, x, ρ), (r.extract n L cap).get i) ∈ L then
      Classical.choose h
    else Vector.replicate m 0

theorem RomConfig.extractBased_spec (r : RomConfig κ) (n : Nat)
    (saltBytes : List.Vector Bool s → List UInt8) (L : DLog κ) (cap : List (Digest κ)) (i : Fin n)
    (h : ∃ (x : Vector UInt8 m) (ρ : List.Vector Bool s),
      (leafBytes r n saltBytes (i.val, x, ρ), (r.extract n L cap).get i) ∈ L) :
    ∃ ρ : List.Vector Bool s,
      (leafBytes r n saltBytes (i.val, (r.extractBased (m := m) n saltBytes L cap).get i, ρ),
        (r.extract n L cap).get i) ∈ L := by
  classical
  have e : (r.extractBased (m := m) n saltBytes L cap).get i = Classical.choose h := by
    have hget : ∀ (f : Fin n → Vector UInt8 m) (i : Fin n), (Vector.ofFn f).get i = f i :=
      fun f i => by simp [Vector.get]; rfl
    unfold RomConfig.extractBased
    rw [hget]
    simp only [h, dite_true]
  rw [e]
  exact Classical.choose_spec h

/-- The digests the commitment-time log, the cap and the extracted leaves mention. -/
noncomputable def RomConfig.mentionedBased (r : RomConfig κ) (n : Nat) (L : QueryLog (byteOracle κ))
    (cap : List (Digest κ)) : Finset (Digest κ) := by
  classical
  exact r.mentioned L cap ∪ Finset.univ.image (r.extract n L cap).get

theorem RomConfig.mentionedBased_card (r : RomConfig κ) (n : Nat) (L : QueryLog (byteOracle κ))
    (cap : List (Digest κ)) :
    (r.mentionedBased n L cap).card ≤ r.capWidth + L.length * r.maxArity + n := by
  classical
  unfold RomConfig.mentionedBased
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (r.mentioned_card L cap) ?_)
  exact Finset.card_image_le.trans (by simp)

/-- **Consistency with the extracted message, salted**: an accepting salted
verification answered from the final log `Lf`, claiming a symbol other than
the one extracted from the commitment-time log `Lc`, gives a collision in `Lf`
or a fresh hit of the mentioned digests. -/
theorem extract_based_consistent_or_bad (r : RomConfig κ) (n : Nat)
    (saltBytes : List.Vector Bool s → List UInt8) {Lc Lf : QueryLog (byteOracle κ)}
    (hsuf : Lc <:+ Lf) (hpre : ∀ x y, Lc.lookup x = some y → Lf.lookup x = some y)
    {cap : List (Digest κ)} {qs : List Nat} {xs : List (Vector UInt8 m)}
    {pf : List (List.Vector Bool s) × List (List (Digest κ))}
    (h : romCheckBasedM (M := Option) r n saltBytes (fun b => Lf.lookup b) cap qs xs pf = some true)
    {i : Fin n} {x : Vector UInt8 m} (hix : (i.val, x) ∈ qs.zip xs)
    (hne : (r.extractBased n saltBytes Lc cap).get i ≠ x) :
    QueryLog.hasCollision Lf ∨ FreshHit Lc Lf (r.mentionedBased n Lc cap) := by
  classical
  obtain ⟨ls, hc, ρ, ℓ, hℓ, hm⟩ := romCheckBasedO_at h hix
  by_cases he : (r.extract n Lc cap).get i = ℓ
  · cases hlc : Lc.lookup (leafBytes r n saltBytes (i.val, x, ρ)) with
    | none =>
      right
      refine ⟨_, ℓ, hlc, hℓ, ?_⟩
      unfold RomConfig.mentionedBased
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
    | some y =>
      have hy : y = ℓ := by
        have := hpre _ _ hlc
        rw [hℓ] at this
        exact (Option.some.inj this).symm
      have hmem : (leafBytes r n saltBytes (i.val, x, ρ), (r.extract n Lc cap).get i) ∈ Lc := by
        rw [he, ← hy]; exact lookup_mem hlc
      obtain ⟨ρ', hmem'⟩ := r.extractBased_spec n saltBytes Lc cap i ⟨x, ρ, hmem⟩
      left
      exact ⟨_, hsuf.subset hmem', _, hsuf.subset hmem, fun e => hne (leafBytes_symbol e), rfl⟩
  · have hv : AdaptiveComp.evalLog Lf (romVerify r n cap qs ls pf.2) = some true := by
      rw [evalLog_romVerify]; exact hc
    rcases extract_consistent_or_bad r n hsuf hpre hv hm he with hcol | ⟨z, d, h0, h1, hd⟩
    · exact Or.inl hcol
    · right
      refine ⟨z, d, h0, h1, ?_⟩
      unfold RomConfig.mentionedBased
      exact Finset.mem_union_left _ hd

/-- **Extractability of salted trees** (book, Lemma "MT is extractable"), for
the canonical salted verifier, against experiments of at most `q` distinct
oracle inputs: error `q(q−1)/2^(κ+1) + q·(capWidth + q·maxArity + n)/2^κ`.
The extra `n` against the unsalted bound counts the extracted leaf digests,
which a fresh leaf query must not hit. -/
theorem extractable_rom_based (r : RomConfig κ) (n : Nat) (saltBytes : List.Vector Bool s → List UInt8)
    (fixed : List.Vector Bool s) (H₀ : List UInt8 → Digest κ) (q : Nat) :
    Extractable (romVerifierBased (m := m) r n saltBytes fixed H₀) q
      ((q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) +
        ((q * (r.capWidth + q * r.maxArity + n) : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  rw [Nat.add_right_comm r.capWidth]
  refine extractable_of_collision_or_freshHit _ q (r.capWidth + n) _ (r.extractBased n saltBytes)
    (r.mentionedBased n) (fun L cm => (r.mentionedBased_card n L cm).trans (by omega))
    fun _ _ _ _ hsuf hpre hok ix hix hne => ?_
  simp only [romVerifierBased, evalLog_romCheckBasedM] at hok
  exact extract_based_consistent_or_bad r n saltBytes hsuf hpre hok (mem_zip_val hix) (Ne.symm hne)

end ArkMc
