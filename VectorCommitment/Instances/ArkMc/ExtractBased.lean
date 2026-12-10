import VectorCommitment.Instances.ArkMc.BasedRom
import VectorCommitment.Instances.ArkMc.Extract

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

open VCContract VectorCommitment VectorCommitment.Probability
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
  classical
  refine ⟨r.extractBased n saltBytes, fun S cp op hbud => ?_⟩
  unfold extractionGame
  set vm := romVerifierBased (m := m) r n saltBytes fixed H₀ with hvm
  let G2 : (List (Digest κ) × S) → AdaptiveComp (byteOracle κ) Bool :=
    fun v => op v.2 >>= fun claim => vm.verify v.1 claim
  let A : (List (Digest κ) × S) × QueryLog (byteOracle κ) → ℝ≥0∞ :=
    fun p => ((G2 p.1).run p.2).toOuterMeasure {x | QueryLog.hasCollision x.2}
  let B : (List (Digest κ) × S) × QueryLog (byteOracle κ) → ℝ≥0∞ :=
    fun p => ((G2 p.1).run p.2).toOuterMeasure {x | FreshHit p.2 x.2 (r.mentionedBased n p.2 p.1.1)}
  rw [PMF.bind_apply]
  calc ∑' p, (cp.run QueryLog.empty) p * _
      ≤ ∑' p, (cp.run QueryLog.empty) p * (A p + B p) := by
        refine ENNReal.tsum_le_tsum fun p => mul_le_mul_right ?_ _
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        calc _ ≤ _ := PMF.toOuterMeasure_mono _ (t := {x | QueryLog.hasCollision x.2} ∪
                {x | FreshHit p.2 x.2 (r.mentionedBased n p.2 p.1.1)}) ?_
          _ ≤ _ := MeasureTheory.measure_union_le _ _
          _ = A p + B p := by
            congr 1
            · convert og_logs (op p.1.2) (fun claim => vm.verify p.1.1 claim) _ p.2
                (fun l => QueryLog.hasCollision l) using 2
            · convert og_logs (op p.1.2) (fun claim => vm.verify p.1.1 claim) _ p.2
                (fun l => FreshHit p.2 l (r.mentionedBased n p.2 p.1.1)) using 2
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
        simp only [hvm, romVerifierBased, evalLog_romCheckBasedM] at hok
        exact extract_based_consistent_or_bad r n saltBytes hsuf hpre hok (mem_zip_val hix) (Ne.symm hne)
    _ = ∑' p, (cp.run QueryLog.empty) p * A p + ∑' p, (cp.run QueryLog.empty) p * B p := by
        simp_rw [mul_add]; exact ENNReal.tsum_add
    _ ≤ (q : ℝ≥0∞) * (q - 1) / 2 ^ (κ + 1) +
          ((q * (r.capWidth + q * r.maxArity + n) : ℕ) : ℝ≥0∞) / 2 ^ κ := by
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
              ≤ ∑' p, (cp.run QueryLog.empty) p *
                  (((q * (r.capWidth + q * r.maxArity + n) : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
                refine ENNReal.tsum_le_tsum fun p => ?_
                by_cases hp : p ∈ (cp.run QueryLog.empty).support
                · refine mul_le_mul_right ?_ _
                  have hb := run_freshHit_le p.2 (r.mentionedBased n p.2 p.1.1) q (G2 p.1) p.2
                    (fun _ _ h => h) (fun ⟨x, d, h0, h1, _⟩ => by rw [h0] at h1; cases h1) ?_
                  · refine hb.trans ?_
                    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_mul]
                    have hm := r.mentionedBased_card n p.2 p.1.1
                    have H : (q - p.2.length) * (r.mentionedBased n p.2 p.1.1).card ≤
                        q * (r.capWidth + q * r.maxArity + n) := by
                      rcases le_or_gt p.2.length q with hl | hl
                      · exact Nat.mul_le_mul (Nat.sub_le _ _) (hm.trans (Nat.add_le_add_right
                          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _) _))
                      · rw [Nat.sub_eq_zero_of_le hl.le, zero_mul]; exact Nat.zero_le _
                    exact ENNReal.div_le_div_right (by exact_mod_cast H) _
                  · intro y hy
                    apply hbud
                    change y ∈ ((cp.bind fun p => op p.2 >>= fun claim => vm.verify p.1 claim).run _).support
                    rw [AdaptiveComp.run_bind, PMF.mem_support_bind_iff]
                    exact ⟨p, hp, hy⟩
                · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, zero_mul, zero_mul]
            _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end ArkMc
