import VectorCommitment.Instances.ArkMc.Rom.ExtractDescent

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
extracted trapdoor (`extract_opening`, in `ExtractOpening.lean`, with the
trapdoor the extracted layers `RomConfig.extractLayers` and the opening
`trapdoorOpen`). The trapdoor must
be the extracted tree, not the message re-hashed: `openProof` of the extracted
message under an oracle agreeing with the log can differ from the accepted
proof (`Counterexample.opening_ne_openProof`).
-/
namespace ArkMc

open VCContract VectorCommitment VectorCommitment.Probability LazyOracle
open scoped ENNReal

variable {κ : Nat}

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

end ArkMc
