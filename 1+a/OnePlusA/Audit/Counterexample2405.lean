import OnePlusA.Audit.Defs

/-!
# Explicit Finite 7-Prime Counterexample to `arXiv:2405.05727v4 Lemma 2.1(iii)`
-/

namespace OnePlusA

private lemma mem_subsetSums_replicate {n : ℕ} {x s : ℚ}
    (hs : s ∈ subsetSums (List.replicate n x)) :
    ∃ k : ℕ, k ≤ n ∧ s = (k : ℚ) * x := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero, subsetSums, List.mem_singleton] at hs
    exact ⟨0, le_rfl, by simp [hs]⟩
  | succ n ih =>
    simp only [List.replicate_succ, subsetSums, List.mem_append, List.mem_map] at hs
    rcases hs with htail | ⟨t, ht, rfl⟩
    · rcases ih htail with ⟨k, hk, rfl⟩
      exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
    · rcases ih ht with ⟨k, hk, rfl⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      push_cast
      ring

/-- Explicit finite refutation of `arXiv:2405.05727v4 Lemma 2.1(iii)`. -/
theorem runbo_li_lemma_2_1_iii_counterexample :
    let u : ℚ := 100 / 1149
    let θ_claim := runboLiClaimedLevel (21 / 200) u
    θ_claim = 273929 / 459600 ∧
    (69 / 1000 : ℚ) < u ∧
    (1 / 2 : ℚ) < cexTuple.sum ∧
    cexTuple.sum = 519 / 1000 ∧
    dWellStrictList θ_claim 0 cexTuple ∧
    (21 / 200 + 3 * (69 / 1000) < θ_claim) ∧
    (21 / 200 + 2 * (69 / 1000) + 3 * (69 / 1000) < θ_claim) ∧
    (21 / 200 + 4 * (69 / 1000) + 3 * (69 / 1000) < θ_claim) ∧
    criticalIntervalLo θ_claim = 44129 / 229800 ∧
    criticalIntervalHi θ_claim = 541609 / 2757600 ∧
    (∀ s ∈ subsetSums cexTuple,
      ¬ (criticalIntervalLo θ_claim ≤ s ∧ s ≤ criticalIntervalHi θ_claim)) := by
  dsimp only
  simp only [runboLiClaimedLevel, cexTuple, criticalIntervalLo, criticalIntervalHi,
    List.sum_cons, List.sum_nil]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · simp [dWellStrictList]
    norm_num
  · intro s hs
    have hs' : s ∈ subsetSums ((21 / 200 : ℚ) :: List.replicate 6 (69 / 1000 : ℚ)) := hs
    simp only [subsetSums, List.mem_append, List.mem_map] at hs'
    rcases hs' with htail | ⟨t, ht, rfl⟩
    · rcases mem_subsetSums_replicate htail with ⟨k, hk, rfl⟩
      rcases le_or_gt k 2 with hk2 | hk3
      · have hk2q : (k : ℚ) ≤ 2 := by exact_mod_cast hk2
        intro ⟨hlo, _⟩; linarith
      · have hk3q : (3 : ℚ) ≤ k := by exact_mod_cast hk3
        intro ⟨_, hhi⟩; linarith
    · rcases mem_subsetSums_replicate ht with ⟨k, hk, rfl⟩
      rcases le_or_gt k 1 with hk1 | hk2
      · have hk1q : (k : ℚ) ≤ 1 := by exact_mod_cast hk1
        intro ⟨hlo, _⟩; linarith
      · have hk2q : (2 : ℚ) ≤ k := by exact_mod_cast hk2
        intro ⟨_, hhi⟩; linarith

end OnePlusA
