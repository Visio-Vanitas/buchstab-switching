import ChallengeOnePlusACoreDefs
import ChallengeOnePlusADispDefs
import ChallengeOnePlusAAuditDefs
import ChallengeOnePlusAData
import ChallengeOnePlusAPremises

/-!
# Standalone Comparator Challenge Specification for `OnePlusA` (`X34`)

All definitions imported from verbatim copies of `OnePlusA` leaf definition modules;
target theorems mirror `OnePlusA.Main` statements verbatim with proofs left blank (`sorry`).
-/

namespace OnePlusA

theorem bilinear_cap_53_96 :
    (1 / 2 : ℚ) / 2 + (43 / 96 : ℚ) / 2 + 4 * (5 / 48 : ℚ) = 57 / 64 ∧
    (1 : ℚ) - ((1 / 2 : ℚ) + (43 / 96 : ℚ) / 2 + (5 / 2 : ℚ) * (5 / 48 : ℚ)) = 1 / 64 := by
  sorry

theorem theta_goldbach_eq_249_448_glued :
    GluedTypeIIValid (249 / 448) ∧ ∀ θ : ℚ, 249 / 448 < θ → ¬ Thm14GoldValid θ (199 / 448) := by
  sorry

theorem crossover_25_112 :
    (∀ t : ℚ, (57 / 64 - (3 / 2) * t = 249 / 448 ↔ t = 25 / 112)) ∧
    (∀ t : ℚ, 25 / 128 ≤ t → t < 1 / 3 →
      249 / 448 ≤ max (57 / 64 - (3 / 2) * t) (249 / 448)) := by
  sorry

theorem wellFactorable_greedy_1p :
    ∀ (cs : List ℚ) (t₁ : ℚ), 0 ≤ t₁ → t₁ ≤ 1 / 3 →
      WellFactorableSteps (249 / 448) t₁ cs →
      ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ + q₂ = t₁ + cs.sum ∧
        ((q₁ ≤ 1 / 2 ∧ q₂ = 0) ∨ (1 / 3 ≤ q₁ ∧ q₁ ≤ 1 / 2 ∧ q₂ ≤ 249 / 448 - q₁)) := by
  sorry

theorem wellFactorable_greedy_2p (t₁ t₂ : ℚ) (cs : List ℚ)
    (ht₁0 : 0 ≤ t₁) (ht₁ : t₁ ≤ 1 / 3) (ht₂0 : 0 ≤ t₂) (ht₁₂ : t₁ + 2 * t₂ ≤ 249 / 448)
    (hsteps : WellFactorableSteps (249 / 448) (t₁ + t₂) cs) :
    ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ + q₂ = t₁ + t₂ + cs.sum ∧
      ((q₁ ≤ 1 / 2 ∧ q₂ = 0) ∨ (1 / 3 ≤ q₁ ∧ q₁ ≤ 1 / 2 ∧ q₂ ≤ 249 / 448 - q₁)) := by
  sorry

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
  sorry

theorem finite_partition_d12_d1a
    (N : ℕ) (_hEven : Even N) (hN : 4 ≤ N)
    (a ε : ℝ) (ha_lo : 3 / 2 < a) (ha_hi : a < 2)
    (heps : 0 < ε) (heps_hi : ε < (a - 1) / (3 * a)) :
    let τ := (a - 1) / a - ε
    (D12Count N : ℝ) ≤
      (D1aCount a N : ℝ) + (G3CoreCount N τ ε : ℝ) + (EEndCount N τ ε : ℝ) +
        1 + (Nat.sqrt N : ℝ) + (N : ℝ) ^ (1 - a * ε / (a - 1)) +
        (N.primeFactors.card : ℝ) := by
  sorry

theorem d12_pairA_ge_2p248215
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2248215 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D12Count N : ℝ) := by
  sorry

theorem d12_pairB_ge_2p266532
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (2266532 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D12Count N : ℝ) := by
  sorry

theorem d1a_1p717_pos_density
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (1071 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1717 / 1000 : ℝ) N : ℝ) := by
  sorry

theorem even_eventually_prime_add_unbalanced_1p717
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p r q : ℕ, p.Prime ∧ q.Prime ∧ (r = 1 ∨ r.Prime) ∧
        (r : ℝ) ≤ (q : ℝ) ^ ((717 : ℝ) / 1000) ∧ N = p + r * q := by
  sorry

theorem d1a_1p718_raw_pos_density
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (7917 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1718 / 1000 : ℝ) N : ℝ) := by
  sorry

theorem d1a_1p754_classical_pos_density
    {C2_twin : ℝ} {S : ℚ → ℚ → Fin 15 → ℕ → ℝ}
    (hExt : External.AsymptoticPremises C2_twin S pairACert_eff.term pairBCert_eff.term pairBCert_raw.term) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (7276 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1754 / 1000 : ℝ) N : ℝ) := by
  sorry

theorem effective_1p717_of_grh
    {C2_twin : ℝ} (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hEff : External.EffectiveGRHPremise C2_twin) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (1071 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1717 / 1000) N : ℝ) := by
  sorry

end OnePlusA
