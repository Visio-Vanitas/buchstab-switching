import ChallengeOnePlusACoreDefs
import ChallengeOnePlusADispDefs
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Isolated External Analytic Premises for `OnePlusA` (`X34`)

Mirrored verbatim in `comparator/ChallengeOnePlusAReduction.lean`.
Matches `DirichletLNonvanishingRightOfHalf` token-for-token with `k3/` and `k2/`.
-/

namespace OnePlusA.External

/-- Exact Mathlib-only GRH statement (`lsernau/grh-lean` / `k3/` / `k2/`). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- Admissibility hypotheses for `Wu (2008) Lemma 2.2` and `T1 Lemma 2.2(i)`. -/
def WuAdmissible (k1 k2 : ℚ) : Prop :=
  1 / 18 ≤ k1 ∧ k1 < k2 ∧ 3 * k1 + k2 < 1 / 2 ∧ 3 * k1 - k2 < 1 / 6 ∧
  k2 < 25 / 128 ∧ 25 / 128 < 1 / 2 - 3 * k1 ∧ 1 / 2 - 3 * k1 < 1 / 3

/-- Validated Euler twin-prime constant `C₂ ∈ [0.66016153, 0.66016187]`. -/
structure C2TwinPremise (C2_twin : ℝ) : Prop where
  c2_pos : 0 < C2_twin
  c2_lo : (0.660161 : ℝ) ≤ C2_twin

/-- Abstract indicator asserting that the well-factorable moving-residue Goldbach
distribution level `θ` holds via `ABL (2021) Theorem 6` + `Theorem 1.4-Goldbach`. -/
def ABLGoldbachLevelPremise (θ : ℚ) : Prop :=
  GluedTypeIIValid θ

/-- Clean (`H = h = 0`) 15-term `Wu (2008) Lemma 2.2` lower bound for `4 * D_{1,2}(N)`. -/
def Wu15TermDecompositionPremise (C2_twin : ℝ) (S : ℚ → ℚ → Fin 15 → ℕ → ℝ) : Prop :=
  ∀ k1 k2 : ℚ, WuAdmissible k1 k2 → ∀ η : ℝ, 0 < η →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      3 * S k1 k2 0 N + S k1 k2 1 N - 2 * S k1 k2 2 N -
        S k1 k2 3 N - S k1 k2 4 N - S k1 k2 5 N - S k1 k2 6 N +
        S k1 k2 7 N + S k1 k2 8 N + S k1 k2 9 N -
        2 * S k1 k2 10 N - S k1 k2 11 N - S k1 k2 12 N - S k1 k2 13 N - S k1 k2 14 N -
        η * chenMainScale C2_twin N ≤ 4 * (D12Count N : ℝ)

/-- Asymptotic term-by-term enclosures for `(k1, k2)` matching `certify_x34_thm14_goldbach_d12.py`. -/
def PairTermBoundsPremise (C2_twin : ℝ) (S : ℚ → ℚ → Fin 15 → ℕ → ℝ)
    (k1 k2 : ℚ) (terms : Fin 15 → ℚ) : Prop :=
  ABLGoldbachLevelPremise (249 / 448) →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ((terms 0 : ℝ) - η) * chenMainScale C2_twin N ≤ S k1 k2 0 N ∧
      ((terms 1 : ℝ) - η) * chenMainScale C2_twin N ≤ S k1 k2 1 N ∧
      S k1 k2 2 N ≤ ((terms 2 : ℝ) + η) * chenMainScale C2_twin N ∧
      S k1 k2 3 N ≤ ((terms 3 : ℝ) + η) * chenMainScale C2_twin N ∧
      S k1 k2 4 N ≤ ((terms 4 : ℝ) + η) * chenMainScale C2_twin N ∧
      S k1 k2 5 N ≤ ((terms 5 : ℝ) + η) * chenMainScale C2_twin N ∧
      S k1 k2 6 N ≤ ((terms 6 : ℝ) + η) * chenMainScale C2_twin N ∧
      ((terms 7 : ℝ) - η) * chenMainScale C2_twin N ≤ S k1 k2 7 N ∧
      ((terms 8 : ℝ) - η) * chenMainScale C2_twin N ≤ S k1 k2 8 N ∧
      ((terms 9 : ℝ) - η) * chenMainScale C2_twin N ≤ S k1 k2 9 N ∧
      S k1 k2 10 N ≤ ((terms 10 : ℝ) + η) * chenMainScale C2_twin N ∧
      S k1 k2 11 N ≤ ((terms 11 : ℝ) + η) * chenMainScale C2_twin N ∧
      S k1 k2 12 N ≤ ((terms 12 : ℝ) + η) * chenMainScale C2_twin N ∧
      S k1 k2 13 N ≤ ((terms 13 : ℝ) + η) * chenMainScale C2_twin N ∧
      S k1 k2 14 N ≤ ((terms 14 : ℝ) + η) * chenMainScale C2_twin N

/-- Pan–Ding `WEH(1/2)` (`BV-New`) unconditional endpoint bound for `E_end(N; τ, ε)`. -/
def PanDingEndpointPremise (C2_twin : ℝ) : Prop :=
  ∀ a ε η : ℝ, 3 / 2 < a → a < 2 → 0 < ε → ε < min (1 / 10) ((a - 1) / (3 * a)) → 0 < η →
    let τ := (a - 1) / a - ε
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (EEndCount N τ ε : ℝ) ≤ ((9 : ℝ) * ε * Real.log ((1 - τ) / τ) + η) * chenMainScale C2_twin N

/-- Switched semiprime upper bound `G_3°(N; τ, ε) ≤ (K_hi log((1 - τ)/τ) + η) Θ(N)`. -/
def G3UpperPremise (C2_twin K_hi : ℝ) : Prop :=
  ∀ τ ε η : ℝ, 1 / 3 < τ → τ < 1 / 2 → 0 < ε → ε < 1 / 10 → 0 < η →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (G3CoreCount N τ ε : ℝ) ≤ (K_hi * Real.log ((1 - τ) / τ) + η) * chenMainScale C2_twin N

/-- Unconditional premise bundle for `X34 Theorem 4.1` (`D_{1,2}` Pair A/B & `D_{1,a}` under `K₁`, `K_raw`, `K=8`). -/
structure AsymptoticPremises (C2_twin : ℝ) (S : ℚ → ℚ → Fin 15 → ℕ → ℝ)
    (pairA_terms_eff pairB_terms_eff pairB_terms_raw : Fin 15 → ℚ) : Prop where
  c2_ok : C2TwinPremise C2_twin
  wu_decomp : Wu15TermDecompositionPremise C2_twin S
  pairA_eff_bounds : PairTermBoundsPremise C2_twin S (100 / 1149) (50 / 309) pairA_terms_eff
  pairB_eff_bounds : PairTermBoundsPremise C2_twin S (2 / 25) (5 / 32) pairB_terms_eff
  pairB_raw_bounds : PairTermBoundsPremise C2_twin S (2 / 25) (5 / 32) pairB_terms_raw
  endpoint_bound : PanDingEndpointPremise C2_twin
  g3_eff_bound : G3UpperPremise C2_twin (6808808 / 1000000 : ℚ)
  g3_raw_bound : G3UpperPremise C2_twin (6812694 / 1000000 : ℚ)
  g3_class_bound : G3UpperPremise C2_twin (8 : ℚ)

/-- Effectivity premise (`Rule 0.5`): GRH yields an explicit effective threshold `N₀`. -/
structure EffectiveGRHPremise (C2_twin : ℝ) : Prop where
  effective_1p717 :
    DirichletLNonvanishingRightOfHalf →
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (1071 / 1000000 : ℝ) * chenMainScale C2_twin N ≤ (D1aCount (1717 / 1000) N : ℝ)

end OnePlusA.External
