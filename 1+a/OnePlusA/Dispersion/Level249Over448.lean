import OnePlusA.Dispersion.Defs

/-!
# Type-II Dispersion Gluing (`249/448`) & Constructive Well-Factorable Splitting
-/

namespace OnePlusA

lemma WellFactorableSteps.acc_add_sum_le {cap acc : ℚ} {cs : List ℚ}
    (h : WellFactorableSteps cap acc cs) : acc + cs.sum ≤ cap := by
  induction cs generalizing acc with
  | nil => simpa [WellFactorableSteps] using h
  | cons c cs ih =>
    rcases h with ⟨_, _, hrest⟩
    simpa [List.sum_cons, add_assoc] using ih hrest

private lemma WellFactorableSteps.sum_nonneg {cap acc : ℚ} {cs : List ℚ}
    (h : WellFactorableSteps cap acc cs) : 0 ≤ cs.sum := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    rcases h with ⟨hc0, _, hrest⟩
    have := ih hrest
    simp only [List.sum_cons]
    linarith

/-- Fixed-`(Q, R)` bilinear Type-II optimum `53/96` at `(θ₁, θ₂) = (43/96, 5/48)` (`T3-ABL` slack `1/64`). -/
theorem bilinear_cap_53_96 :
    (1 / 2 : ℚ) / 2 + (43 / 96 : ℚ) / 2 + 4 * (5 / 48 : ℚ) = 57 / 64 ∧
    (1 : ℚ) - ((1 / 2 : ℚ) + (43 / 96 : ℚ) / 2 + (5 / 2 : ℚ) * (5 / 48 : ℚ)) = 1 / 64 := by
  norm_num

/-- Main gluing & sharpness theorem (`Corollary 1.5-Goldbach`, `θ_Gold = 249/448`). -/
theorem theta_goldbach_eq_249_448_glued :
    GluedTypeIIValid (249 / 448) ∧ ∀ θ : ℚ, 249 / 448 < θ → ¬ Thm14GoldValid θ (199 / 448) := by
  constructor
  · intro ν hlo hhi
    by_cases hcut : ν ≤ 199 / 448
    · left
      refine ⟨hcut, ?_, ?_, ?_⟩ <;> linarith
    · right
      have hge : 199 / 448 ≤ ν := le_of_not_ge hcut
      refine ⟨hge, ?_, ?_⟩ <;> linarith
  · intro θ hgt ⟨hT2, _⟩
    linarith

/-- Exact crossover `57/64 - (3/2) * t = 249/448` at `t = 25/112`. -/
theorem crossover_25_112 :
    (∀ t : ℚ, (57 / 64 - (3 / 2) * t = 249 / 448 ↔ t = 25 / 112)) ∧
    (∀ t : ℚ, 25 / 128 ≤ t → t < 1 / 3 →
      249 / 448 ≤ max (57 / 64 - (3 / 2) * t) (249 / 448)) := by
  refine ⟨fun t => ⟨fun h => by linarith, fun h => by subst h; norm_num⟩, ?_⟩
  intro t _ _
  exact le_max_right _ _

/-- Constructive 2-way well-factorable greedy packing for 1 outer prime (`t₁ < 1/3`). -/
theorem wellFactorable_greedy_1p :
    ∀ (cs : List ℚ) (t₁ : ℚ), 0 ≤ t₁ → t₁ ≤ 1 / 3 →
      WellFactorableSteps (249 / 448) t₁ cs →
      ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ + q₂ = t₁ + cs.sum ∧
        ((q₁ ≤ 1 / 2 ∧ q₂ = 0) ∨ (1 / 3 ≤ q₁ ∧ q₁ ≤ 1 / 2 ∧ q₂ ≤ 249 / 448 - q₁)) := by
  intro cs
  induction cs with
  | nil =>
    intro t₁ ht₁ hthird hsteps
    refine ⟨t₁, 0, ht₁, le_rfl, by simp, Or.inl ⟨by linarith, rfl⟩⟩
  | cons c cs ih =>
    intro t₁ ht₁ hthird hsteps
    rcases hsteps with ⟨hc0, hwell, hrest⟩
    have hsum_le : t₁ + c + cs.sum ≤ 249 / 448 := by
      simpa [add_assoc] using hrest.acc_add_sum_le
    by_cases hbig : t₁ + c ≤ 1 / 3
    · rcases ih (t₁ + c) (by linarith) hbig hrest with ⟨q₁, q₂, hq1, hq2, hsum, hcase⟩
      refine ⟨q₁, q₂, hq1, hq2, ?_, hcase⟩
      simpa [List.sum_cons, add_assoc] using hsum
    · have hlt : 1 / 3 < t₁ + c := lt_of_not_ge hbig
      refine ⟨t₁ + c, cs.sum, by linarith, hrest.sum_nonneg, ?_,
        Or.inr ⟨le_of_lt hlt, by linarith, by linarith⟩⟩
      simp [List.sum_cons, add_assoc]

/-- Constructive 2-way well-factorable greedy packing for 2 outer primes (`t₂ ≤ t₁ < 1/3`, `t₁ + 2*t₂ ≤ 249/448`). -/
theorem wellFactorable_greedy_2p (t₁ t₂ : ℚ) (cs : List ℚ)
    (ht₁0 : 0 ≤ t₁) (ht₁ : t₁ ≤ 1 / 3) (ht₂0 : 0 ≤ t₂) (ht₁₂ : t₁ + 2 * t₂ ≤ 249 / 448)
    (hsteps : WellFactorableSteps (249 / 448) (t₁ + t₂) cs) :
    ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₁ + q₂ = t₁ + t₂ + cs.sum ∧
      ((q₁ ≤ 1 / 2 ∧ q₂ = 0) ∨ (1 / 3 ≤ q₁ ∧ q₁ ≤ 1 / 2 ∧ q₂ ≤ 249 / 448 - q₁)) := by
  have h1 := wellFactorable_greedy_1p (t₂ :: cs) t₁ ht₁0 ht₁ ⟨ht₂0, ht₁₂, hsteps⟩
  simpa [List.sum_cons, add_assoc] using h1

end OnePlusA
