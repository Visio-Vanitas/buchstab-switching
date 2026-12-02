import ChenRay.Ray.Assembly.Seams
import ChenRay.Ray.Assembly.Premises
import BuchstabSwitchingK2.Core.MultiplicativeOmega
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Gluing the ray to k2's analytic range

* `chen_ray_of_segs`: the 45 segment theorems and `raySegs_covers` give Chen on `200 ≤ log N ≤ 3684`.
* `chen_above_200_of_parts`: the ray, k2's Coarse range (`3684 ≤ log N`, `N ≤ 10^25000`) and k2's
  `TailPureGRH` (`10^25000 ≤ N`) together give every even `N` with `log N ≥ 200`.

Both are stated over hypotheses with exactly the shapes of the k2 theorems
- `FiniteSlabs.coarse_3684_to_57600_chen_representation` (after discharging its analytic premise
  with `coarseLinearAnalyticPremise_of_grh`),
- `TailPureGRH.chen_above_1e25000_pure_grh`,

so the final wiring is a one-line application. The case split is on `log N ≤ 3684`, then on
`N ≤ 10^25000`; no numerical bridge between `log N` and powers of ten is needed.
-/

namespace ChenRay.Ray.Assembly

open BuchstabSwitchingK2
open scoped ArithmeticFunction.Omega

/-- The ray's conclusion (`omegaMult`, as in `Seg<NN>.chen`). -/
def ChenP (N : ℕ) : Prop := ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ omegaMult m ≤ 2

/-- k2's conclusion (Mathlib `Ω`, as in `AllEvenPrimePlusAlmostPrime`). -/
def ChenΩ (N : ℕ) : Prop := ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2

theorem chenΩ_of_chenP {N : ℕ} (h : ChenP N) : ChenΩ N := by
  obtain ⟨p, m, hp, hm, hN, hΩ⟩ := h
  exact ⟨p, m, hp, hm, hN, by simpa [ArithmeticFunction.cardFactors_apply, omegaMult] using hΩ⟩

/-- The ray on `[200, 3684]`, from one theorem per segment. -/
theorem chen_ray_of_segs (hs : ∀ s ∈ raySegs, Cover.SegOK ChenP s) {N : ℕ} (he : Even N)
    (h1 : (200 : ℝ) ≤ Real.log N) (h2 : Real.log N ≤ 3684) : ChenP N :=
  Cover.of_covers raySegs_covers hs he (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- **Gluing above `log N = 200`.** The ray on `[200, 3684]`, k2's Coarse range and k2's
`TailPureGRH` cover every even `N` with `log N ≥ 200`. -/
theorem chen_above_200_of_parts
    (hRay : ∀ {N : ℕ}, Even N → (200 : ℝ) ≤ Real.log N → Real.log N ≤ 3684 → ChenΩ N)
    (hCoarse : ∀ {N : ℕ}, Even N → (3684 : ℝ) ≤ Real.log N → N ≤ 10 ^ 25000 → ChenΩ N)
    (hTail : ∀ N : ℕ, 10 ^ 25000 ≤ N → Even N → ChenΩ N) :
    ∀ N : ℕ, Even N → (200 : ℝ) ≤ Real.log N → ChenΩ N := by
  intro N he h200
  by_cases hL : Real.log N ≤ 3684
  · exact hRay he h200 hL
  · by_cases hT : N ≤ 10 ^ 25000
    · exact hCoarse he (not_le.mp hL).le hT
    · exact hTail N (not_le.mp hT).le he

end ChenRay.Ray.Assembly
