import BuchstabSwitchingK2.FiniteSlabs.FiniteSlabTheorem
import ChenRay.Ray.AssemblyK2

/-!
# v3.0 all-even `1 + 2` with the ChenRay ray above `log N = 200`

- `[4, 4·10^18)`: `External.SmallEvenPremise`.
- `log N < 200`: the fine finite slab.
  * Phase A (this file): the existing `[4·10^18, 10^1600]` theorem, via
    `N < e^200 < e^3684 < 10^1600`.
  * Phase B: after the pruning in `scripts/v3_prune_plan.py`, a chunks 01–14 theorem on
    `[42.83, 204]`.
- `log N ≥ 200`: `ChenRay.chen_above_200_pure_grh`. This is the ray on `[200, 3684]`, Coarse on
  `[3684, 57600]` and `TailPureGRH` above `10^25000`.

The statement gains the ChenRay premise bundle `ChenRay.Ray.RayPremises`.
-/

set_option autoImplicit false

open scoped ArithmeticFunction.Omega

namespace BuchstabSwitchingK2

theorem lt_ten_pow_1600_of_log_lt_200 {N : ℕ} (hN : 0 < N) (h : Real.log N < 200) :
    N ≤ 10 ^ 1600 := by
  have h1 : (N : ℝ) < Real.exp 3684 := by
    rw [← Real.log_lt_iff_lt_exp (by exact_mod_cast hN)]; linarith
  have h2 : (N : ℝ) < (10 : ℝ) ^ 1600 := h1.trans FiniteSlabs.exp_3684_lt_ten_pow_1600
  exact_mod_cast h2.le

/-- **v3.0 all-even `1 + 2`.** GRH, the small-even verification, and the ChenRay numerical
premises (`RayPremises`: Schoenfeld-1976-under-RH prime sums and exact prime tables). -/
theorem all_even_one_plus_two_chenray
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hSmall : External.SmallEvenPremise)
    (hR : ChenRay.Ray.RayPremises) :
    AllEvenPrimePlusAlmostPrime 2 := by
  intro N h4 hEven
  by_cases hlt : N < External.finiteCutoff
  · rcases hSmall N hEven h4 hlt with ⟨p, q, hp, hq, hpq⟩
    refine ⟨p, q, hp, hq.pos, hpq.symm, ?_⟩
    rw [ArithmeticFunction.cardFactors_apply_prime hq]
    decide
  · have h4e18 : 4 * 10 ^ 18 ≤ N := Nat.le_of_not_lt hlt
    by_cases h200 : Real.log N < 200
    · -- Phase A; phase B swaps this for the chunks 01–14 theorem on `[42.83, 204]`.
      exact FiniteSlabs.chen_4e18_to_1e1600_pure_grh hGRH N h4e18
        (lt_ten_pow_1600_of_log_lt_200 (by omega) h200) hEven
    · obtain ⟨p, m, hp, hm, hN, hΩ⟩ :=
        ChenRay.chen_above_200_pure_grh hGRH hR N hEven (not_lt.mp h200)
      exact ⟨p, m, hp, hm, hN, by simpa [ArithmeticFunction.cardFactors_apply, omegaMult] using hΩ⟩

end BuchstabSwitchingK2
