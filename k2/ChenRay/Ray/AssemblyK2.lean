import ChenRay.Ray.Assembly.Segs
import BuchstabSwitchingK2.FiniteSlabs.CoarseLinearBridge
import BuchstabSwitchingK2.TailPureGRH.EastTrackClosure

/-!
# `ChenRay.chen_above_200_pure_grh`

The ray (`[200, 3684]`, `Assembly.Segs.chen_200_3684_pure_grh`) glued with k2's Coarse range
(`FiniteSlabs.coarse_3684_to_57600_chen_representation`, `3684 ≤ log N`, `N ≤ 10^25000`) and k2's
`TailPureGRH.chen_above_1e25000_pure_grh` (`10^25000 ≤ N`) via `Assembly.chen_above_200_of_parts`.

Not built yet: it needs `Assembly/Segs.lean` (all 45 segments, from `gen_assembly.py`) and
Coarse oleans.
-/

namespace ChenRay

open BuchstabSwitchingK2 ChenRay.Ray ChenRay.Ray.Assembly

/-- **Chen above `log N = 200`, pure GRH + explicit numerical premises.** -/
theorem chen_above_200_pure_grh (hGRH : CitedPremises.UpstreamGRHPremise) (hR : RayPremises) :
    ∀ N : ℕ, Even N → (200 : ℝ) ≤ Real.log N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ omegaMult m ≤ 2 := by
  intro N he h200
  obtain ⟨p, m, hp, hm, hN, hΩ⟩ := chen_above_200_of_parts
    (fun he h1 h2 => chen_200_3684_pure_grh hGRH hR he h1 h2)
    (fun he h1 h2 => FiniteSlabs.coarse_3684_to_57600_chen_representation hGRH
      (fun envTab envs => FiniteSlabs.coarseLinearAnalyticPremise_of_grh
        FiniteSlabs.coarseSharedGrids FiniteSlabs.coarseDpTrajs envTab envs) he h1 h2)
    (TailPureGRH.chen_above_1e25000_pure_grh hGRH) N he h200
  exact ⟨p, m, hp, hm, hN, by simpa [ArithmeticFunction.cardFactors_apply, omegaMult] using hΩ⟩

/-- The same, in k2's `Ω` form. -/
theorem chen_above_200_pure_grh_Ω (hGRH : CitedPremises.UpstreamGRHPremise) (hR : RayPremises) :
    ∀ N : ℕ, Even N → (200 : ℝ) ≤ Real.log N → ChenΩ N := fun N he h =>
  chenΩ_of_chenP (chen_above_200_pure_grh hGRH hR N he h)

end ChenRay
