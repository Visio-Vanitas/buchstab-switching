import BuchstabSwitchingK2.AllEvenOnePlusTwo
import BuchstabSwitchingK2.FiniteG4.FiniteRoughFourFourteen

/-!
# All-even `1 + 4` under pure Dirichlet GRH, with no finite-verification premise

Every even `N ≥ 4` is `p + m` with `p` prime, `0 < m` and `Ω m ≤ 4`, assuming only
`External.DirichletLNonvanishingRightOfHalf`.

* For `N ≥ 4 * 10^18` this is the pure-GRH `1 + 2` theorem `chen_above_4e18_pure_grh`.
* For `4 ≤ N < 4 * 10^18` it is the unconditional finite-table weighted sieve
  `GoldbachWeightedWheel.integerBounds`, a kernel-checked certificate valid for every even
  `N ≤ 17 * 40000^4 = 4.352 * 10^19`.

The two ranges overlap, so the external premise `External.SmallEvenPremise` (the numerical
verification of binary Goldbach below `4 * 10^18`) is not used.

## Attribution

* `N ≥ 4 * 10^18`: the pure-GRH `1 + 2` theorem of this repository (`k2/`).
* `N ≤ 17 * 40000^4`: `BuchstabSwitchingK2.FiniteG4.FiniteRoughFourFourteen`, a certificate in the
  finite-table framework of `CGandGameEngineLearner/goldbach-proofs` (RFC1, task split 4, FR-9017);
  see the header of that file.
* This assembly file was contributed by GitHub user `SomeoneKong` (2026-11-30).
-/

set_option autoImplicit false

open scoped ArithmeticFunction.Omega

namespace BuchstabSwitchingK2

/-- Unconditional: every even `4 ≤ N ≤ 17 * 40000^4` is a prime plus an integer `m ≥ 2` with
at most four prime factors counted with multiplicity. -/
theorem finite_one_plus_four (N : ℕ) (hN : 4 ≤ N) (hEven : Even N) (hle : N ≤ 17 * 40000 ^ 4) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 4 := by
  have h14 : N ≤ 17 * 40000 ^ 14 := hle.trans (by norm_num)
  obtain ⟨p, hp, h2, -, h4⟩ := GoldbachWeightedWheel.integerBounds N hN hEven h14
  refine ⟨p, N - p, hp, by omega, by omega, ?_⟩
  rw [ArithmeticFunction.cardFactors_apply]
  exact h4 hle

/-- **All-even `1 + 4` under pure Dirichlet GRH**, with no finite-verification premise. -/
theorem all_even_one_plus_four_pure_grh
    (hGRH : External.DirichletLNonvanishingRightOfHalf) :
    AllEvenPrimePlusAlmostPrime 4 := by
  intro N hN hEven
  by_cases hbig : 4 * 10 ^ 18 ≤ N
  · obtain ⟨p, m, hp, hm, hsum, hΩ⟩ := chen_above_4e18_pure_grh hGRH N hbig hEven
    exact ⟨p, m, hp, hm, hsum, hΩ.trans (by norm_num)⟩
  · exact finite_one_plus_four N hN hEven
      ((Nat.lt_of_not_ge hbig).le.trans (by norm_num))

end BuchstabSwitchingK2
