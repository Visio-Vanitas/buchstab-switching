import BuchstabSwitchingK2.AllEvenOnePlusTwo
import FiniteG3.Main

/-!
# All-even `1 + 3` under pure Dirichlet GRH, with no finite-verification premise

Every even `N ≥ 4` is `p + m` with `p` prime, `0 < m` and `Ω m ≤ 3`, assuming only
`External.DirichletLNonvanishingRightOfHalf`.

* For `N ≥ 4 * 10^18` this is the pure-GRH `1 + 2` theorem `chen_above_4e18_pure_grh`.
* For `4 ≤ N < 4 * 10^18` it is the unconditional finite certificate
  `FiniteG3.finiteGoldbachThree`, valid for every even `N ≤ 25910617308802087430`.

The two ranges overlap, so the external premise `External.SmallEvenPremise` (the numerical
verification of binary Goldbach below `4 * 10^18`) is not used.

## Attribution

* `N ≥ 4 * 10^18`: the pure-GRH `1 + 2` theorem of this repository (`k2/`).
* `N ≤ 25910617308802087430`: the library `FiniteG3`, a kernel-checked certificate in the
  finite-table framework of `CGandGameEngineLearner/goldbach-proofs` (RFC1); see the header of
  `FiniteG3/Main.lean`.
* The certificate and this assembly file were contributed by GitHub user `SomeoneKong`
  (2026-11-30).
-/

set_option autoImplicit false

open scoped ArithmeticFunction.Omega

namespace BuchstabSwitchingK2

/-- Unconditional: every even `4 ≤ N ≤ 25910617308802087430` is a prime plus an integer `m ≥ 2`
with at most three prime factors counted with multiplicity. -/
theorem finite_one_plus_three (N : ℕ) (hN : 4 ≤ N) (hEven : Even N)
    (hle : N ≤ 25910617308802087430) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 3 := by
  obtain ⟨p, hp, h2, h3⟩ := FiniteG3.finiteGoldbachThree N hN hEven hle
  refine ⟨p, N - p, hp, by omega, by omega, ?_⟩
  rw [ArithmeticFunction.cardFactors_apply]
  exact h3

/-- **All-even `1 + 3` under pure Dirichlet GRH**, with no finite-verification premise. -/
theorem all_even_one_plus_three_pure_grh
    (hGRH : External.DirichletLNonvanishingRightOfHalf) :
    AllEvenPrimePlusAlmostPrime 3 := by
  intro N hN hEven
  by_cases hbig : 4 * 10 ^ 18 ≤ N
  · obtain ⟨p, m, hp, hm, hsum, hΩ⟩ := chen_above_4e18_pure_grh hGRH N hbig hEven
    exact ⟨p, m, hp, hm, hsum, hΩ.trans (by norm_num)⟩
  · exact finite_one_plus_three N hN hEven
      ((Nat.lt_of_not_ge hbig).le.trans (by norm_num))

end BuchstabSwitchingK2
