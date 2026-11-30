import FiniteG3.Small.All
import FiniteG3.Row17.Witness
import FiniteG3.Row19.Witness
import FiniteG3.Row23.Witness
import FiniteG3.Row181.Witness
import FiniteG3.Row29.Witness
import FiniteG3.Row37.Witness
import FiniteG3.Row41.Witness
import FiniteG3.Row43.Witness
import FiniteG3.Row31.Witness
import FiniteG3.Row47.Witness
import FiniteG3.Row53.Witness
import FiniteG3.Row67.Witness

/-!
# Finite Goldbach 1 + 3

The small cases and the positive integer Richert budgets cover the full interval.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

namespace FiniteG3.Main

theorem large (n : ℕ) (he : Even n) (hn : rowStart tableWidth ≤ n) (hN : n ≤ endpoint) : Good n := by
  obtain ⟨b, hb, hw⟩ := choose_base n he
  simp only [bases, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteG3.Row17.Witness.witness hn hN hw
  · exact FiniteG3.Row19.Witness.witness hn hN hw
  · exact FiniteG3.Row23.Witness.witness hn hN hw
  · exact FiniteG3.Row181.Witness.witness hn hN hw
  · exact FiniteG3.Row29.Witness.witness hn hN hw
  · exact FiniteG3.Row37.Witness.witness hn hN hw
  · exact FiniteG3.Row41.Witness.witness hn hN hw
  · exact FiniteG3.Row43.Witness.witness hn hN hw
  · exact FiniteG3.Row31.Witness.witness hn hN hw
  · exact FiniteG3.Row47.Witness.witness hn hN hw
  · exact FiniteG3.Row53.Witness.witness hn hN hw
  · exact FiniteG3.Row67.Witness.witness hn hN hw

end FiniteG3.Main

namespace FiniteG3

/-- Every even integer in the certified finite interval is a prime plus a number
    with at most three prime factors counted with multiplicity. -/
theorem finiteGoldbachThree :
    ∀ n : ℕ, 4 ≤ n → Even n → n ≤ 25910617308802087430 →
      ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 3 := by
  intro n hn he hN
  by_cases h : rowStart tableWidth ≤ n
  · exact Main.large n he h hN
  · exact Small.All.witness n hn he (Nat.lt_of_not_ge h)

end FiniteG3

namespace FiniteG3.Main

end FiniteG3.Main
