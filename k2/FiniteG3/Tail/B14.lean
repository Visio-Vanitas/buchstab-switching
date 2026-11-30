import FiniteG3.Budget
import FiniteG3.PrimeBase

/-!
# Segmented tail charges

Exact interval prime counts weighted by the geometric capacities.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Tail.B14

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 9651943 10000000 47762 := by
  have c00 : primeCount 9651943 9690098 = 2380 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 9651943 ≤ 9690098)
      (fun _ hp hq => PrimeBase.complete (by decide : 9690098 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 9651943 9690098 9520 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 2) ≤ (9651943 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 9651943 = 2)
  have c01 : primeCount 9690098 9952242 = 16208 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 9690098 ≤ 9952242)
      (fun _ hp hq => PrimeBase.complete (by decide : 9952242 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 9690098 9952242 32416 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 1) ≤ (9690098 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 9690098 = 2)
  have c02 : primeCount 9952242 10000000 = 2913 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 9952242 ≤ 10000000)
      (fun _ hp hq => PrimeBase.complete (by decide : 10000000 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 9952242 10000000 5826 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 1) ≤ (9952242 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 9952242 = 2)
  exact (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02))

end FiniteG3.Tail.B14
