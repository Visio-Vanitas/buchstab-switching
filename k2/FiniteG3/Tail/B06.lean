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

namespace FiniteG3.Tail.B06

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 710498 966667 14217593 := by
  have c00 : primeCount 710498 725000 = 1078 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 710498 ≤ 725000)
      (fun _ hp hq => PrimeBase.complete (by decide : 725000 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 710498 725000 996072 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 84) ≤ (710498 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 710498 = 11)
  have c01 : primeCount 725000 733221 = 602 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 725000 ≤ 733221)
      (fun _ hp hq => PrimeBase.complete (by decide : 733221 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 725000 733221 505680 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 84) ≤ (725000 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 725000 = 10)
  have c02 : primeCount 733221 756670 = 1713 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 733221 ≤ 756670)
      (fun _ hp hq => PrimeBase.complete (by decide : 756670 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 733221 756670 1421790 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 83) ≤ (733221 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 733221 = 10)
  have c03 : primeCount 756670 780869 = 1794 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 756670 ≤ 780869)
      (fun _ hp hq => PrimeBase.complete (by decide : 780869 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 756670 780869 1471080 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 82) ≤ (756670 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 756670 = 10)
  have c04 : primeCount 780869 805843 = 1859 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 780869 ≤ 805843)
      (fun _ hp hq => PrimeBase.complete (by decide : 805843 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 780869 805843 1505790 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 81) ≤ (780869 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 780869 = 10)
  have c05 : primeCount 805843 828572 = 1672 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 805843 ≤ 828572)
      (fun _ hp hq => PrimeBase.complete (by decide : 828572 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 805843 828572 1337600 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 80) ≤ (805843 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 805843 = 10)
  have c06 : primeCount 828572 831615 = 222 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 828572 ≤ 831615)
      (fun _ hp hq => PrimeBase.complete (by decide : 831615 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 828572 831615 159840 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 80) ≤ (828572 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 828572 = 9)
  have c07 : primeCount 831615 858211 = 1934 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 831615 ≤ 858211)
      (fun _ hp hq => PrimeBase.complete (by decide : 858211 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 831615 858211 1375074 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 79) ≤ (831615 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 831615 = 9)
  have c08 : primeCount 858211 885658 = 2019 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 858211 ≤ 885658)
      (fun _ hp hq => PrimeBase.complete (by decide : 885658 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 858211 885658 1417338 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 78) ≤ (858211 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 858211 = 9)
  have c09 : primeCount 885658 913982 = 2060 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 885658 ≤ 913982)
      (fun _ hp hq => PrimeBase.complete (by decide : 913982 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 885658 913982 1427580 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 77) ≤ (885658 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 885658 = 9)
  have c10 : primeCount 913982 943213 = 2136 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 913982 ≤ 943213)
      (fun _ hp hq => PrimeBase.complete (by decide : 943213 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 913982 943213 1461024 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 76) ≤ (913982 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 913982 = 9)
  have c11 : primeCount 943213 966667 = 1687 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 943213 ≤ 966667)
      (fun _ hp hq => PrimeBase.complete (by decide : 966667 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 943213 966667 1138725 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 75) ≤ (943213 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 943213 = 9)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B06
