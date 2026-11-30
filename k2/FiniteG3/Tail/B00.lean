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

namespace FiniteG3.Tail.B00

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 170000 201692 11262103 := by
  have c00 : primeCount 170000 170589 = 52 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 170000 ≤ 170589)
      (fun _ hp hq => PrimeBase.complete (by decide : 170589 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 170000 170589 250120 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 130) ≤ (170000 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 170000 = 37)
  have c01 : primeCount 170589 172317 = 145 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 170589 ≤ 172317)
      (fun _ hp hq => PrimeBase.complete (by decide : 172317 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 170589 172317 678600 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 130) ≤ (170589 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 170589 = 36)
  have c02 : primeCount 172317 175758 = 275 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 172317 ≤ 175758)
      (fun _ hp hq => PrimeBase.complete (by decide : 175758 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 172317 175758 1277100 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 129) ≤ (172317 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 172317 = 36)
  have c03 : primeCount 175758 177828 = 175 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 175758 ≤ 177828)
      (fun _ hp hq => PrimeBase.complete (by decide : 177828 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 175758 177828 790125 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 129) ≤ (175758 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 175758 = 35)
  have c04 : primeCount 177828 181250 = 289 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 177828 ≤ 181250)
      (fun _ hp hq => PrimeBase.complete (by decide : 181250 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 177828 181250 1294720 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 128) ≤ (177828 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 177828 = 35)
  have c05 : primeCount 181250 183516 = 194 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 181250 ≤ 183516)
      (fun _ hp hq => PrimeBase.complete (by decide : 183516 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 181250 183516 844288 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 128) ≤ (181250 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 181250 = 34)
  have c06 : primeCount 183516 187097 = 298 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 183516 ≤ 187097)
      (fun _ hp hq => PrimeBase.complete (by decide : 187097 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 183516 187097 1286764 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 127) ≤ (183516 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 183516 = 34)
  have c07 : primeCount 187097 189385 = 186 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 187097 ≤ 189385)
      (fun _ hp hq => PrimeBase.complete (by decide : 189385 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 187097 189385 779526 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 127) ≤ (187097 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 187097 = 33)
  have c08 : primeCount 189385 193334 = 328 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 189385 ≤ 193334)
      (fun _ hp hq => PrimeBase.complete (by decide : 193334 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 189385 193334 1363824 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 126) ≤ (189385 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 189385 = 33)
  have c09 : primeCount 193334 195441 = 173 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 193334 ≤ 195441)
      (fun _ hp hq => PrimeBase.complete (by decide : 195441 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 193334 195441 697536 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 126) ≤ (193334 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 193334 = 32)
  have c10 : primeCount 195441 200000 = 372 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 195441 ≤ 200000)
      (fun _ hp hq => PrimeBase.complete (by decide : 200000 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 195441 200000 1488000 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 125) ≤ (195441 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 195441 = 32)
  have c11 : primeCount 200000 201692 = 132 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 200000 ≤ 201692)
      (fun _ hp hq => PrimeBase.complete (by decide : 201692 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 200000 201692 511500 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 125) ≤ (200000 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 200000 = 31)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B00
