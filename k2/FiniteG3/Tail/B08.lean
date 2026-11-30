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

namespace FiniteG3.Tail.B08

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 1292196 1826917 11896817 := by
  have c00 : primeCount 1292196 1333522 = 2915 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1292196 ≤ 1333522)
      (fun _ hp hq => PrimeBase.complete (by decide : 1333522 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 1292196 1333522 1136850 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 65) ≤ (1292196 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 1292196 = 6)
  have c01 : primeCount 1333522 1376170 = 3008 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1333522 ≤ 1376170)
      (fun _ hp hq => PrimeBase.complete (by decide : 1376170 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 1333522 1376170 1155072 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 64) ≤ (1333522 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 1333522 = 6)
  have c02 : primeCount 1376170 1420182 = 3103 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1376170 ≤ 1420182)
      (fun _ hp hq => PrimeBase.complete (by decide : 1420182 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 1376170 1420182 1172934 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 63) ≤ (1376170 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 1376170 = 6)
  have c03 : primeCount 1420182 1450000 = 2128 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1420182 ≤ 1450000)
      (fun _ hp hq => PrimeBase.complete (by decide : 1450000 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 1420182 1450000 791616 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 62) ≤ (1420182 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 1420182 = 6)
  have c04 : primeCount 1450000 1465601 = 1115 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1450000 ≤ 1465601)
      (fun _ hp hq => PrimeBase.complete (by decide : 1465601 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 1450000 1465601 345650 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 62) ≤ (1450000 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 1450000 = 5)
  have c05 : primeCount 1465601 1512473 = 3319 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1465601 ≤ 1512473)
      (fun _ hp hq => PrimeBase.complete (by decide : 1512473 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 1465601 1512473 1012295 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 61) ≤ (1465601 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 1465601 = 5)
  have c06 : primeCount 1512473 1560844 = 3367 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1512473 ≤ 1560844)
      (fun _ hp hq => PrimeBase.complete (by decide : 1560844 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 1512473 1560844 1010100 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 60) ≤ (1512473 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 1512473 = 5)
  have c07 : primeCount 1560844 1610762 = 3470 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1560844 ≤ 1610762)
      (fun _ hp hq => PrimeBase.complete (by decide : 1610762 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 1560844 1610762 1023650 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 59) ≤ (1560844 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 1560844 = 5)
  have c08 : primeCount 1610762 1662276 = 3585 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1610762 ≤ 1662276)
      (fun _ hp hq => PrimeBase.complete (by decide : 1662276 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 1610762 1662276 1039650 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 58) ≤ (1610762 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 1610762 = 5)
  have c09 : primeCount 1662276 1715438 = 3717 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1662276 ≤ 1715438)
      (fun _ hp hq => PrimeBase.complete (by decide : 1715438 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 1662276 1715438 1059345 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 57) ≤ (1662276 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 1662276 = 5)
  have c10 : primeCount 1715438 1770301 = 3791 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1715438 ≤ 1770301)
      (fun _ hp hq => PrimeBase.complete (by decide : 1770301 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 1715438 1770301 1061480 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 56) ≤ (1715438 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 1715438 = 5)
  have c11 : primeCount 1770301 1826917 = 3957 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1770301 ≤ 1826917)
      (fun _ hp hq => PrimeBase.complete (by decide : 1826917 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 1770301 1826917 1088175 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 55) ≤ (1770301 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 1770301 = 5)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B08
