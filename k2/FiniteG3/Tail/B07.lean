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

namespace FiniteG3.Tail.B07

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 966667 1292196 11748656 := by
  have c00 : primeCount 966667 973378 = 489 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 966667 ≤ 973378)
      (fun _ hp hq => PrimeBase.complete (by decide : 973378 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 966667 973378 293400 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 75) ≤ (966667 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 966667 = 8)
  have c01 : primeCount 973378 1004508 = 2232 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 973378 ≤ 1004508)
      (fun _ hp hq => PrimeBase.complete (by decide : 1004508 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 973378 1004508 1321344 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 74) ≤ (973378 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 973378 = 8)
  have c02 : primeCount 1004508 1036633 = 2339 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1004508 ≤ 1036633)
      (fun _ hp hq => PrimeBase.complete (by decide : 1036633 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 1004508 1036633 1365976 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 73) ≤ (1004508 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 1004508 = 8)
  have c03 : primeCount 1036633 1069786 = 2356 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1036633 ≤ 1069786)
      (fun _ hp hq => PrimeBase.complete (by decide : 1069786 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 1036633 1069786 1357056 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 72) ≤ (1036633 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 1036633 = 8)
  have c04 : primeCount 1069786 1104000 = 2472 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1069786 ≤ 1104000)
      (fun _ hp hq => PrimeBase.complete (by decide : 1104000 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 1069786 1104000 1404096 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 71) ≤ (1069786 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 1069786 = 8)
  have c05 : primeCount 1104000 1139307 = 2549 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1104000 ≤ 1139307)
      (fun _ hp hq => PrimeBase.complete (by decide : 1139307 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 1104000 1139307 1427440 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 70) ≤ (1104000 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 1104000 = 8)
  have c06 : primeCount 1139307 1150826 = 811 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1139307 ≤ 1150826)
      (fun _ hp hq => PrimeBase.complete (by decide : 1150826 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 1139307 1150826 447672 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 69) ≤ (1139307 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 1139307 = 8)
  have c07 : primeCount 1150826 1160000 = 666 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1150826 ≤ 1160000)
      (fun _ hp hq => PrimeBase.complete (by decide : 1160000 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 1150826 1160000 321678 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 69) ≤ (1150826 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 1150826 = 7)
  have c08 : primeCount 1160000 1175744 = 1142 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1160000 ≤ 1175744)
      (fun _ hp hq => PrimeBase.complete (by decide : 1175744 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 1160000 1175744 472788 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 69) ≤ (1160000 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 1160000 = 6)
  have c09 : primeCount 1175744 1213346 = 2695 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1175744 ≤ 1213346)
      (fun _ hp hq => PrimeBase.complete (by decide : 1213346 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 1175744 1213346 1099560 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 68) ≤ (1175744 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 1175744 = 6)
  have c10 : primeCount 1213346 1252150 = 2747 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1213346 ≤ 1252150)
      (fun _ hp hq => PrimeBase.complete (by decide : 1252150 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 1213346 1252150 1104294 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 67) ≤ (1213346 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 1213346 = 6)
  have c11 : primeCount 1252150 1292196 = 2862 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1252150 ≤ 1292196)
      (fun _ hp hq => PrimeBase.complete (by decide : 1292196 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 1252150 1292196 1133352 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 66) ≤ (1252150 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 1252150 = 6)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B07
