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

namespace FiniteG3.Tail.B04

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 403152 527273 14122664 := by
  have c00 : primeCount 403152 414286 = 847 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 403152 ≤ 414286)
      (fun _ hp hq => PrimeBase.complete (by decide : 414286 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 403152 414286 1468698 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 102) ≤ (403152 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 403152 = 17)
  have c01 : primeCount 414286 416046 = 146 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 414286 ≤ 416046)
      (fun _ hp hq => PrimeBase.complete (by decide : 416046 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 414286 416046 238272 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 102) ≤ (414286 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 414286 = 16)
  have c02 : primeCount 416046 429352 = 1016 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 416046 ≤ 429352)
      (fun _ hp hq => PrimeBase.complete (by decide : 429352 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 416046 429352 1641856 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 101) ≤ (416046 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 416046 = 16)
  have c03 : primeCount 429352 443083 = 1086 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 429352 ≤ 443083)
      (fun _ hp hq => PrimeBase.complete (by decide : 443083 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 429352 443083 1737600 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 100) ≤ (429352 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 429352 = 16)
  have c04 : primeCount 443083 446154 = 240 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 443083 ≤ 446154)
      (fun _ hp hq => PrimeBase.complete (by decide : 446154 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 443083 446154 380160 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 99) ≤ (443083 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 443083 = 16)
  have c05 : primeCount 446154 457253 = 834 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 446154 ≤ 457253)
      (fun _ hp hq => PrimeBase.complete (by decide : 457253 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 446154 457253 1238490 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 99) ≤ (446154 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 446154 = 15)
  have c06 : primeCount 457253 471877 = 1119 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 457253 ≤ 471877)
      (fun _ hp hq => PrimeBase.complete (by decide : 471877 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 457253 471877 1644930 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 98) ≤ (457253 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 457253 = 15)
  have c07 : primeCount 471877 483334 = 886 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 471877 ≤ 483334)
      (fun _ hp hq => PrimeBase.complete (by decide : 483334 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 471877 483334 1289130 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 97) ≤ (471877 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 471877 = 15)
  have c08 : primeCount 483334 486968 = 260 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 483334 ≤ 486968)
      (fun _ hp hq => PrimeBase.complete (by decide : 486968 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 483334 486968 353080 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 97) ≤ (483334 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 483334 = 14)
  have c09 : primeCount 486968 502542 = 1202 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 486968 ≤ 502542)
      (fun _ hp hq => PrimeBase.complete (by decide : 502542 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 486968 502542 1615488 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 96) ≤ (486968 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 486968 = 14)
  have c10 : primeCount 502542 518614 = 1228 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 502542 ≤ 518614)
      (fun _ hp hq => PrimeBase.complete (by decide : 518614 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 502542 518614 1633240 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 95) ≤ (502542 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 502542 = 14)
  have c11 : primeCount 518614 527273 = 670 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 518614 ≤ 527273)
      (fun _ hp hq => PrimeBase.complete (by decide : 527273 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 518614 527273 881720 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 94) ≤ (518614 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 518614 = 14)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B04
