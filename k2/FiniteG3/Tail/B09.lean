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

namespace FiniteG3.Tail.B09

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 1826917 2582911 10482591 := by
  have c00 : primeCount 1826917 1885345 = 4061 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1826917 ≤ 1885345)
      (fun _ hp hq => PrimeBase.complete (by decide : 1885345 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 1826917 1885345 1096470 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 54) ≤ (1826917 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 1826917 = 5)
  have c01 : primeCount 1885345 1933334 = 3337 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1885345 ≤ 1933334)
      (fun _ hp hq => PrimeBase.complete (by decide : 1933334 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 1885345 1933334 884305 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 53) ≤ (1885345 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 1885345 = 5)
  have c02 : primeCount 1933334 1945641 = 855 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1933334 ≤ 1945641)
      (fun _ hp hq => PrimeBase.complete (by decide : 1945641 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 1933334 1945641 181260 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 53) ≤ (1933334 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 1933334 = 4)
  have c03 : primeCount 1945641 2007865 = 4278 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 1945641 ≤ 2007865)
      (fun _ hp hq => PrimeBase.complete (by decide : 2007865 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 1945641 2007865 889824 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 52) ≤ (1945641 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 1945641 = 4)
  have c04 : primeCount 2007865 2072079 = 4433 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2007865 ≤ 2072079)
      (fun _ hp hq => PrimeBase.complete (by decide : 2072079 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 2007865 2072079 904332 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 51) ≤ (2007865 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 2007865 = 4)
  have c05 : primeCount 2072079 2138347 = 4532 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2072079 ≤ 2138347)
      (fun _ hp hq => PrimeBase.complete (by decide : 2138347 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 2072079 2138347 906400 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 50) ≤ (2072079 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 2072079 = 4)
  have c06 : primeCount 2138347 2206735 = 4679 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2138347 ≤ 2206735)
      (fun _ hp hq => PrimeBase.complete (by decide : 2206735 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 2138347 2206735 917084 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 49) ≤ (2138347 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 2138347 = 4)
  have c07 : primeCount 2206735 2277309 = 4855 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2206735 ≤ 2277309)
      (fun _ hp hq => PrimeBase.complete (by decide : 2277309 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 2206735 2277309 932160 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 48) ≤ (2206735 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 2206735 = 4)
  have c08 : primeCount 2277309 2350141 = 4904 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2277309 ≤ 2350141)
      (fun _ hp hq => PrimeBase.complete (by decide : 2350141 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 2277309 2350141 921952 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 47) ≤ (2277309 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 2277309 = 4)
  have c09 : primeCount 2350141 2425301 = 5120 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2350141 ≤ 2425301)
      (fun _ hp hq => PrimeBase.complete (by decide : 2425301 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 2350141 2425301 942080 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 46) ≤ (2350141 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 2350141 = 4)
  have c10 : primeCount 2425301 2502866 = 5265 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2425301 ≤ 2502866)
      (fun _ hp hq => PrimeBase.complete (by decide : 2502866 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 2425301 2502866 947700 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 45) ≤ (2425301 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 2425301 = 4)
  have c11 : primeCount 2502866 2582911 = 5449 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2502866 ≤ 2582911)
      (fun _ hp hq => PrimeBase.complete (by decide : 2582911 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 2502866 2582911 959024 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 44) ≤ (2502866 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 2502866 = 4)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B09
