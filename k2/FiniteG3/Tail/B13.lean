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

namespace FiniteG3.Tail.B13

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 7532743 9651943 1435250 := by
  have c00 : primeCount 7532743 7773651 = 15208 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 7532743 ≤ 7773651)
      (fun _ hp hq => PrimeBase.complete (by decide : 7773651 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 7532743 7773651 273744 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 9) ≤ (7532743 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 7532743 = 2)
  have c01 : primeCount 7773651 8022263 = 15655 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 7773651 ≤ 8022263)
      (fun _ hp hq => PrimeBase.complete (by decide : 8022263 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 7773651 8022263 250480 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 8) ≤ (7773651 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 7773651 = 2)
  have c02 : primeCount 8022263 8278826 = 16099 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 8022263 ≤ 8278826)
      (fun _ hp hq => PrimeBase.complete (by decide : 8278826 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 8022263 8278826 225386 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 7) ≤ (8022263 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 8022263 = 2)
  have c03 : primeCount 8278826 8540970 = 16452 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 8278826 ≤ 8540970)
      (fun _ hp hq => PrimeBase.complete (by decide : 8540970 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 8278826 8540970 197424 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 6) ≤ (8278826 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 8278826 = 2)
  have c04 : primeCount 8540970 8543595 = 164 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 8540970 ≤ 8543595)
      (fun _ hp hq => PrimeBase.complete (by decide : 8543595 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 8540970 8543595 1968 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 6) ≤ (8540970 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 8540970 = 2)
  have c05 : primeCount 8543595 8805739 = 16473 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 8543595 ≤ 8805739)
      (fun _ hp hq => PrimeBase.complete (by decide : 8805739 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 8543595 8805739 164730 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 5) ≤ (8543595 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 8543595 = 2)
  have c06 : primeCount 8805739 8816831 = 686 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 8805739 ≤ 8816831)
      (fun _ hp hq => PrimeBase.complete (by decide : 8816831 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 8805739 8816831 6860 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 5) ≤ (8805739 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 8805739 = 2)
  have c07 : primeCount 8816831 9078975 = 16298 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 8816831 ≤ 9078975)
      (fun _ hp hq => PrimeBase.complete (by decide : 9078975 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 8816831 9078975 130384 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 4) ≤ (8816831 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 8816831 = 2)
  have c08 : primeCount 9078975 9098806 = 1241 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 9078975 ≤ 9098806)
      (fun _ hp hq => PrimeBase.complete (by decide : 9098806 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 9078975 9098806 9928 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 4) ≤ (9078975 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 9078975 = 2)
  have c09 : primeCount 9098806 9360950 = 16393 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 9098806 ≤ 9360950)
      (fun _ hp hq => PrimeBase.complete (by decide : 9360950 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 9098806 9360950 98358 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 3) ≤ (9098806 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 9098806 = 2)
  have c10 : primeCount 9360950 9389799 = 1800 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 9360950 ≤ 9389799)
      (fun _ hp hq => PrimeBase.complete (by decide : 9389799 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 9360950 9389799 10800 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 3) ≤ (9360950 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 9360950 = 2)
  have c11 : primeCount 9389799 9651943 = 16297 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 9389799 ≤ 9651943)
      (fun _ hp hq => PrimeBase.complete (by decide : 9651943 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 9389799 9651943 65188 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 2) ≤ (9389799 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 9389799 = 2)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B13
