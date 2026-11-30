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

namespace FiniteG3.Tail.B10

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 2582911 3651742 8972952 := by
  have c00 : primeCount 2582911 2665516 = 5612 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2582911 ≤ 2665516)
      (fun _ hp hq => PrimeBase.complete (by decide : 2665516 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 2582911 2665516 965264 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 43) ≤ (2582911 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 2582911 = 4)
  have c01 : primeCount 2665516 2750763 = 5711 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2665516 ≤ 2750763)
      (fun _ hp hq => PrimeBase.complete (by decide : 2750763 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 2665516 2750763 959448 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 42) ≤ (2665516 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 2665516 = 4)
  have c02 : primeCount 2750763 2838736 = 5993 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2750763 ≤ 2838736)
      (fun _ hp hq => PrimeBase.complete (by decide : 2838736 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 2750763 2838736 982852 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 41) ≤ (2750763 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 2750763 = 4)
  have c03 : primeCount 2838736 2900000 = 4074 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2838736 ≤ 2900000)
      (fun _ hp hq => PrimeBase.complete (by decide : 2900000 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 2838736 2900000 651840 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 40) ≤ (2838736 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 2838736 = 4)
  have c04 : primeCount 2900000 2929523 = 1979 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2900000 ≤ 2929523)
      (fun _ hp hq => PrimeBase.complete (by decide : 2929523 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 2900000 2929523 237480 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 40) ≤ (2900000 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 2900000 = 3)
  have c05 : primeCount 2929523 3023214 = 6270 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 2929523 ≤ 3023214)
      (fun _ hp hq => PrimeBase.complete (by decide : 3023214 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 2929523 3023214 733590 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 39) ≤ (2929523 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 2929523 = 3)
  have c06 : primeCount 3023214 3119900 = 6481 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3023214 ≤ 3119900)
      (fun _ hp hq => PrimeBase.complete (by decide : 3119900 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 3023214 3119900 738834 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 38) ≤ (3023214 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 3023214 = 3)
  have c07 : primeCount 3119900 3219679 = 6710 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3119900 ≤ 3219679)
      (fun _ hp hq => PrimeBase.complete (by decide : 3219679 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 3119900 3219679 744810 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 37) ≤ (3119900 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 3119900 = 3)
  have c08 : primeCount 3219679 3322649 = 6862 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3219679 ≤ 3322649)
      (fun _ hp hq => PrimeBase.complete (by decide : 3322649 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 3219679 3322649 741096 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 36) ≤ (3219679 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 3219679 = 3)
  have c09 : primeCount 3322649 3428912 = 7074 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3322649 ≤ 3428912)
      (fun _ hp hq => PrimeBase.complete (by decide : 3428912 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 3322649 3428912 742770 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 35) ≤ (3322649 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 3322649 = 3)
  have c10 : primeCount 3428912 3538573 = 7183 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3428912 ≤ 3538573)
      (fun _ hp hq => PrimeBase.complete (by decide : 3538573 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 3428912 3538573 732666 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 34) ≤ (3428912 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 3428912 = 3)
  have c11 : primeCount 3538573 3651742 = 7498 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3538573 ≤ 3651742)
      (fun _ hp hq => PrimeBase.complete (by decide : 3651742 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 3538573 3651742 742302 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 33) ≤ (3538573 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 3538573 = 3)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B10
