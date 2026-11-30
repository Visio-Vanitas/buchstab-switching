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

namespace FiniteG3.Tail.B12

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 5327979 7532743 4713190 := by
  have c00 : primeCount 5327979 5498376 = 10978 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 5327979 ≤ 5498376)
      (fun _ hp hq => PrimeBase.complete (by decide : 5498376 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 5327979 5498376 658680 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 20) ≤ (5327979 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 5327979 = 3)
  have c01 : primeCount 5498376 5674222 = 11238 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 5498376 ≤ 5674222)
      (fun _ hp hq => PrimeBase.complete (by decide : 5674222 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 5498376 5674222 640566 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 19) ≤ (5498376 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 5498376 = 3)
  have c02 : primeCount 5674222 5800000 = 8070 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 5674222 ≤ 5800000)
      (fun _ hp hq => PrimeBase.complete (by decide : 5800000 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 5674222 5800000 435780 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 18) ≤ (5674222 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 5674222 = 3)
  have c03 : primeCount 5800000 5855691 = 3574 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 5800000 ≤ 5855691)
      (fun _ hp hq => PrimeBase.complete (by decide : 5855691 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 5800000 5855691 128664 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 18) ≤ (5800000 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 5800000 = 2)
  have c04 : primeCount 5855691 6042964 = 12044 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 5855691 ≤ 6042964)
      (fun _ hp hq => PrimeBase.complete (by decide : 6042964 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 5855691 6042964 409496 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 17) ≤ (5855691 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 5855691 = 2)
  have c05 : primeCount 6042964 6236227 = 12336 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 6042964 ≤ 6236227)
      (fun _ hp hq => PrimeBase.complete (by decide : 6236227 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 6042964 6236227 394752 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 16) ≤ (6042964 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 6042964 = 2)
  have c06 : primeCount 6236227 6435670 = 12718 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 6236227 ≤ 6435670)
      (fun _ hp hq => PrimeBase.complete (by decide : 6435670 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 6236227 6435670 381540 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 15) ≤ (6236227 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 6236227 = 2)
  have c07 : primeCount 6435670 6641492 = 13138 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 6435670 ≤ 6641492)
      (fun _ hp hq => PrimeBase.complete (by decide : 6641492 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 6435670 6641492 367864 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 14) ≤ (6435670 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 6435670 = 2)
  have c08 : primeCount 6641492 6853896 = 13508 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 6641492 ≤ 6853896)
      (fun _ hp hq => PrimeBase.complete (by decide : 6853896 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 6641492 6853896 351208 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 13) ≤ (6641492 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 6641492 = 2)
  have c09 : primeCount 6853896 7073094 = 13992 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 6853896 ≤ 7073094)
      (fun _ hp hq => PrimeBase.complete (by decide : 7073094 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 6853896 7073094 335808 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 12) ≤ (6853896 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 6853896 = 2)
  have c10 : primeCount 7073094 7299301 = 14326 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 7073094 ≤ 7299301)
      (fun _ hp hq => PrimeBase.complete (by decide : 7299301 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 7073094 7299301 315172 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 11) ≤ (7073094 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 7073094 = 2)
  have c11 : primeCount 7299301 7532743 = 14683 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 7299301 ≤ 7532743)
      (fun _ hp hq => PrimeBase.complete (by decide : 7532743 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 7299301 7532743 293660 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 10) ≤ (7299301 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 7299301 = 2)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B12
