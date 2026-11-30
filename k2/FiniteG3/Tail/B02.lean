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

namespace FiniteG3.Tail.B02

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 251415 313397 12948958 := by
  have c00 : primeCount 251415 252174 = 65 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 251415 ≤ 252174)
      (fun _ hp hq => PrimeBase.complete (by decide : 252174 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 251415 252174 197730 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 117) ≤ (251415 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 251415 = 26)
  have c01 : primeCount 252174 259456 = 577 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 252174 ≤ 259456)
      (fun _ hp hq => PrimeBase.complete (by decide : 259456 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 252174 259456 1687725 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 117) ≤ (252174 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 252174 = 25)
  have c02 : primeCount 259456 263637 = 327 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 259456 ≤ 263637)
      (fun _ hp hq => PrimeBase.complete (by decide : 263637 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 259456 263637 948300 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 116) ≤ (259456 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 259456 = 25)
  have c03 : primeCount 263637 267754 = 347 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 263637 ≤ 267754)
      (fun _ hp hq => PrimeBase.complete (by decide : 267754 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 263637 267754 966048 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 116) ≤ (263637 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 263637 = 24)
  have c04 : primeCount 267754 276191 = 670 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 267754 ≤ 276191)
      (fun _ hp hq => PrimeBase.complete (by decide : 276191 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 267754 276191 1849200 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 115) ≤ (267754 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 267754 = 24)
  have c05 : primeCount 276191 276317 = 9 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 276191 ≤ 276317)
      (fun _ hp hq => PrimeBase.complete (by decide : 276317 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 276191 276317 23805 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 115) ≤ (276191 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 276191 = 23)
  have c06 : primeCount 276317 285154 = 709 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 276317 ≤ 285154)
      (fun _ hp hq => PrimeBase.complete (by decide : 285154 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 276317 285154 1858998 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 114) ≤ (276317 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 276317 = 23)
  have c07 : primeCount 285154 290000 = 368 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 285154 ≤ 290000)
      (fun _ hp hq => PrimeBase.complete (by decide : 290000 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 285154 290000 956432 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 113) ≤ (285154 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 285154 = 23)
  have c08 : primeCount 290000 294273 = 332 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 290000 ≤ 294273)
      (fun _ hp hq => PrimeBase.complete (by decide : 294273 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 290000 294273 825352 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 113) ≤ (290000 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 290000 = 22)
  have c09 : primeCount 294273 303684 = 742 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 294273 ≤ 303684)
      (fun _ hp hq => PrimeBase.complete (by decide : 303684 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 294273 303684 1828288 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 112) ≤ (294273 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 294273 = 22)
  have c10 : primeCount 303684 305264 = 131 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 303684 ≤ 305264)
      (fun _ hp hq => PrimeBase.complete (by decide : 305264 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 303684 305264 319902 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 111) ≤ (303684 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 303684 = 22)
  have c11 : primeCount 305264 313397 = 638 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 305264 ≤ 313397)
      (fun _ hp hq => PrimeBase.complete (by decide : 313397 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 305264 313397 1487178 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 111) ≤ (305264 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 305264 = 21)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B02
