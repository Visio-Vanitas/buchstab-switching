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

namespace FiniteG3.Tail.B11

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 3651742 5327979 8593266 := by
  have c00 : primeCount 3651742 3768530 = 7752 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3651742 ≤ 3768530)
      (fun _ hp hq => PrimeBase.complete (by decide : 3768530 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 3651742 3768530 744192 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 32) ≤ (3651742 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 3651742 = 3)
  have c01 : primeCount 3768530 3889052 = 7949 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3768530 ≤ 3889052)
      (fun _ hp hq => PrimeBase.complete (by decide : 3889052 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 3768530 3889052 739257 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 31) ≤ (3768530 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 3768530 = 3)
  have c02 : primeCount 3889052 4013430 = 8163 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 3889052 ≤ 4013430)
      (fun _ hp hq => PrimeBase.complete (by decide : 4013430 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 3889052 4013430 734670 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 30) ≤ (3889052 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 3889052 = 3)
  have c03 : primeCount 4013430 4141785 = 8439 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 4013430 ≤ 4141785)
      (fun _ hp hq => PrimeBase.complete (by decide : 4141785 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 4013430 4141785 734193 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 29) ≤ (4013430 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 4013430 = 3)
  have c04 : primeCount 4141785 4274245 = 8705 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 4141785 ≤ 4274245)
      (fun _ hp hq => PrimeBase.complete (by decide : 4274245 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 4141785 4274245 731220 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 28) ≤ (4141785 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 4141785 = 3)
  have c05 : primeCount 4274245 4410942 = 8869 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 4274245 ≤ 4410942)
      (fun _ hp hq => PrimeBase.complete (by decide : 4410942 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 4274245 4410942 718389 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 27) ≤ (4274245 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 4274245 = 3)
  have c06 : primeCount 4410942 4552010 = 9249 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 4410942 ≤ 4552010)
      (fun _ hp hq => PrimeBase.complete (by decide : 4552010 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 4410942 4552010 721422 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 26) ≤ (4410942 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 4410942 = 3)
  have c07 : primeCount 4552010 4697589 = 9526 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 4552010 ≤ 4697589)
      (fun _ hp hq => PrimeBase.complete (by decide : 4697589 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 4552010 4697589 714450 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 25) ≤ (4552010 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 4552010 = 3)
  have c08 : primeCount 4697589 4847825 = 9732 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 4697589 ≤ 4847825)
      (fun _ hp hq => PrimeBase.complete (by decide : 4847825 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 4697589 4847825 700704 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 24) ≤ (4697589 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 4697589 = 3)
  have c09 : primeCount 4847825 5002865 = 10142 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 4847825 ≤ 5002865)
      (fun _ hp hq => PrimeBase.complete (by decide : 5002865 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 4847825 5002865 699798 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 23) ≤ (4847825 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 4847825 = 3)
  have c10 : primeCount 5002865 5162864 = 10342 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 5002865 ≤ 5162864)
      (fun _ hp hq => PrimeBase.complete (by decide : 5162864 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 5002865 5162864 682572 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 22) ≤ (5002865 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 5002865 = 3)
  have c11 : primeCount 5162864 5327979 = 10673 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 5162864 ≤ 5327979)
      (fun _ hp hq => PrimeBase.complete (by decide : 5327979 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 5162864 5327979 672399 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 21) ≤ (5162864 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 5162864 = 3)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B11
