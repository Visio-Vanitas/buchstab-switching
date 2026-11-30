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

namespace FiniteG3.Tail.B01

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 201692 251415 13786708 := by
  have c00 : primeCount 201692 207143 = 443 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 201692 ≤ 207143)
      (fun _ hp hq => PrimeBase.complete (by decide : 207143 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 201692 207143 1702892 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 124) ≤ (201692 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 201692 = 31)
  have c01 : primeCount 207143 208142 = 89 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 207143 ≤ 208142)
      (fun _ hp hq => PrimeBase.complete (by decide : 208142 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 207143 208142 331080 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 124) ≤ (207143 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 207143 = 30)
  have c02 : primeCount 208142 214799 = 550 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 208142 ≤ 214799)
      (fun _ hp hq => PrimeBase.complete (by decide : 214799 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 208142 214799 2029500 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 123) ≤ (208142 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 208142 = 30)
  have c03 : primeCount 214799 214815 = 2 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 214799 ≤ 214815)
      (fun _ hp hq => PrimeBase.complete (by decide : 214815 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 214799 214815 7320 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 122) ≤ (214799 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 214799 = 30)
  have c04 : primeCount 214815 221669 = 549 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 214815 ≤ 221669)
      (fun _ hp hq => PrimeBase.complete (by decide : 221669 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 214815 221669 1942362 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 122) ≤ (214815 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 214815 = 29)
  have c05 : primeCount 221669 223077 = 116 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 221669 ≤ 223077)
      (fun _ hp hq => PrimeBase.complete (by decide : 223077 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 221669 223077 407044 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 121) ≤ (221669 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 221669 = 29)
  have c06 : primeCount 223077 228758 = 461 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 223077 ≤ 228758)
      (fun _ hp hq => PrimeBase.complete (by decide : 228758 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 223077 228758 1561868 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 121) ≤ (223077 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 223077 = 28)
  have c07 : primeCount 228758 232000 = 273 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 228758 ≤ 232000)
      (fun _ hp hq => PrimeBase.complete (by decide : 232000 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 228758 232000 917280 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 120) ≤ (228758 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 228758 = 28)
  have c08 : primeCount 232000 236074 = 312 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 232000 ≤ 236074)
      (fun _ hp hq => PrimeBase.complete (by decide : 236074 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 232000 236074 1010880 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 120) ≤ (232000 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 232000 = 27)
  have c09 : primeCount 236074 241667 = 448 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 236074 ≤ 241667)
      (fun _ hp hq => PrimeBase.complete (by decide : 241667 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 236074 241667 1439424 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 119) ≤ (236074 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 236074 = 27)
  have c10 : primeCount 241667 243624 = 159 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 241667 ≤ 243624)
      (fun _ hp hq => PrimeBase.complete (by decide : 243624 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 241667 243624 491946 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 119) ≤ (241667 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 241667 = 26)
  have c11 : primeCount 243624 251415 = 634 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 243624 ≤ 251415)
      (fun _ hp hq => PrimeBase.complete (by decide : 251415 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 243624 251415 1945112 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 118) ≤ (243624 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 243624 = 26)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B01
