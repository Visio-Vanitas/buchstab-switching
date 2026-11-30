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

namespace FiniteG3.Tail.B05

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 527273 710498 14594109 := by
  have c00 : primeCount 527273 535200 = 588 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 527273 ≤ 535200)
      (fun _ hp hq => PrimeBase.complete (by decide : 535200 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 527273 535200 718536 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 94) ≤ (527273 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 527273 = 13)
  have c01 : primeCount 535200 552316 = 1288 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 535200 ≤ 552316)
      (fun _ hp hq => PrimeBase.complete (by decide : 552316 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 535200 552316 1557192 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 93) ≤ (535200 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 535200 = 13)
  have c02 : primeCount 552316 569980 = 1318 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 552316 ≤ 569980)
      (fun _ hp hq => PrimeBase.complete (by decide : 569980 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 552316 569980 1576328 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 92) ≤ (552316 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 552316 = 13)
  have c03 : primeCount 569980 580000 = 770 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 569980 ≤ 580000)
      (fun _ hp hq => PrimeBase.complete (by decide : 580000 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 569980 580000 910910 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 91) ≤ (569980 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 569980 = 13)
  have c04 : primeCount 580000 588209 = 640 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 580000 ≤ 588209)
      (fun _ hp hq => PrimeBase.complete (by decide : 588209 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 580000 588209 698880 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 91) ≤ (580000 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 580000 = 12)
  have c05 : primeCount 588209 607021 = 1400 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 588209 ≤ 607021)
      (fun _ hp hq => PrimeBase.complete (by decide : 607021 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 588209 607021 1512000 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 90) ≤ (588209 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 588209 = 12)
  have c06 : primeCount 607021 626434 = 1454 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 607021 ≤ 626434)
      (fun _ hp hq => PrimeBase.complete (by decide : 626434 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 607021 626434 1552872 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 89) ≤ (607021 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 607021 = 12)
  have c07 : primeCount 626434 644445 = 1317 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 626434 ≤ 644445)
      (fun _ hp hq => PrimeBase.complete (by decide : 644445 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 626434 644445 1390752 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 88) ≤ (626434 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 626434 = 12)
  have c08 : primeCount 644445 646468 = 158 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 644445 ≤ 646468)
      (fun _ hp hq => PrimeBase.complete (by decide : 646468 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 644445 646468 152944 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 88) ≤ (644445 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 644445 = 11)
  have c09 : primeCount 646468 667143 = 1548 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 646468 ≤ 667143)
      (fun _ hp hq => PrimeBase.complete (by decide : 667143 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 646468 667143 1481436 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 87) ≤ (646468 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 646468 = 11)
  have c10 : primeCount 667143 688479 = 1594 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 667143 ≤ 688479)
      (fun _ hp hq => PrimeBase.complete (by decide : 688479 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 667143 688479 1507924 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 86) ≤ (667143 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 667143 = 11)
  have c11 : primeCount 688479 710498 = 1641 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 688479 ≤ 710498)
      (fun _ hp hq => PrimeBase.complete (by decide : 710498 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 688479 710498 1534335 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 85) ≤ (688479 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 688479 = 11)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B05
