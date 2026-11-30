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

namespace FiniteG3.Tail.B03

theorem budget (bits b : ℕ) : BudgetOn bits tableWidth b 313397 403152 14054816 := by
  have c00 : primeCount 313397 322223 = 719 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 313397 ≤ 322223)
      (fun _ hp hq => PrimeBase.complete (by decide : 322223 ≤ 10000000) hp hq)]
    decide +kernel
  have p00 : BudgetOn bits tableWidth b 313397 322223 1660890 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 110) ≤ (313397 : ℕ)^scale)
      c00 (by decide : powersCost (capacity tableWidth) 313397 = 21)
  have c01 : primeCount 322223 323420 = 93 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 322223 ≤ 323420)
      (fun _ hp hq => PrimeBase.complete (by decide : 323420 ≤ 10000000) hp hq)]
    decide +kernel
  have p01 : BudgetOn bits tableWidth b 322223 323420 204600 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 110) ≤ (322223 : ℕ)^scale)
      c01 (by decide : powersCost (capacity tableWidth) 322223 = 20)
  have c02 : primeCount 323420 333763 = 823 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 323420 ≤ 333763)
      (fun _ hp hq => PrimeBase.complete (by decide : 333763 ≤ 10000000) hp hq)]
    decide +kernel
  have p02 : BudgetOn bits tableWidth b 323420 333763 1794140 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 109) ≤ (323420 : ℕ)^scale)
      c02 (by decide : powersCost (capacity tableWidth) 323420 = 20)
  have c03 : primeCount 333763 341177 = 575 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 333763 ≤ 341177)
      (fun _ hp hq => PrimeBase.complete (by decide : 341177 ≤ 10000000) hp hq)]
    decide +kernel
  have p03 : BudgetOn bits tableWidth b 333763 341177 1242000 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 108) ≤ (333763 : ℕ)^scale)
      c03 (by decide : powersCost (capacity tableWidth) 333763 = 20)
  have c04 : primeCount 341177 344437 = 261 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 341177 ≤ 344437)
      (fun _ hp hq => PrimeBase.complete (by decide : 344437 ≤ 10000000) hp hq)]
    decide +kernel
  have p04 : BudgetOn bits tableWidth b 341177 344437 535572 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 108) ≤ (341177 : ℕ)^scale)
      c04 (by decide : powersCost (capacity tableWidth) 341177 = 19)
  have c05 : primeCount 344437 355453 = 872 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 344437 ≤ 355453)
      (fun _ hp hq => PrimeBase.complete (by decide : 355453 ≤ 10000000) hp hq)]
    decide +kernel
  have p05 : BudgetOn bits tableWidth b 344437 355453 1772776 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 107) ≤ (344437 : ℕ)^scale)
      c05 (by decide : powersCost (capacity tableWidth) 344437 = 19)
  have c06 : primeCount 355453 362500 = 538 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 355453 ≤ 362500)
      (fun _ hp hq => PrimeBase.complete (by decide : 362500 ≤ 10000000) hp hq)]
    decide +kernel
  have p06 : BudgetOn bits tableWidth b 355453 362500 1083532 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 106) ≤ (355453 : ℕ)^scale)
      c06 (by decide : powersCost (capacity tableWidth) 355453 = 19)
  have c07 : primeCount 362500 366821 = 337 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 362500 ≤ 366821)
      (fun _ hp hq => PrimeBase.complete (by decide : 366821 ≤ 10000000) hp hq)]
    decide +kernel
  have p07 : BudgetOn bits tableWidth b 362500 366821 642996 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 106) ≤ (362500 : ℕ)^scale)
      c07 (by decide : powersCost (capacity tableWidth) 362500 = 18)
  have c08 : primeCount 366821 378552 = 896 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 366821 ≤ 378552)
      (fun _ hp hq => PrimeBase.complete (by decide : 378552 ≤ 10000000) hp hq)]
    decide +kernel
  have p08 : BudgetOn bits tableWidth b 366821 378552 1693440 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 105) ≤ (366821 : ℕ)^scale)
      c08 (by decide : powersCost (capacity tableWidth) 366821 = 18)
  have c09 : primeCount 378552 386667 = 637 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 378552 ≤ 386667)
      (fun _ hp hq => PrimeBase.complete (by decide : 386667 ≤ 10000000) hp hq)]
    decide +kernel
  have p09 : BudgetOn bits tableWidth b 378552 386667 1192464 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 104) ≤ (378552 : ℕ)^scale)
      c09 (by decide : powersCost (capacity tableWidth) 378552 = 18)
  have c10 : primeCount 386667 390659 = 302 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 386667 ≤ 390659)
      (fun _ hp hq => PrimeBase.complete (by decide : 390659 ≤ 10000000) hp hq)]
    decide +kernel
  have p10 : BudgetOn bits tableWidth b 386667 390659 533936 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 104) ≤ (386667 : ℕ)^scale)
      c10 (by decide : powersCost (capacity tableWidth) 386667 = 17)
  have c11 : primeCount 390659 403152 = 970 := by
    rw [← segment_count (ps := PrimeBase.divisors) (by decide : 390659 ≤ 403152)
      (fun _ hp hq => PrimeBase.complete (by decide : 403152 ≤ 10000000) hp hq)]
    decide +kernel
  have p11 : BudgetOn bits tableWidth b 390659 403152 1698470 :=
    tailBound (by decide) (by decide +kernel : weightEnd ^ (scale - 103) ≤ (390659 : ℕ)^scale)
      c11 (by decide : powersCost (capacity tableWidth) 390659 = 17)
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p06 (BudgetOn.join (by decide) (by decide) p07 p08)) (BudgetOn.join (by decide) (by decide) p09 (BudgetOn.join (by decide) (by decide) p10 p11))))

end FiniteG3.Tail.B03
