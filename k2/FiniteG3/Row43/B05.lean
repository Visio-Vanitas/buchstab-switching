import FiniteG3.Row43.Table
import FiniteG3.Head.B05

/-!
# Residue maxima for wheel base 43

Richert head bound on primes in [464, 870).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row43.B05

theorem budget : BudgetOn Table.bits tableWidth 43 464 870 36592867 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p00 = 2734 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 43 464 479 866678 :=
    headBound (by decide) FiniteG3.Head.B05.weight00 FiniteG3.Head.B05.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p01 = 7907 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 43 479 494 2498612 :=
    headBound (by decide) FiniteG3.Head.B05.weight01 FiniteG3.Head.B05.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p02 = 7616 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 43 494 510 2399040 :=
    headBound (by decide) FiniteG3.Head.B05.weight02 FiniteG3.Head.B05.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p03 = 4950 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 43 510 526 1554300 :=
    headBound (by decide) FiniteG3.Head.B05.weight03 FiniteG3.Head.B05.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p04 = 2354 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 43 526 543 736802 :=
    headBound (by decide) FiniteG3.Head.B05.weight04 FiniteG3.Head.B05.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p05 = 4667 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 43 543 560 1456104 :=
    headBound (by decide) FiniteG3.Head.B05.weight05 FiniteG3.Head.B05.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p06 = 9006 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 43 560 578 2800866 :=
    headBound (by decide) FiniteG3.Head.B05.weight06 FiniteG3.Head.B05.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p07 = 4375 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 43 578 597 1356250 :=
    headBound (by decide) FiniteG3.Head.B05.weight07 FiniteG3.Head.B05.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p08 = 8496 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 43 597 616 2625264 :=
    headBound (by decide) FiniteG3.Head.B05.weight08 FiniteG3.Head.B05.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p09 = 6166 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 43 616 635 1899128 :=
    headBound (by decide) FiniteG3.Head.B05.weight09 FiniteG3.Head.B05.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p10 = 7951 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 43 635 656 2440957 :=
    headBound (by decide) FiniteG3.Head.B05.weight10 FiniteG3.Head.B05.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p11 = 5854 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 43 656 677 1791324 :=
    headBound (by decide) FiniteG3.Head.B05.weight11 FiniteG3.Head.B05.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p12 = 5647 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 43 677 698 1722335 :=
    headBound (by decide) FiniteG3.Head.B05.weight12 FiniteG3.Head.B05.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p13 = 5437 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 43 698 721 1652848 :=
    headBound (by decide) FiniteG3.Head.B05.weight13 FiniteG3.Head.B05.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p14 = 7018 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 43 721 744 2126454 :=
    headBound (by decide) FiniteG3.Head.B05.weight14 FiniteG3.Head.B05.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p15 = 5153 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 43 744 767 1556206 :=
    headBound (by decide) FiniteG3.Head.B05.weight15 FiniteG3.Head.B05.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p16 = 5004 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 43 767 792 1506204 :=
    headBound (by decide) FiniteG3.Head.B05.weight16 FiniteG3.Head.B05.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p17 = 4821 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 43 792 817 1446300 :=
    headBound (by decide) FiniteG3.Head.B05.weight17 FiniteG3.Head.B05.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p18 = 7843 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 43 817 843 2345057 :=
    headBound (by decide) FiniteG3.Head.B05.weight18 FiniteG3.Head.B05.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p19 = 6081 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 43 843 870 1812138 :=
    headBound (by decide) FiniteG3.Head.B05.weight19 FiniteG3.Head.B05.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row43.B05
