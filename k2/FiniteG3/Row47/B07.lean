import FiniteG3.Row47.Table
import FiniteG3.Head.B07

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [1633, 3065).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B07

theorem budget : BudgetOn Table.bits tableWidth 47 1633 3065 28742383 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p00 = 4034 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 1633 1685 1117418 :=
    headBound (by decide) FiniteG3.Head.B07.weight00 FiniteG3.Head.B07.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p01 = 5506 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 1685 1739 1519656 :=
    headBound (by decide) FiniteG3.Head.B07.weight01 FiniteG3.Head.B07.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p02 = 6073 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 47 1739 1795 1670075 :=
    headBound (by decide) FiniteG3.Head.B07.weight02 FiniteG3.Head.B07.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p03 = 3678 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 47 1795 1852 1007772 :=
    headBound (by decide) FiniteG3.Head.B07.weight03 FiniteG3.Head.B07.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p04 = 6435 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 47 1852 1911 1756755 :=
    headBound (by decide) FiniteG3.Head.B07.weight04 FiniteG3.Head.B07.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p05 = 3464 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 47 1911 1973 942208 :=
    headBound (by decide) FiniteG3.Head.B07.weight05 FiniteG3.Head.B07.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p06 = 7415 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 47 1973 2036 2009465 :=
    headBound (by decide) FiniteG3.Head.B07.weight06 FiniteG3.Head.B07.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p07 = 5856 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 47 2036 2101 1581120 :=
    headBound (by decide) FiniteG3.Head.B07.weight07 FiniteG3.Head.B07.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p08 = 5696 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 47 2101 2168 1532224 :=
    headBound (by decide) FiniteG3.Head.B07.weight08 FiniteG3.Head.B07.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p09 = 3101 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 47 2168 2237 831068 :=
    headBound (by decide) FiniteG3.Head.B07.weight09 FiniteG3.Head.B07.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p10 = 6611 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 47 2237 2309 1765137 :=
    headBound (by decide) FiniteG3.Head.B07.weight10 FiniteG3.Head.B07.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p11 = 6447 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 47 2309 2383 1714902 :=
    headBound (by decide) FiniteG3.Head.B07.weight11 FiniteG3.Head.B07.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p12 = 5636 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 47 2383 2459 1493540 :=
    headBound (by decide) FiniteG3.Head.B07.weight12 FiniteG3.Head.B07.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p13 = 3834 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 47 2459 2537 1012176 :=
    headBound (by decide) FiniteG3.Head.B07.weight13 FiniteG3.Head.B07.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p14 = 5333 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 47 2537 2618 1402579 :=
    headBound (by decide) FiniteG3.Head.B07.weight14 FiniteG3.Head.B07.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p15 = 6702 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 47 2618 2702 1755924 :=
    headBound (by decide) FiniteG3.Head.B07.weight15 FiniteG3.Head.B07.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p16 = 5557 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 47 2702 2789 1450377 :=
    headBound (by decide) FiniteG3.Head.B07.weight16 FiniteG3.Head.B07.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p17 = 5870 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 47 2789 2878 1526200 :=
    headBound (by decide) FiniteG3.Head.B07.weight17 FiniteG3.Head.B07.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p18 = 5675 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 47 2878 2970 1469825 :=
    headBound (by decide) FiniteG3.Head.B07.weight18 FiniteG3.Head.B07.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B07.p19 = 4589 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 47 2970 3065 1183962 :=
    headBound (by decide) FiniteG3.Head.B07.weight19 FiniteG3.Head.B07.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row47.B07
