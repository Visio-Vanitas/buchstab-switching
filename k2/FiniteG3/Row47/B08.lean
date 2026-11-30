import FiniteG3.Row47.Table
import FiniteG3.Head.B08

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [3065, 5071).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B08

theorem budget : BudgetOn Table.bits tableWidth 47 3065 5071 21276347 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p00 = 3578 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 3065 3163 919546 :=
    headBound (by decide) FiniteG3.Head.B08.weight00 FiniteG3.Head.B08.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p01 = 6513 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 3163 3264 1667328 :=
    headBound (by decide) FiniteG3.Head.B08.weight01 FiniteG3.Head.B08.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p02 = 5452 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 47 3264 3368 1390260 :=
    headBound (by decide) FiniteG3.Head.B08.weight02 FiniteG3.Head.B08.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p03 = 5309 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 47 3368 3476 1348486 :=
    headBound (by decide) FiniteG3.Head.B08.weight03 FiniteG3.Head.B08.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p04 = 5952 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 47 3476 3587 1505856 :=
    headBound (by decide) FiniteG3.Head.B08.weight04 FiniteG3.Head.B08.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p05 = 5790 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 47 3587 3702 1459080 :=
    headBound (by decide) FiniteG3.Head.B08.weight05 FiniteG3.Head.B08.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p06 = 4525 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 47 3702 3820 1135775 :=
    headBound (by decide) FiniteG3.Head.B08.weight06 FiniteG3.Head.B08.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p07 = 6220 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 47 3820 3942 1555000 :=
    headBound (by decide) FiniteG3.Head.B08.weight07 FiniteG3.Head.B08.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p08 = 4948 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 47 3942 4068 1232052 :=
    headBound (by decide) FiniteG3.Head.B08.weight08 FiniteG3.Head.B08.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p09 = 4856 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 47 4068 4199 1204288 :=
    headBound (by decide) FiniteG3.Head.B08.weight09 FiniteG3.Head.B08.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p10 = 5721 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 47 4199 4333 1413087 :=
    headBound (by decide) FiniteG3.Head.B08.weight10 FiniteG3.Head.B08.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p11 = 5235 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 47 4333 4471 1287810 :=
    headBound (by decide) FiniteG3.Head.B08.weight11 FiniteG3.Head.B08.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p12 = 5061 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 47 4471 4614 1239945 :=
    headBound (by decide) FiniteG3.Head.B08.weight12 FiniteG3.Head.B08.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p13 = 5561 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 47 4614 4762 1356884 :=
    headBound (by decide) FiniteG3.Head.B08.weight13 FiniteG3.Head.B08.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p14 = 4462 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 47 4762 4914 1084266 :=
    headBound (by decide) FiniteG3.Head.B08.weight14 FiniteG3.Head.B08.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B08.p15 = 6102 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 47 4914 5071 1476684 :=
    headBound (by decide) FiniteG3.Head.B08.weight15 FiniteG3.Head.B08.complete15 c15
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 p03)) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p04 p05) (BudgetOn.join (by decide) (by decide) p06 p07))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p08 p09) (BudgetOn.join (by decide) (by decide) p10 p11)) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p12 p13) (BudgetOn.join (by decide) (by decide) p14 p15))))

end FiniteG3.Row47.B08
