import FiniteG3.Row23.Table
import FiniteG3.Head.B06

/-!
# Residue maxima for wheel base 23

Richert head bound on primes in [870, 1633).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row23.B06

theorem budget : BudgetOn Table.bits tableWidth 23 870 1633 33594900 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p00 = 5900 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 23 870 898 1752300 :=
    headBound (by decide) FiniteG3.Head.B06.weight00 FiniteG3.Head.B06.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p01 = 4291 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 23 898 927 1270136 :=
    headBound (by decide) FiniteG3.Head.B06.weight01 FiniteG3.Head.B06.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p02 = 6892 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 23 927 957 2033140 :=
    headBound (by decide) FiniteG3.Head.B06.weight02 FiniteG3.Head.B06.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p03 = 5346 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 23 957 987 1571724 :=
    headBound (by decide) FiniteG3.Head.B06.weight03 FiniteG3.Head.B06.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p04 = 5224 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 23 987 1019 1530632 :=
    headBound (by decide) FiniteG3.Head.B06.weight04 FiniteG3.Head.B06.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p05 = 7598 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 23 1019 1051 2218616 :=
    headBound (by decide) FiniteG3.Head.B06.weight05 FiniteG3.Head.B06.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p06 = 4928 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 23 1051 1085 1434048 :=
    headBound (by decide) FiniteG3.Head.B06.weight06 FiniteG3.Head.B06.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p07 = 8344 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 23 1085 1119 2419760 :=
    headBound (by decide) FiniteG3.Head.B06.weight07 FiniteG3.Head.B06.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p08 = 4616 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 23 1119 1155 1334024 :=
    headBound (by decide) FiniteG3.Head.B06.weight08 FiniteG3.Head.B06.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p09 = 4499 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 23 1155 1192 1295712 :=
    headBound (by decide) FiniteG3.Head.B06.weight09 FiniteG3.Head.B06.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p10 = 6483 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 23 1192 1230 1860621 :=
    headBound (by decide) FiniteG3.Head.B06.weight10 FiniteG3.Head.B06.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p11 = 4240 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 23 1230 1270 1212640 :=
    headBound (by decide) FiniteG3.Head.B06.weight11 FiniteG3.Head.B06.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p12 = 9186 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 23 1270 1310 2618010 :=
    headBound (by decide) FiniteG3.Head.B06.weight12 FiniteG3.Head.B06.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p13 = 3009 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 23 1310 1352 854556 :=
    headBound (by decide) FiniteG3.Head.B06.weight13 FiniteG3.Head.B06.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p14 = 3879 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 23 1352 1395 1097757 :=
    headBound (by decide) FiniteG3.Head.B06.weight14 FiniteG3.Head.B06.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p15 = 6521 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 23 1395 1440 1838922 :=
    headBound (by decide) FiniteG3.Head.B06.weight15 FiniteG3.Head.B06.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p16 = 6348 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 23 1440 1486 1783788 :=
    headBound (by decide) FiniteG3.Head.B06.weight16 FiniteG3.Head.B06.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p17 = 6170 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 23 1486 1534 1727600 :=
    headBound (by decide) FiniteG3.Head.B06.weight17 FiniteG3.Head.B06.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p18 = 5984 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 23 1534 1583 1669536 :=
    headBound (by decide) FiniteG3.Head.B06.weight18 FiniteG3.Head.B06.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B06.p19 = 7451 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 23 1583 1633 2071378 :=
    headBound (by decide) FiniteG3.Head.B06.weight19 FiniteG3.Head.B06.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row23.B06
