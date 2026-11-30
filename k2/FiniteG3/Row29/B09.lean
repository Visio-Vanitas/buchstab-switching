import FiniteG3.Row29.Table
import FiniteG3.Head.B09

/-!
# Residue maxima for wheel base 29

Richert head bound on primes in [5071, 7170).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row29.B09

theorem budget : BudgetOn Table.bits tableWidth 29 5071 7170 13787074 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p00 = 5067 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 29 5071 5233 1221147 :=
    headBound (by decide) FiniteG3.Head.B09.weight00 FiniteG3.Head.B09.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p01 = 4689 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 29 5233 5401 1125360 :=
    headBound (by decide) FiniteG3.Head.B09.weight01 FiniteG3.Head.B09.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p02 = 6398 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 29 5401 5574 1529122 :=
    headBound (by decide) FiniteG3.Head.B09.weight02 FiniteG3.Head.B09.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p03 = 5439 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 29 5574 5752 1294482 :=
    headBound (by decide) FiniteG3.Head.B09.weight03 FiniteG3.Head.B09.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p04 = 5504 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 29 5752 5936 1304448 :=
    headBound (by decide) FiniteG3.Head.B09.weight04 FiniteG3.Head.B09.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p05 = 4644 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 29 5936 6126 1095984 :=
    headBound (by decide) FiniteG3.Head.B09.weight05 FiniteG3.Head.B09.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p06 = 5716 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 29 6126 6321 1343260 :=
    headBound (by decide) FiniteG3.Head.B09.weight06 FiniteG3.Head.B09.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p07 = 4885 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 29 6321 6524 1143090 :=
    headBound (by decide) FiniteG3.Head.B09.weight07 FiniteG3.Head.B09.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p08 = 5427 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 29 6524 6732 1264491 :=
    headBound (by decide) FiniteG3.Head.B09.weight08 FiniteG3.Head.B09.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p09 = 5078 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 29 6732 6947 1178096 :=
    headBound (by decide) FiniteG3.Head.B09.weight09 FiniteG3.Head.B09.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p10 = 5574 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 29 6947 7170 1287594 :=
    headBound (by decide) FiniteG3.Head.B09.weight10 FiniteG3.Head.B09.complete10 c10
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 (BudgetOn.join (by decide) (by decide) p06 p07)) (BudgetOn.join (by decide) (by decide) p08 (BudgetOn.join (by decide) (by decide) p09 p10))))

end FiniteG3.Row29.B09
