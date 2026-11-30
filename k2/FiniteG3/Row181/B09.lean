import FiniteG3.Row181.Table
import FiniteG3.Head.B09

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [5071, 7170).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B09

theorem budget : BudgetOn Table.bits tableWidth 181 5071 7170 13777504 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p00 = 5076 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 5071 5233 1223316 :=
    headBound (by decide) FiniteG3.Head.B09.weight00 FiniteG3.Head.B09.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p01 = 4653 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 5233 5401 1116720 :=
    headBound (by decide) FiniteG3.Head.B09.weight01 FiniteG3.Head.B09.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p02 = 6399 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 181 5401 5574 1529361 :=
    headBound (by decide) FiniteG3.Head.B09.weight02 FiniteG3.Head.B09.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p03 = 5441 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 181 5574 5752 1294958 :=
    headBound (by decide) FiniteG3.Head.B09.weight03 FiniteG3.Head.B09.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p04 = 5561 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 181 5752 5936 1317957 :=
    headBound (by decide) FiniteG3.Head.B09.weight04 FiniteG3.Head.B09.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p05 = 4650 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 181 5936 6126 1097400 :=
    headBound (by decide) FiniteG3.Head.B09.weight05 FiniteG3.Head.B09.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p06 = 5725 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 181 6126 6321 1345375 :=
    headBound (by decide) FiniteG3.Head.B09.weight06 FiniteG3.Head.B09.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p07 = 4892 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 181 6321 6524 1144728 :=
    headBound (by decide) FiniteG3.Head.B09.weight07 FiniteG3.Head.B09.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p08 = 5406 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 181 6524 6732 1259598 :=
    headBound (by decide) FiniteG3.Head.B09.weight08 FiniteG3.Head.B09.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p09 = 5035 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 181 6732 6947 1168120 :=
    headBound (by decide) FiniteG3.Head.B09.weight09 FiniteG3.Head.B09.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B09.p10 = 5541 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 181 6947 7170 1279971 :=
    headBound (by decide) FiniteG3.Head.B09.weight10 FiniteG3.Head.B09.complete10 c10
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 (BudgetOn.join (by decide) (by decide) p06 p07)) (BudgetOn.join (by decide) (by decide) p08 (BudgetOn.join (by decide) (by decide) p09 p10))))

end FiniteG3.Row181.B09
