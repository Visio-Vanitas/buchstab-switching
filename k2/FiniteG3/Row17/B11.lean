import FiniteG3.Row17.Table
import FiniteG3.Head.B11

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [9223, 11497).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B11

theorem budget : BudgetOn Table.bits tableWidth 17 9223 11497 8201437 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p00 = 5841 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 9223 9518 1296702 :=
    headBound (by decide) FiniteG3.Head.B11.weight00 FiniteG3.Head.B11.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p01 = 5379 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 9518 9822 1188759 :=
    headBound (by decide) FiniteG3.Head.B11.weight01 FiniteG3.Head.B11.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p02 = 5065 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 17 9822 10136 1114300 :=
    headBound (by decide) FiniteG3.Head.B11.weight02 FiniteG3.Head.B11.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p03 = 5712 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 17 10136 10460 1250928 :=
    headBound (by decide) FiniteG3.Head.B11.weight03 FiniteG3.Head.B11.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p04 = 5084 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 17 10460 10795 1108312 :=
    headBound (by decide) FiniteG3.Head.B11.weight04 FiniteG3.Head.B11.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p05 = 5108 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 17 10795 11140 1108436 :=
    headBound (by decide) FiniteG3.Head.B11.weight05 FiniteG3.Head.B11.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B11.p06 = 5250 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 17 11140 11497 1134000 :=
    headBound (by decide) FiniteG3.Head.B11.weight06 FiniteG3.Head.B11.complete06 c06
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p03 p04) (BudgetOn.join (by decide) (by decide) p05 p06)))

end FiniteG3.Row17.B11
