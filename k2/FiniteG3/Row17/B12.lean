import FiniteG3.Row17.Table
import FiniteG3.Head.B12

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [11497, 13887).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B12

theorem budget : BudgetOn Table.bits tableWidth 17 11497 13887 7019263 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B12.p00 = 5000 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 11497 11864 1075000 :=
    headBound (by decide) FiniteG3.Head.B12.weight00 FiniteG3.Head.B12.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B12.p01 = 5539 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 11864 12244 1185346 :=
    headBound (by decide) FiniteG3.Head.B12.weight01 FiniteG3.Head.B12.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B12.p02 = 5895 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 17 12244 12635 1255635 :=
    headBound (by decide) FiniteG3.Head.B12.weight02 FiniteG3.Head.B12.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B12.p03 = 5763 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 17 12635 13039 1221756 :=
    headBound (by decide) FiniteG3.Head.B12.weight03 FiniteG3.Head.B12.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B12.p04 = 5126 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 17 13039 13456 1081586 :=
    headBound (by decide) FiniteG3.Head.B12.weight04 FiniteG3.Head.B12.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B12.p05 = 5714 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 17 13456 13887 1199940 :=
    headBound (by decide) FiniteG3.Head.B12.weight05 FiniteG3.Head.B12.complete05 c05
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02)) (BudgetOn.join (by decide) (by decide) p03 (BudgetOn.join (by decide) (by decide) p04 p05)))

end FiniteG3.Row17.B12
