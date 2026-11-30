import FiniteG3.Row17.Table
import FiniteG3.Head.B14

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [16254, 18435).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B14

theorem budget : BudgetOn Table.bits tableWidth 17 16254 18435 4475771 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B14.p00 = 5072 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 16254 16773 1034688 :=
    headBound (by decide) FiniteG3.Head.B14.weight00 FiniteG3.Head.B14.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B14.p01 = 5149 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 16773 17310 1045247 :=
    headBound (by decide) FiniteG3.Head.B14.weight01 FiniteG3.Head.B14.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B14.p02 = 5745 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 17 17310 17863 1160490 :=
    headBound (by decide) FiniteG3.Head.B14.weight02 FiniteG3.Head.B14.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B14.p03 = 6146 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 17 17863 18435 1235346 :=
    headBound (by decide) FiniteG3.Head.B14.weight03 FiniteG3.Head.B14.complete03 c03
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 p03))

end FiniteG3.Row17.B14
