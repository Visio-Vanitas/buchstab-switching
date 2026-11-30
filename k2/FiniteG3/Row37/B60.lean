import FiniteG3.Row37.Table
import FiniteG3.Head.B60

/-!
# Residue maxima for wheel base 37

Richert head bound on primes in [115877, 118105).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row37.B60

theorem budget : BudgetOn Table.bits tableWidth 37 115877 118105 678760 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B60.p00 = 3217 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 37 115877 117427 456814 :=
    headBound (by decide) FiniteG3.Head.B60.weight00 FiniteG3.Head.B60.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B60.p01 = 1563 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 37 117427 118105 221946 :=
    headBound (by decide) FiniteG3.Head.B60.weight01 FiniteG3.Head.B60.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row37.B60
