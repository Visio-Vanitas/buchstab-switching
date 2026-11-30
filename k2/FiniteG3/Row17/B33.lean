import FiniteG3.Row17.Table
import FiniteG3.Head.B33

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [55481, 57255).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B33

theorem budget : BudgetOn Table.bits tableWidth 17 55481 57255 1194105 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B33.p00 = 5311 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 55481 56809 876315 :=
    headBound (by decide) FiniteG3.Head.B33.weight00 FiniteG3.Head.B33.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B33.p01 = 1926 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 56809 57255 317790 :=
    headBound (by decide) FiniteG3.Head.B33.weight01 FiniteG3.Head.B33.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row17.B33
