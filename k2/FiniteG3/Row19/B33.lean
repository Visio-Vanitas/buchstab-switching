import FiniteG3.Row19.Table
import FiniteG3.Head.B33

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [55481, 57255).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B33

theorem budget : BudgetOn Table.bits tableWidth 19 55481 57255 1198395 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B33.p00 = 5328 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 55481 56809 879120 :=
    headBound (by decide) FiniteG3.Head.B33.weight00 FiniteG3.Head.B33.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B33.p01 = 1935 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 56809 57255 319275 :=
    headBound (by decide) FiniteG3.Head.B33.weight01 FiniteG3.Head.B33.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row19.B33
