import FiniteG3.Row19.Table
import FiniteG3.Head.B49

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [91811, 94621).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B49

theorem budget : BudgetOn Table.bits tableWidth 19 91811 94621 1097832 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B49.p00 = 3705 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 91811 93169 552045 :=
    headBound (by decide) FiniteG3.Head.B49.weight00 FiniteG3.Head.B49.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B49.p01 = 3663 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 93169 94621 545787 :=
    headBound (by decide) FiniteG3.Head.B49.weight01 FiniteG3.Head.B49.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row19.B49
