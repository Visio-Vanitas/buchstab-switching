import FiniteG3.Row19.Table
import FiniteG3.Head.B50

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [94621, 96157).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B50

theorem budget : BudgetOn Table.bits tableWidth 19 94621 96157 572251 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B50.p00 = 231 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 94621 94747 34419 :=
    headBound (by decide) FiniteG3.Head.B50.weight00 FiniteG3.Head.B50.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B50.p01 = 3634 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 94747 96157 537832 :=
    headBound (by decide) FiniteG3.Head.B50.weight01 FiniteG3.Head.B50.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row19.B50
