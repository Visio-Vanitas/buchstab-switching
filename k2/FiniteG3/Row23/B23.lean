import FiniteG3.Row23.Table
import FiniteG3.Head.B23

/-!
# Residue maxima for wheel base 23

Richert head bound on primes in [35706, 38026).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row23.B23

theorem budget : BudgetOn Table.bits tableWidth 23 35706 38026 2218677 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B23.p00 = 6315 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 23 35706 36848 1130385 :=
    headBound (by decide) FiniteG3.Head.B23.weight00 FiniteG3.Head.B23.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B23.p01 = 6114 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 23 36848 38026 1088292 :=
    headBound (by decide) FiniteG3.Head.B23.weight01 FiniteG3.Head.B23.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row23.B23
