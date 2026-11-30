import FiniteG3.Row17.Table
import FiniteG3.Head.B41

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [71370, 73653).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B41

theorem budget : BudgetOn Table.bits tableWidth 17 71370 73653 1092092 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B41.p00 = 4372 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 71370 72767 686404 :=
    headBound (by decide) FiniteG3.Head.B41.weight00 FiniteG3.Head.B41.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B41.p01 = 2584 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 72767 73653 405688 :=
    headBound (by decide) FiniteG3.Head.B41.weight01 FiniteG3.Head.B41.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row17.B41
