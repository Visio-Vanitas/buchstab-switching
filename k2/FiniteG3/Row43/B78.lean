import FiniteG3.Row43.Table
import FiniteG3.Head.B78

/-!
# Residue maxima for wheel base 43

Richert head bound on primes in [163393, 166613).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row43.B78

theorem budget : BudgetOn Table.bits tableWidth 43 163393 166613 683165 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B78.p00 = 2628 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 43 163393 164987 344268 :=
    headBound (by decide) FiniteG3.Head.B78.weight00 FiniteG3.Head.B78.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B78.p01 = 2587 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 43 164987 166613 338897 :=
    headBound (by decide) FiniteG3.Head.B78.weight01 FiniteG3.Head.B78.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row43.B78
