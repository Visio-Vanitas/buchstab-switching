import FiniteG3.Row19.Table
import FiniteG3.Head.B53

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [100741, 102233).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B53

theorem budget : BudgetOn Table.bits tableWidth 19 100741 102233 554223 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B53.p00 = 299 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 100741 100904 43953 :=
    headBound (by decide) FiniteG3.Head.B53.weight00 FiniteG3.Head.B53.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B53.p01 = 3495 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 100904 102233 510270 :=
    headBound (by decide) FiniteG3.Head.B53.weight01 FiniteG3.Head.B53.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row19.B53
