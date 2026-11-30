import FiniteG3.Row181.Table
import FiniteG3.Head.B79

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [166613, 168599).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B79

theorem budget : BudgetOn Table.bits tableWidth 181 166613 168599 424338 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B79.p00 = 668 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 166613 166977 87508 :=
    headBound (by decide) FiniteG3.Head.B79.weight00 FiniteG3.Head.B79.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B79.p01 = 2591 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 166977 168599 336830 :=
    headBound (by decide) FiniteG3.Head.B79.weight01 FiniteG3.Head.B79.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B79
