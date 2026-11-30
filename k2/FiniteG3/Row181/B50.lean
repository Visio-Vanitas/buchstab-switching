import FiniteG3.Row181.Table
import FiniteG3.Head.B50

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [94621, 96157).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B50

theorem budget : BudgetOn Table.bits tableWidth 181 94621 96157 570914 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B50.p00 = 226 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 94621 94747 33674 :=
    headBound (by decide) FiniteG3.Head.B50.weight00 FiniteG3.Head.B50.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B50.p01 = 3630 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 94747 96157 537240 :=
    headBound (by decide) FiniteG3.Head.B50.weight01 FiniteG3.Head.B50.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B50
