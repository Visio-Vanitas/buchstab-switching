import FiniteG3.Row47.Table
import FiniteG3.Head.B78

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [163393, 166613).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B78

theorem budget : BudgetOn Table.bits tableWidth 47 163393 166613 682772 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B78.p00 = 2609 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 163393 164987 341779 :=
    headBound (by decide) FiniteG3.Head.B78.weight00 FiniteG3.Head.B78.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B78.p01 = 2603 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 164987 166613 340993 :=
    headBound (by decide) FiniteG3.Head.B78.weight01 FiniteG3.Head.B78.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row47.B78
