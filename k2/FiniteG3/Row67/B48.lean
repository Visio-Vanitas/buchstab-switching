import FiniteG3.Row67.Table
import FiniteG3.Head.B48

/-!
# Residue maxima for wheel base 67

Richert head bound on primes in [88965, 91811).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row67.B48

theorem budget : BudgetOn Table.bits tableWidth 67 88965 91811 1120050 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B48.p00 = 3801 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 67 88965 90289 570150 :=
    headBound (by decide) FiniteG3.Head.B48.weight00 FiniteG3.Head.B48.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B48.p01 = 3666 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 67 90289 91811 549900 :=
    headBound (by decide) FiniteG3.Head.B48.weight01 FiniteG3.Head.B48.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row67.B48
