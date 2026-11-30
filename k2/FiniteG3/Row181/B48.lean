import FiniteG3.Row181.Table
import FiniteG3.Head.B48

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [88965, 91811).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B48

theorem budget : BudgetOn Table.bits tableWidth 181 88965 91811 1117950 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B48.p00 = 3789 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 88965 90289 568350 :=
    headBound (by decide) FiniteG3.Head.B48.weight00 FiniteG3.Head.B48.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B48.p01 = 3664 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 90289 91811 549600 :=
    headBound (by decide) FiniteG3.Head.B48.weight01 FiniteG3.Head.B48.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B48
