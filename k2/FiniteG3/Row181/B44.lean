import FiniteG3.Row181.Table
import FiniteG3.Head.B44

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [78439, 80948).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B44

theorem budget : BudgetOn Table.bits tableWidth 181 78439 80948 1105874 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B44.p00 = 4104 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 78439 79889 632016 :=
    headBound (by decide) FiniteG3.Head.B44.weight00 FiniteG3.Head.B44.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B44.p01 = 3077 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 79889 80948 473858 :=
    headBound (by decide) FiniteG3.Head.B44.weight01 FiniteG3.Head.B44.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B44
