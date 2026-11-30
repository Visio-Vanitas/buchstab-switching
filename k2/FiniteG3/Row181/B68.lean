import FiniteG3.Row181.Table
import FiniteG3.Head.B68

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [136861, 139753).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B68

theorem budget : BudgetOn Table.bits tableWidth 181 136861 139753 745690 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B68.p00 = 2586 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 136861 138238 354282 :=
    headBound (by decide) FiniteG3.Head.B68.weight00 FiniteG3.Head.B68.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B68.p01 = 2878 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 138238 139753 391408 :=
    headBound (by decide) FiniteG3.Head.B68.weight01 FiniteG3.Head.B68.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B68
