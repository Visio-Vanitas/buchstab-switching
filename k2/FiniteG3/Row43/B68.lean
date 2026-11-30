import FiniteG3.Row43.Table
import FiniteG3.Head.B68

/-!
# Residue maxima for wheel base 43

Richert head bound on primes in [136861, 139753).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row43.B68

theorem budget : BudgetOn Table.bits tableWidth 43 136861 139753 748286 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B68.p00 = 2598 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 43 136861 138238 355926 :=
    headBound (by decide) FiniteG3.Head.B68.weight00 FiniteG3.Head.B68.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B68.p01 = 2885 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 43 138238 139753 392360 :=
    headBound (by decide) FiniteG3.Head.B68.weight01 FiniteG3.Head.B68.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row43.B68
