import FiniteG3.Row17.Table
import FiniteG3.Head.B69

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [139753, 142659).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B69

theorem budget : BudgetOn Table.bits tableWidth 17 139753 142659 760104 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B69.p00 = 2881 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 139753 141241 391816 :=
    headBound (by decide) FiniteG3.Head.B69.weight00 FiniteG3.Head.B69.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B69.p01 = 2708 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 141241 142659 368288 :=
    headBound (by decide) FiniteG3.Head.B69.weight01 FiniteG3.Head.B69.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row17.B69
