import FiniteG3.Row17.Table
import FiniteG3.Head.B67

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [133954, 136861).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B67

theorem budget : BudgetOn Table.bits tableWidth 17 133954 136861 804738 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B67.p00 = 2953 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 133954 135463 404561 :=
    headBound (by decide) FiniteG3.Head.B67.weight00 FiniteG3.Head.B67.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B67.p01 = 2921 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 135463 136861 400177 :=
    headBound (by decide) FiniteG3.Head.B67.weight01 FiniteG3.Head.B67.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row17.B67
