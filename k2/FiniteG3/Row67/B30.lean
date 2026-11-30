import FiniteG3.Row67.Table
import FiniteG3.Head.B30

/-!
# Residue maxima for wheel base 67

Richert head bound on primes in [50481, 52096).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row67.B30

theorem budget : BudgetOn Table.bits tableWidth 67 50481 52096 1102920 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B30.p00 = 5635 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 67 50481 51869 946680 :=
    headBound (by decide) FiniteG3.Head.B30.weight00 FiniteG3.Head.B30.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B30.p01 = 930 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 67 51869 52096 156240 :=
    headBound (by decide) FiniteG3.Head.B30.weight01 FiniteG3.Head.B30.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row67.B30
