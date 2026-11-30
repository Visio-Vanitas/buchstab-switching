import FiniteG3.Row67.Table
import FiniteG3.Head.B70

/-!
# Residue maxima for wheel base 67

Richert head bound on primes in [142659, 145829).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row67.B70

theorem budget : BudgetOn Table.bits tableWidth 67 142659 145829 760995 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B70.p00 = 2831 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 67 142659 144311 382185 :=
    headBound (by decide) FiniteG3.Head.B70.weight00 FiniteG3.Head.B70.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B70.p01 = 2806 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 67 144311 145829 378810 :=
    headBound (by decide) FiniteG3.Head.B70.weight01 FiniteG3.Head.B70.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row67.B70
