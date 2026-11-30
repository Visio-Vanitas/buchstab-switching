import FiniteG3.Row31.Table
import FiniteG3.Head.B52

/-!
# Residue maxima for wheel base 31

Richert head bound on primes in [97777, 100741).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row31.B52

theorem budget : BudgetOn Table.bits tableWidth 31 97777 100741 1040613 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B52.p00 = 3544 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 31 97777 99223 520968 :=
    headBound (by decide) FiniteG3.Head.B52.weight00 FiniteG3.Head.B52.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B52.p01 = 3535 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 31 99223 100741 519645 :=
    headBound (by decide) FiniteG3.Head.B52.weight01 FiniteG3.Head.B52.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row31.B52
