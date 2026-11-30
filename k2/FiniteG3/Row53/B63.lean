import FiniteG3.Row53.Table
import FiniteG3.Head.B63

/-!
# Residue maxima for wheel base 53

Richert head bound on primes in [123377, 125780).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row53.B63

theorem budget : BudgetOn Table.bits tableWidth 53 123377 125780 713860 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B63.p00 = 3101 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 53 123377 124793 434140 :=
    headBound (by decide) FiniteG3.Head.B63.weight00 FiniteG3.Head.B63.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B63.p01 = 1998 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 53 124793 125780 279720 :=
    headBound (by decide) FiniteG3.Head.B63.weight01 FiniteG3.Head.B63.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row53.B63
