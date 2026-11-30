import FiniteG3.Row19.Table
import FiniteG3.Head.B57

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [108959, 110898).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B57

theorem budget : BudgetOn Table.bits tableWidth 19 108959 110898 610704 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B57.p00 = 3325 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 108959 110503 478800 :=
    headBound (by decide) FiniteG3.Head.B57.weight00 FiniteG3.Head.B57.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B57.p01 = 916 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 110503 110898 131904 :=
    headBound (by decide) FiniteG3.Head.B57.weight01 FiniteG3.Head.B57.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row19.B57
