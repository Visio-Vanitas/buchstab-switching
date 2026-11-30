import FiniteG3.Row37.Table
import FiniteG3.Head.B24

/-!
# Residue maxima for wheel base 37

Richert head bound on primes in [38026, 40497).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row37.B24

theorem budget : BudgetOn Table.bits tableWidth 37 38026 40497 2136556 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B24.p00 = 6252 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 37 38026 39242 1106604 :=
    headBound (by decide) FiniteG3.Head.B24.weight00 FiniteG3.Head.B24.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B24.p01 = 5852 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 37 39242 40497 1029952 :=
    headBound (by decide) FiniteG3.Head.B24.weight01 FiniteG3.Head.B24.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row37.B24
