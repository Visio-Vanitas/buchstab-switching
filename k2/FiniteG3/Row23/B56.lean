import FiniteG3.Row23.Table
import FiniteG3.Head.B56

/-!
# Residue maxima for wheel base 23

Richert head bound on primes in [107069, 108959).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row23.B56

theorem budget : BudgetOn Table.bits tableWidth 23 107069 108959 600986 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B56.p00 = 794 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 23 107069 107461 115130 :=
    headBound (by decide) FiniteG3.Head.B56.weight00 FiniteG3.Head.B56.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B56.p01 = 3374 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 23 107461 108959 485856 :=
    headBound (by decide) FiniteG3.Head.B56.weight01 FiniteG3.Head.B56.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row23.B56
