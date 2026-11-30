import FiniteG3.Row47.Table
import FiniteG3.Head.B80

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [168599, 170000).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B80

theorem budget : BudgetOn Table.bits tableWidth 47 168599 170000 308100 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B80.p00 = 2370 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 168599 170000 308100 :=
    headBound (by decide) FiniteG3.Head.B80.weight00 FiniteG3.Head.B80.complete00 c00
  exact p00

end FiniteG3.Row47.B80
