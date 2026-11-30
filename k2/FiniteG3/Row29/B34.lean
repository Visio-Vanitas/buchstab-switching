import FiniteG3.Row29.Table
import FiniteG3.Head.B34

/-!
# Residue maxima for wheel base 29

Richert head bound on primes in [57255, 59086).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row29.B34

theorem budget : BudgetOn Table.bits tableWidth 29 57255 59086 1117332 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B34.p00 = 5201 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 29 57255 58661 852964 :=
    headBound (by decide) FiniteG3.Head.B34.weight00 FiniteG3.Head.B34.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B34.p01 = 1612 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 29 58661 59086 264368 :=
    headBound (by decide) FiniteG3.Head.B34.weight01 FiniteG3.Head.B34.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row29.B34
