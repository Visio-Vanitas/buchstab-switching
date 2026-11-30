import FiniteG3.Row31.Table
import FiniteG3.Head.B22

/-!
# Residue maxima for wheel base 31

Richert head bound on primes in [33527, 35706).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row31.B22

theorem budget : BudgetOn Table.bits tableWidth 31 33527 35706 2183757 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B22.p00 = 6297 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 31 33527 34599 1139757 :=
    headBound (by decide) FiniteG3.Head.B22.weight00 FiniteG3.Head.B22.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B22.p01 = 5800 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 31 34599 35706 1044000 :=
    headBound (by decide) FiniteG3.Head.B22.weight01 FiniteG3.Head.B22.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row31.B22
