import FiniteG3.Row181.Table
import FiniteG3.Head.B75

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [156631, 158351).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B75

theorem budget : BudgetOn Table.bits tableWidth 181 156631 158351 394331 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B75.p00 = 311 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 156631 156788 41363 :=
    headBound (by decide) FiniteG3.Head.B75.weight00 FiniteG3.Head.B75.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B75.p01 = 2674 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 156788 158351 352968 :=
    headBound (by decide) FiniteG3.Head.B75.weight01 FiniteG3.Head.B75.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B75
