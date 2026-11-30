import FiniteG3.Row181.Table
import FiniteG3.Head.B76

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [158351, 161453).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B76

theorem budget : BudgetOn Table.bits tableWidth 181 158351 161453 701712 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B76.p00 = 2674 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 158351 159857 352968 :=
    headBound (by decide) FiniteG3.Head.B76.weight00 FiniteG3.Head.B76.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B76.p01 = 2642 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 159857 161453 348744 :=
    headBound (by decide) FiniteG3.Head.B76.weight01 FiniteG3.Head.B76.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B76
