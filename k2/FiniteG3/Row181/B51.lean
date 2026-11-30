import FiniteG3.Row181.Table
import FiniteG3.Head.B51

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [96157, 97777).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B51

theorem budget : BudgetOn Table.bits tableWidth 181 96157 97777 559736 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B51.p00 = 3616 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 96157 97651 535168 :=
    headBound (by decide) FiniteG3.Head.B51.weight00 FiniteG3.Head.B51.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B51.p01 = 166 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 97651 97777 24568 :=
    headBound (by decide) FiniteG3.Head.B51.weight01 FiniteG3.Head.B51.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B51
