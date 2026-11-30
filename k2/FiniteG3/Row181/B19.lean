import FiniteG3.Row181.Table
import FiniteG3.Head.B19

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [27757, 29560).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B19

theorem budget : BudgetOn Table.bits tableWidth 181 27757 29560 2245251 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B19.p00 = 6183 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 27757 28644 1156221 :=
    headBound (by decide) FiniteG3.Head.B19.weight00 FiniteG3.Head.B19.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B19.p01 = 5855 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 28644 29560 1089030 :=
    headBound (by decide) FiniteG3.Head.B19.weight01 FiniteG3.Head.B19.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B19
