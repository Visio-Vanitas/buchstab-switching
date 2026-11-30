import FiniteG3.Row181.Table
import FiniteG3.Head.B64

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [125780, 128833).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B64

theorem budget : BudgetOn Table.bits tableWidth 181 125780 128833 845398 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B64.p00 = 3054 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 125780 127363 424506 :=
    headBound (by decide) FiniteG3.Head.B64.weight00 FiniteG3.Head.B64.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B64.p01 = 3028 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 127363 128833 420892 :=
    headBound (by decide) FiniteG3.Head.B64.weight01 FiniteG3.Head.B64.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B64
