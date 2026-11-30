import FiniteG3.Row41.Table
import FiniteG3.Head.B32

/-!
# Residue maxima for wheel base 41

Richert head bound on primes in [53762, 55481).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.B32

theorem budget : BudgetOn Table.bits tableWidth 41 53762 55481 1079166 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B32.p00 = 5402 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 41 53762 55171 896732 :=
    headBound (by decide) FiniteG3.Head.B32.weight00 FiniteG3.Head.B32.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B32.p01 = 1099 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 41 55171 55481 182434 :=
    headBound (by decide) FiniteG3.Head.B32.weight01 FiniteG3.Head.B32.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row41.B32
