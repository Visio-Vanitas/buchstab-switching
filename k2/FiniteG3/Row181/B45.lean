import FiniteG3.Row181.Table
import FiniteG3.Head.B45

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [80948, 83537).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B45

theorem budget : BudgetOn Table.bits tableWidth 181 80948 83537 1096398 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B45.p00 = 4014 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 80948 82349 614142 :=
    headBound (by decide) FiniteG3.Head.B45.weight00 FiniteG3.Head.B45.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B45.p01 = 3152 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 82349 83537 482256 :=
    headBound (by decide) FiniteG3.Head.B45.weight01 FiniteG3.Head.B45.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B45
