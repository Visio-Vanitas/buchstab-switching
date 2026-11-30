import FiniteG3.Row181.Table
import FiniteG3.Head.B77

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [161453, 163393).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B77

theorem budget : BudgetOn Table.bits tableWidth 181 161453 163393 435077 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B77.p00 = 681 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 161453 161803 89892 :=
    headBound (by decide) FiniteG3.Head.B77.weight00 FiniteG3.Head.B77.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B77.p01 = 2635 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 161803 163393 345185 :=
    headBound (by decide) FiniteG3.Head.B77.weight01 FiniteG3.Head.B77.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B77
