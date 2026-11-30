import FiniteG3.Row181.Table
import FiniteG3.Head.B72

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [148781, 151643).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B72

theorem budget : BudgetOn Table.bits tableWidth 181 148781 151643 738340 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B72.p00 = 2767 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 148781 150197 370778 :=
    headBound (by decide) FiniteG3.Head.B72.weight00 FiniteG3.Head.B72.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B72.p01 = 2743 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 150197 151643 367562 :=
    headBound (by decide) FiniteG3.Head.B72.weight01 FiniteG3.Head.B72.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B72
