import FiniteG3.Row181.Table
import FiniteG3.Head.B49

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [91811, 94621).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B49

theorem budget : BudgetOn Table.bits tableWidth 181 91811 94621 1099620 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B49.p00 = 3714 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 91811 93169 553386 :=
    headBound (by decide) FiniteG3.Head.B49.weight00 FiniteG3.Head.B49.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B49.p01 = 3666 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 93169 94621 546234 :=
    headBound (by decide) FiniteG3.Head.B49.weight01 FiniteG3.Head.B49.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B49
