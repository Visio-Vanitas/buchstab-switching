import FiniteG3.Row181.Table
import FiniteG3.Head.B47

/-!
# Residue maxima for wheel base 181

Richert head bound on primes in [86208, 88965).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.B47

theorem budget : BudgetOn Table.bits tableWidth 181 86208 88965 1065003 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B47.p00 = 3867 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 181 86208 87641 583917 :=
    headBound (by decide) FiniteG3.Head.B47.weight00 FiniteG3.Head.B47.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B47.p01 = 3186 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 181 87641 88965 481086 :=
    headBound (by decide) FiniteG3.Head.B47.weight01 FiniteG3.Head.B47.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row181.B47
