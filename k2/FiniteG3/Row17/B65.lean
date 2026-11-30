import FiniteG3.Row17.Table
import FiniteG3.Head.B65

/-!
# Residue maxima for wheel base 17

Richert head bound on primes in [128833, 131381).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row17.B65

theorem budget : BudgetOn Table.bits tableWidth 17 128833 131381 702713 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B65.p00 = 2087 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 17 128833 129802 290093 :=
    headBound (by decide) FiniteG3.Head.B65.weight00 FiniteG3.Head.B65.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B65.p01 = 2990 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 17 129802 131381 412620 :=
    headBound (by decide) FiniteG3.Head.B65.weight01 FiniteG3.Head.B65.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row17.B65
