import FiniteG3.Row19.Table
import FiniteG3.Head.B39

/-!
# Residue maxima for wheel base 19

Richert head bound on primes in [67015, 69159).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row19.B39

theorem budget : BudgetOn Table.bits tableWidth 19 67015 69159 1111251 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B39.p00 = 4669 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 19 67015 68447 742371 :=
    headBound (by decide) FiniteG3.Head.B39.weight00 FiniteG3.Head.B39.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B39.p01 = 2320 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 19 68447 69159 368880 :=
    headBound (by decide) FiniteG3.Head.B39.weight01 FiniteG3.Head.B39.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row19.B39
