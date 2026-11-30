import FiniteG3.Row53.Table
import FiniteG3.Head.B71

/-!
# Residue maxima for wheel base 53

Richert head bound on primes in [145829, 148781).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row53.B71

theorem budget : BudgetOn Table.bits tableWidth 53 145829 148781 705447 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B71.p00 = 2483 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 53 145829 147221 335205 :=
    headBound (by decide) FiniteG3.Head.B71.weight00 FiniteG3.Head.B71.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B71.p01 = 2763 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 53 147221 148781 370242 :=
    headBound (by decide) FiniteG3.Head.B71.weight01 FiniteG3.Head.B71.complete01 c01
  exact (BudgetOn.join (by decide) (by decide) p00 p01)

end FiniteG3.Row53.B71
