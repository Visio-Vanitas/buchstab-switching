import FiniteG3.Row43.Table
import FiniteG3.Head.B16

/-!
# Residue maxima for wheel base 43

Richert head bound on primes in [20909, 22979).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row43.B16

theorem budget : BudgetOn Table.bits tableWidth 43 20909 22979 3407345 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B16.p00 = 5848 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 43 20909 21577 1146208 :=
    headBound (by decide) FiniteG3.Head.B16.weight00 FiniteG3.Head.B16.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B16.p01 = 5887 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 43 21577 22267 1147965 :=
    headBound (by decide) FiniteG3.Head.B16.weight01 FiniteG3.Head.B16.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B16.p02 = 5738 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 43 22267 22979 1113172 :=
    headBound (by decide) FiniteG3.Head.B16.weight02 FiniteG3.Head.B16.complete02 c02
  exact (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02))

end FiniteG3.Row43.B16
