import FiniteG3.Row31.Table
import FiniteG3.Head.B28

/-!
# Residue maxima for wheel base 31

Richert head bound on primes in [47353, 48917).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row31.B28

theorem budget : BudgetOn Table.bits tableWidth 31 47353 48917 1157933 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B28.p00 = 233 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 31 47353 47401 39843 :=
    headBound (by decide) FiniteG3.Head.B28.weight00 FiniteG3.Head.B28.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B28.p01 = 5897 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 31 47401 48781 1002490 :=
    headBound (by decide) FiniteG3.Head.B28.weight01 FiniteG3.Head.B28.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B28.p02 = 680 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 31 48781 48917 115600 :=
    headBound (by decide) FiniteG3.Head.B28.weight02 FiniteG3.Head.B28.complete02 c02
  exact (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02))

end FiniteG3.Row31.B28
