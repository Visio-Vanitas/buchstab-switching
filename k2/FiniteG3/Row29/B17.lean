import FiniteG3.Row29.Table
import FiniteG3.Head.B17

/-!
# Residue maxima for wheel base 29

Richert head bound on primes in [22979, 25255).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row29.B17

theorem budget : BudgetOn Table.bits tableWidth 29 22979 25255 3302074 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B17.p00 = 5826 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 29 22979 23714 1124418 :=
    headBound (by decide) FiniteG3.Head.B17.weight00 FiniteG3.Head.B17.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B17.p01 = 5986 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 29 23714 24473 1149312 :=
    headBound (by decide) FiniteG3.Head.B17.weight01 FiniteG3.Head.B17.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B17.p02 = 5384 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 29 24473 25255 1028344 :=
    headBound (by decide) FiniteG3.Head.B17.weight02 FiniteG3.Head.B17.complete02 c02
  exact (BudgetOn.join (by decide) (by decide) p00 (BudgetOn.join (by decide) (by decide) p01 p02))

end FiniteG3.Row29.B17
