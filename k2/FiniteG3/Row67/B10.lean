import FiniteG3.Row67.Table
import FiniteG3.Head.B10

/-!
# Residue maxima for wheel base 67

Richert head bound on primes in [7170, 9223).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row67.B10

theorem budget : BudgetOn Table.bits tableWidth 67 7170 9223 9662162 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p00 = 4767 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 67 7170 7399 1096410 :=
    headBound (by decide) FiniteG3.Head.B10.weight00 FiniteG3.Head.B10.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p01 = 5856 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 67 7399 7636 1341024 :=
    headBound (by decide) FiniteG3.Head.B10.weight01 FiniteG3.Head.B10.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p02 = 5491 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 67 7636 7880 1251948 :=
    headBound (by decide) FiniteG3.Head.B10.weight02 FiniteG3.Head.B10.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p03 = 4978 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 67 7880 8132 1130006 :=
    headBound (by decide) FiniteG3.Head.B10.weight03 FiniteG3.Head.B10.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p04 = 5376 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 67 8132 8392 1214976 :=
    headBound (by decide) FiniteG3.Head.B10.weight04 FiniteG3.Head.B10.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p05 = 4709 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 67 8392 8660 1059525 :=
    headBound (by decide) FiniteG3.Head.B10.weight05 FiniteG3.Head.B10.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p06 = 6003 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 67 8660 8937 1344672 :=
    headBound (by decide) FiniteG3.Head.B10.weight06 FiniteG3.Head.B10.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B10.p07 = 5487 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 67 8937 9223 1223601 :=
    headBound (by decide) FiniteG3.Head.B10.weight07 FiniteG3.Head.B10.complete07 c07
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 p03)) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p04 p05) (BudgetOn.join (by decide) (by decide) p06 p07)))

end FiniteG3.Row67.B10
