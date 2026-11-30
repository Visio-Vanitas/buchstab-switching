import FiniteG3.Row41.Table
import FiniteG3.Head.B04

/-!
# Residue maxima for wheel base 41

Richert head bound on primes in [247, 464).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.B04

theorem budget : BudgetOn Table.bits tableWidth 41 247 464 44334652 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p00 = 5043 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 41 247 255 1699491 :=
    headBound (by decide) FiniteG3.Head.B04.weight00 FiniteG3.Head.B04.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p01 = 4937 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 41 255 263 1658832 :=
    headBound (by decide) FiniteG3.Head.B04.weight01 FiniteG3.Head.B04.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p02 = 14166 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 41 263 272 4745610 :=
    headBound (by decide) FiniteG3.Head.B04.weight02 FiniteG3.Head.B04.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p03 = 4552 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 41 272 281 1520368 :=
    headBound (by decide) FiniteG3.Head.B04.weight03 FiniteG3.Head.B04.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p04 = 8997 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 41 281 290 2996001 :=
    headBound (by decide) FiniteG3.Head.B04.weight04 FiniteG3.Head.B04.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p05 = 4297 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 41 290 299 1426604 :=
    headBound (by decide) FiniteG3.Head.B04.weight05 FiniteG3.Head.B04.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p06 = 4137 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 41 299 308 1369347 :=
    headBound (by decide) FiniteG3.Head.B04.weight06 FiniteG3.Head.B04.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p07 = 12163 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 41 308 318 4013790 :=
    headBound (by decide) FiniteG3.Head.B04.weight07 FiniteG3.Head.B04.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p08 = 0 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 41 318 328 0 :=
    headBound (by decide) FiniteG3.Head.B04.weight08 FiniteG3.Head.B04.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p09 = 7603 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 41 328 339 2493784 :=
    headBound (by decide) FiniteG3.Head.B04.weight09 FiniteG3.Head.B04.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p10 = 7280 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 41 339 350 2380560 :=
    headBound (by decide) FiniteG3.Head.B04.weight10 FiniteG3.Head.B04.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p11 = 7090 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 41 350 361 2311340 :=
    headBound (by decide) FiniteG3.Head.B04.weight11 FiniteG3.Head.B04.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p12 = 3447 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 41 361 372 1120275 :=
    headBound (by decide) FiniteG3.Head.B04.weight12 FiniteG3.Head.B04.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p13 = 10079 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 41 372 384 3265596 :=
    headBound (by decide) FiniteG3.Head.B04.weight13 FiniteG3.Head.B04.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p14 = 3271 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 41 384 396 1056533 :=
    headBound (by decide) FiniteG3.Head.B04.weight14 FiniteG3.Head.B04.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p15 = 6403 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 41 396 409 2061766 :=
    headBound (by decide) FiniteG3.Head.B04.weight15 FiniteG3.Head.B04.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p16 = 9195 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 41 409 422 2951595 :=
    headBound (by decide) FiniteG3.Head.B04.weight16 FiniteG3.Head.B04.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p17 = 5890 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 41 422 436 1884800 :=
    headBound (by decide) FiniteG3.Head.B04.weight17 FiniteG3.Head.B04.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p18 = 8612 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 41 436 450 2747228 :=
    headBound (by decide) FiniteG3.Head.B04.weight18 FiniteG3.Head.B04.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p19 = 8274 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 41 450 464 2631132 :=
    headBound (by decide) FiniteG3.Head.B04.weight19 FiniteG3.Head.B04.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row41.B04
