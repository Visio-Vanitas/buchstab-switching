import FiniteG3.Row53.Table
import FiniteG3.Head.B04

/-!
# Residue maxima for wheel base 53

Richert head bound on primes in [247, 464).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row53.B04

theorem budget : BudgetOn Table.bits tableWidth 53 247 464 44426955 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p00 = 5018 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 53 247 255 1691066 :=
    headBound (by decide) FiniteG3.Head.B04.weight00 FiniteG3.Head.B04.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p01 = 4927 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 53 255 263 1655472 :=
    headBound (by decide) FiniteG3.Head.B04.weight01 FiniteG3.Head.B04.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p02 = 14240 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 53 263 272 4770400 :=
    headBound (by decide) FiniteG3.Head.B04.weight02 FiniteG3.Head.B04.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p03 = 4573 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 53 272 281 1527382 :=
    headBound (by decide) FiniteG3.Head.B04.weight03 FiniteG3.Head.B04.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p04 = 9006 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 53 281 290 2998998 :=
    headBound (by decide) FiniteG3.Head.B04.weight04 FiniteG3.Head.B04.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p05 = 4339 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 53 290 299 1440548 :=
    headBound (by decide) FiniteG3.Head.B04.weight05 FiniteG3.Head.B04.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p06 = 4139 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 53 299 308 1370009 :=
    headBound (by decide) FiniteG3.Head.B04.weight06 FiniteG3.Head.B04.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p07 = 12133 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 53 308 318 4003890 :=
    headBound (by decide) FiniteG3.Head.B04.weight07 FiniteG3.Head.B04.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p08 = 0 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 53 318 328 0 :=
    headBound (by decide) FiniteG3.Head.B04.weight08 FiniteG3.Head.B04.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p09 = 7583 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 53 328 339 2487224 :=
    headBound (by decide) FiniteG3.Head.B04.weight09 FiniteG3.Head.B04.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p10 = 7311 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 53 339 350 2390697 :=
    headBound (by decide) FiniteG3.Head.B04.weight10 FiniteG3.Head.B04.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p11 = 7134 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 53 350 361 2325684 :=
    headBound (by decide) FiniteG3.Head.B04.weight11 FiniteG3.Head.B04.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p12 = 3442 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 53 361 372 1118650 :=
    headBound (by decide) FiniteG3.Head.B04.weight12 FiniteG3.Head.B04.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p13 = 10090 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 53 372 384 3269160 :=
    headBound (by decide) FiniteG3.Head.B04.weight13 FiniteG3.Head.B04.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p14 = 3257 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 53 384 396 1052011 :=
    headBound (by decide) FiniteG3.Head.B04.weight14 FiniteG3.Head.B04.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p15 = 6435 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 53 396 409 2072070 :=
    headBound (by decide) FiniteG3.Head.B04.weight15 FiniteG3.Head.B04.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p16 = 9221 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 53 409 422 2959941 :=
    headBound (by decide) FiniteG3.Head.B04.weight16 FiniteG3.Head.B04.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p17 = 5926 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 53 422 436 1896320 :=
    headBound (by decide) FiniteG3.Head.B04.weight17 FiniteG3.Head.B04.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p18 = 8605 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 53 436 450 2744995 :=
    headBound (by decide) FiniteG3.Head.B04.weight18 FiniteG3.Head.B04.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B04.p19 = 8341 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 53 450 464 2652438 :=
    headBound (by decide) FiniteG3.Head.B04.weight19 FiniteG3.Head.B04.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row53.B04
