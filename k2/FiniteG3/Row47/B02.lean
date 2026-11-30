import FiniteG3.Row47.Table
import FiniteG3.Head.B02

/-!
# Residue maxima for wheel base 47

Richert head bound on primes in [71, 132).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row47.B02

theorem budget : BudgetOn Table.bits tableWidth 47 71 132 63616094 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p00 = 17868 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 47 71 73 6736236 :=
    headBound (by decide) FiniteG3.Head.B02.weight00 FiniteG3.Head.B02.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p01 = 17431 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 47 73 75 6554056 :=
    headBound (by decide) FiniteG3.Head.B02.weight01 FiniteG3.Head.B02.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p02 = 0 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 47 75 78 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight02 FiniteG3.Head.B02.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p03 = 16014 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 47 78 80 5989236 :=
    headBound (by decide) FiniteG3.Head.B02.weight03 FiniteG3.Head.B02.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p04 = 0 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 47 80 83 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight04 FiniteG3.Head.B02.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p05 = 15319 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 47 83 85 5698668 :=
    headBound (by decide) FiniteG3.Head.B02.weight05 FiniteG3.Head.B02.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p06 = 0 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 47 85 88 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight06 FiniteG3.Head.B02.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p07 = 14215 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 47 88 91 5259550 :=
    headBound (by decide) FiniteG3.Head.B02.weight07 FiniteG3.Head.B02.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p08 = 0 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 47 91 94 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight08 FiniteG3.Head.B02.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p09 = 0 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 47 94 97 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight09 FiniteG3.Head.B02.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p10 = 13033 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 47 97 100 4783111 :=
    headBound (by decide) FiniteG3.Head.B02.weight10 FiniteG3.Head.B02.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p11 = 12504 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 47 100 103 4576464 :=
    headBound (by decide) FiniteG3.Head.B02.weight11 FiniteG3.Head.B02.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p12 = 12267 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 47 103 106 4477455 :=
    headBound (by decide) FiniteG3.Head.B02.weight12 FiniteG3.Head.B02.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p13 = 11805 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 47 106 109 4297020 :=
    headBound (by decide) FiniteG3.Head.B02.weight13 FiniteG3.Head.B02.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p14 = 11547 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 47 109 113 4191561 :=
    headBound (by decide) FiniteG3.Head.B02.weight14 FiniteG3.Head.B02.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p15 = 11170 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 47 113 116 4043540 :=
    headBound (by decide) FiniteG3.Head.B02.weight15 FiniteG3.Head.B02.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p16 = 0 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 47 116 120 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight16 FiniteG3.Head.B02.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p17 = 0 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 47 120 124 0 :=
    headBound (by decide) FiniteG3.Head.B02.weight17 FiniteG3.Head.B02.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p18 = 9939 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 47 124 128 3568101 :=
    headBound (by decide) FiniteG3.Head.B02.weight18 FiniteG3.Head.B02.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B02.p19 = 9612 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 47 128 132 3441096 :=
    headBound (by decide) FiniteG3.Head.B02.weight19 FiniteG3.Head.B02.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row47.B02
