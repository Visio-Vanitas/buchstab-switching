import FiniteG3.Row31.Table
import FiniteG3.Head.B03

/-!
# Residue maxima for wheel base 31

Richert head bound on primes in [132, 247).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row31.B03

theorem budget : BudgetOn Table.bits tableWidth 31 132 247 50136353 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p00 = 0 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 31 132 136 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight00 FiniteG3.Head.B03.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p01 = 18337 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 31 136 141 6527972 :=
    headBound (by decide) FiniteG3.Head.B03.weight01 FiniteG3.Head.B03.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p02 = 0 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 31 141 145 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight02 FiniteG3.Head.B03.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p03 = 8472 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 31 145 150 2999088 :=
    headBound (by decide) FiniteG3.Head.B03.weight03 FiniteG3.Head.B03.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p04 = 8311 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 31 150 154 2933783 :=
    headBound (by decide) FiniteG3.Head.B03.weight04 FiniteG3.Head.B03.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p05 = 8007 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 31 154 159 2818464 :=
    headBound (by decide) FiniteG3.Head.B03.weight05 FiniteG3.Head.B03.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p06 = 7748 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 31 159 164 2719548 :=
    headBound (by decide) FiniteG3.Head.B03.weight06 FiniteG3.Head.B03.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p07 = 7538 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 31 164 170 2638300 :=
    headBound (by decide) FiniteG3.Head.B03.weight07 FiniteG3.Head.B03.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p08 = 7315 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 31 170 175 2552935 :=
    headBound (by decide) FiniteG3.Head.B03.weight08 FiniteG3.Head.B03.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p09 = 7050 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 31 175 181 2453400 :=
    headBound (by decide) FiniteG3.Head.B03.weight09 FiniteG3.Head.B03.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p10 = 7004 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 31 181 187 2430388 :=
    headBound (by decide) FiniteG3.Head.B03.weight10 FiniteG3.Head.B03.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p11 = 6613 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 31 187 192 2288098 :=
    headBound (by decide) FiniteG3.Head.B03.weight11 FiniteG3.Head.B03.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p12 = 12905 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 31 192 199 4452225 :=
    headBound (by decide) FiniteG3.Head.B03.weight12 FiniteG3.Head.B03.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p13 = 6324 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 31 199 205 2175456 :=
    headBound (by decide) FiniteG3.Head.B03.weight13 FiniteG3.Head.B03.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p14 = 0 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 31 205 211 0 :=
    headBound (by decide) FiniteG3.Head.B03.weight14 FiniteG3.Head.B03.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p15 = 5971 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 31 211 218 2042082 :=
    headBound (by decide) FiniteG3.Head.B03.weight15 FiniteG3.Head.B03.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p16 = 5713 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 31 218 225 1948133 :=
    headBound (by decide) FiniteG3.Head.B03.weight16 FiniteG3.Head.B03.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p17 = 11079 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 31 225 232 3766860 :=
    headBound (by decide) FiniteG3.Head.B03.weight17 FiniteG3.Head.B03.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p18 = 10689 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 31 232 240 3623571 :=
    headBound (by decide) FiniteG3.Head.B03.weight18 FiniteG3.Head.B03.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B03.p19 = 5225 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 31 240 247 1766050 :=
    headBound (by decide) FiniteG3.Head.B03.weight19 FiniteG3.Head.B03.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row31.B03
