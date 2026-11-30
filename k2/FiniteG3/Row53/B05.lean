import FiniteG3.Row53.Table
import FiniteG3.Head.B05

/-!
# Residue maxima for wheel base 53

Richert head bound on primes in [464, 870).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row53.B05

theorem budget : BudgetOn Table.bits tableWidth 53 464 870 36593035 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p00 = 2732 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 53 464 479 866044 :=
    headBound (by decide) FiniteG3.Head.B05.weight00 FiniteG3.Head.B05.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p01 = 7906 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 53 479 494 2498296 :=
    headBound (by decide) FiniteG3.Head.B05.weight01 FiniteG3.Head.B05.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p02 = 7638 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 53 494 510 2405970 :=
    headBound (by decide) FiniteG3.Head.B05.weight02 FiniteG3.Head.B05.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p03 = 4885 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 53 510 526 1533890 :=
    headBound (by decide) FiniteG3.Head.B05.weight03 FiniteG3.Head.B05.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p04 = 2372 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 53 526 543 742436 :=
    headBound (by decide) FiniteG3.Head.B05.weight04 FiniteG3.Head.B05.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p05 = 4666 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 53 543 560 1455792 :=
    headBound (by decide) FiniteG3.Head.B05.weight05 FiniteG3.Head.B05.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p06 = 8987 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 53 560 578 2794957 :=
    headBound (by decide) FiniteG3.Head.B05.weight06 FiniteG3.Head.B05.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p07 = 4343 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 53 578 597 1346330 :=
    headBound (by decide) FiniteG3.Head.B05.weight07 FiniteG3.Head.B05.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p08 = 8473 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 53 597 616 2618157 :=
    headBound (by decide) FiniteG3.Head.B05.weight08 FiniteG3.Head.B05.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p09 = 6212 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 53 616 635 1913296 :=
    headBound (by decide) FiniteG3.Head.B05.weight09 FiniteG3.Head.B05.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p10 = 7968 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 53 635 656 2446176 :=
    headBound (by decide) FiniteG3.Head.B05.weight10 FiniteG3.Head.B05.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p11 = 5817 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 53 656 677 1780002 :=
    headBound (by decide) FiniteG3.Head.B05.weight11 FiniteG3.Head.B05.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p12 = 5666 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 53 677 698 1728130 :=
    headBound (by decide) FiniteG3.Head.B05.weight12 FiniteG3.Head.B05.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p13 = 5449 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 53 698 721 1656496 :=
    headBound (by decide) FiniteG3.Head.B05.weight13 FiniteG3.Head.B05.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p14 = 7037 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 53 721 744 2132211 :=
    headBound (by decide) FiniteG3.Head.B05.weight14 FiniteG3.Head.B05.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p15 = 5131 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 53 744 767 1549562 :=
    headBound (by decide) FiniteG3.Head.B05.weight15 FiniteG3.Head.B05.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p16 = 5005 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 53 767 792 1506505 :=
    headBound (by decide) FiniteG3.Head.B05.weight16 FiniteG3.Head.B05.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p17 = 4852 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 53 792 817 1455600 :=
    headBound (by decide) FiniteG3.Head.B05.weight17 FiniteG3.Head.B05.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p18 = 7873 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 53 817 843 2354027 :=
    headBound (by decide) FiniteG3.Head.B05.weight18 FiniteG3.Head.B05.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p19 = 6071 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 53 843 870 1809158 :=
    headBound (by decide) FiniteG3.Head.B05.weight19 FiniteG3.Head.B05.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row53.B05
