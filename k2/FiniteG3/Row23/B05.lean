import FiniteG3.Row23.Table
import FiniteG3.Head.B05

/-!
# Residue maxima for wheel base 23

Richert head bound on primes in [464, 870).
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row23.B05

theorem budget : BudgetOn Table.bits tableWidth 23 464 870 36605527 := by
  have c00 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p00 = 2746 := by decide +kernel
  have p00 : BudgetOn Table.bits tableWidth 23 464 479 870482 :=
    headBound (by decide) FiniteG3.Head.B05.weight00 FiniteG3.Head.B05.complete00 c00
  have c01 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p01 = 7907 := by decide +kernel
  have p01 : BudgetOn Table.bits tableWidth 23 479 494 2498612 :=
    headBound (by decide) FiniteG3.Head.B05.weight01 FiniteG3.Head.B05.complete01 c01
  have c02 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p02 = 7625 := by decide +kernel
  have p02 : BudgetOn Table.bits tableWidth 23 494 510 2401875 :=
    headBound (by decide) FiniteG3.Head.B05.weight02 FiniteG3.Head.B05.complete02 c02
  have c03 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p03 = 4881 := by decide +kernel
  have p03 : BudgetOn Table.bits tableWidth 23 510 526 1532634 :=
    headBound (by decide) FiniteG3.Head.B05.weight03 FiniteG3.Head.B05.complete03 c03
  have c04 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p04 = 2360 := by decide +kernel
  have p04 : BudgetOn Table.bits tableWidth 23 526 543 738680 :=
    headBound (by decide) FiniteG3.Head.B05.weight04 FiniteG3.Head.B05.complete04 c04
  have c05 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p05 = 4663 := by decide +kernel
  have p05 : BudgetOn Table.bits tableWidth 23 543 560 1454856 :=
    headBound (by decide) FiniteG3.Head.B05.weight05 FiniteG3.Head.B05.complete05 c05
  have c06 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p06 = 8992 := by decide +kernel
  have p06 : BudgetOn Table.bits tableWidth 23 560 578 2796512 :=
    headBound (by decide) FiniteG3.Head.B05.weight06 FiniteG3.Head.B05.complete06 c06
  have c07 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p07 = 4355 := by decide +kernel
  have p07 : BudgetOn Table.bits tableWidth 23 578 597 1350050 :=
    headBound (by decide) FiniteG3.Head.B05.weight07 FiniteG3.Head.B05.complete07 c07
  have c08 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p08 = 8475 := by decide +kernel
  have p08 : BudgetOn Table.bits tableWidth 23 597 616 2618775 :=
    headBound (by decide) FiniteG3.Head.B05.weight08 FiniteG3.Head.B05.complete08 c08
  have c09 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p09 = 6203 := by decide +kernel
  have p09 : BudgetOn Table.bits tableWidth 23 616 635 1910524 :=
    headBound (by decide) FiniteG3.Head.B05.weight09 FiniteG3.Head.B05.complete09 c09
  have c10 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p10 = 7947 := by decide +kernel
  have p10 : BudgetOn Table.bits tableWidth 23 635 656 2439729 :=
    headBound (by decide) FiniteG3.Head.B05.weight10 FiniteG3.Head.B05.complete10 c10
  have c11 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p11 = 5842 := by decide +kernel
  have p11 : BudgetOn Table.bits tableWidth 23 656 677 1787652 :=
    headBound (by decide) FiniteG3.Head.B05.weight11 FiniteG3.Head.B05.complete11 c11
  have c12 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p12 = 5678 := by decide +kernel
  have p12 : BudgetOn Table.bits tableWidth 23 677 698 1731790 :=
    headBound (by decide) FiniteG3.Head.B05.weight12 FiniteG3.Head.B05.complete12 c12
  have c13 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p13 = 5478 := by decide +kernel
  have p13 : BudgetOn Table.bits tableWidth 23 698 721 1665312 :=
    headBound (by decide) FiniteG3.Head.B05.weight13 FiniteG3.Head.B05.complete13 c13
  have c14 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p14 = 7054 := by decide +kernel
  have p14 : BudgetOn Table.bits tableWidth 23 721 744 2137362 :=
    headBound (by decide) FiniteG3.Head.B05.weight14 FiniteG3.Head.B05.complete14 c14
  have c15 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p15 = 5133 := by decide +kernel
  have p15 : BudgetOn Table.bits tableWidth 23 744 767 1550166 :=
    headBound (by decide) FiniteG3.Head.B05.weight15 FiniteG3.Head.B05.complete15 c15
  have c16 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p16 = 5020 := by decide +kernel
  have p16 : BudgetOn Table.bits tableWidth 23 767 792 1511020 :=
    headBound (by decide) FiniteG3.Head.B05.weight16 FiniteG3.Head.B05.complete16 c16
  have c17 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p17 = 4837 := by decide +kernel
  have p17 : BudgetOn Table.bits tableWidth 23 792 817 1451100 :=
    headBound (by decide) FiniteG3.Head.B05.weight17 FiniteG3.Head.B05.complete17 c17
  have c18 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p18 = 7852 := by decide +kernel
  have p18 : BudgetOn Table.bits tableWidth 23 817 843 2347748 :=
    headBound (by decide) FiniteG3.Head.B05.weight18 FiniteG3.Head.B05.complete18 c18
  have c19 : exactCost Table.bits tableWidth FiniteG3.Head.B05.p19 = 6076 := by decide +kernel
  have p19 : BudgetOn Table.bits tableWidth 23 843 870 1810648 :=
    headBound (by decide) FiniteG3.Head.B05.weight19 FiniteG3.Head.B05.complete19 c19
  exact (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p00 p01) (BudgetOn.join (by decide) (by decide) p02 (BudgetOn.join (by decide) (by decide) p03 p04))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p05 p06) (BudgetOn.join (by decide) (by decide) p07 (BudgetOn.join (by decide) (by decide) p08 p09)))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p10 p11) (BudgetOn.join (by decide) (by decide) p12 (BudgetOn.join (by decide) (by decide) p13 p14))) (BudgetOn.join (by decide) (by decide) (BudgetOn.join (by decide) (by decide) p15 p16) (BudgetOn.join (by decide) (by decide) p17 (BudgetOn.join (by decide) (by decide) p18 p19)))))

end FiniteG3.Row23.B05
