import FiniteG3.Row41.P00
import FiniteG3.Row41.P01
import FiniteG3.Row41.P02
import FiniteG3.Row41.P03
import FiniteG3.Row41.P04
import FiniteG3.Row41.P05
import FiniteG3.Row41.P06
import FiniteG3.Row41.P07
import FiniteG3.Row41.P08
import FiniteG3.Row41.P09
import FiniteG3.Row41.P10
import FiniteG3.Row41.P11
import FiniteG3.Row41.P12
import FiniteG3.Row41.P13
import FiniteG3.Row41.P14
import FiniteG3.Row41.P15
import FiniteG3.Row41.P16
import FiniteG3.Row41.P17
import FiniteG3.Row41.P18
import FiniteG3.Row41.P19
import FiniteG3.Row41.P20
import FiniteG3.Row41.P21
import FiniteG3.Row41.P22
import FiniteG3.Row41.P23
import FiniteG3.Row41.P24
import FiniteG3.Row41.P25
import FiniteG3.Row41.P26
import FiniteG3.Row41.P27
import FiniteG3.Row41.P28
import FiniteG3.Row41.P29
import FiniteG3.Row41.P30
import FiniteG3.Row41.P31
import FiniteG3.Row41.P32
import FiniteG3.Row41.P33
import FiniteG3.Row41.P34
import FiniteG3.Row41.P35
import FiniteG3.Row41.P36
import FiniteG3.Row41.P37
import FiniteG3.Row41.P38
import FiniteG3.Row41.P39
import FiniteG3.Row41.P40
import FiniteG3.Row41.P41
import FiniteG3.Row41.P42
import FiniteG3.Row41.P43
import FiniteG3.Row41.P44
import FiniteG3.Budget

/-!
# Exact prime table for wheel base 41

The verified wheel slices cover the packed table.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row41.Sift

private theorem padding (i : ℕ) (hi : tableWidth ≤ i) : Table.bits.testBit i = false :=
  padding_of_shift (by decide +kernel : Table.bits >>> tableWidth = 0) hi

private theorem valid : SliceValid 41 Table.bits 0 tableWidth :=
  (SliceValid.join (SliceValid.join (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row41.P00.valid FiniteG3.Row41.P01.valid) (SliceValid.join FiniteG3.Row41.P02.valid (SliceValid.join FiniteG3.Row41.P03.valid FiniteG3.Row41.P04.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row41.P05.valid (SliceValid.join FiniteG3.Row41.P06.valid FiniteG3.Row41.P07.valid)) (SliceValid.join FiniteG3.Row41.P08.valid (SliceValid.join FiniteG3.Row41.P09.valid FiniteG3.Row41.P10.valid)))) (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row41.P11.valid FiniteG3.Row41.P12.valid) (SliceValid.join FiniteG3.Row41.P13.valid (SliceValid.join FiniteG3.Row41.P14.valid FiniteG3.Row41.P15.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row41.P16.valid (SliceValid.join FiniteG3.Row41.P17.valid FiniteG3.Row41.P18.valid)) (SliceValid.join FiniteG3.Row41.P19.valid (SliceValid.join FiniteG3.Row41.P20.valid FiniteG3.Row41.P21.valid))))) (SliceValid.join (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row41.P22.valid FiniteG3.Row41.P23.valid) (SliceValid.join FiniteG3.Row41.P24.valid (SliceValid.join FiniteG3.Row41.P25.valid FiniteG3.Row41.P26.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row41.P27.valid (SliceValid.join FiniteG3.Row41.P28.valid FiniteG3.Row41.P29.valid)) (SliceValid.join FiniteG3.Row41.P30.valid (SliceValid.join FiniteG3.Row41.P31.valid FiniteG3.Row41.P32.valid)))) (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row41.P33.valid (SliceValid.join FiniteG3.Row41.P34.valid FiniteG3.Row41.P35.valid)) (SliceValid.join FiniteG3.Row41.P36.valid (SliceValid.join FiniteG3.Row41.P37.valid FiniteG3.Row41.P38.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row41.P39.valid (SliceValid.join FiniteG3.Row41.P40.valid FiniteG3.Row41.P41.valid)) (SliceValid.join FiniteG3.Row41.P42.valid (SliceValid.join FiniteG3.Row41.P43.valid FiniteG3.Row41.P44.valid))))))

theorem bitsExact (i : ℕ) :
    Table.bits.testBit i = true ↔ i < tableWidth ∧ (candidate 41 i).Prime := by
  by_cases hi : i < tableWidth
  · simpa only [hi, true_and] using valid i (Nat.zero_le _) hi
  · simp [padding i (Nat.le_of_not_gt hi), hi]

theorem countExact : (indices Table.bits tableWidth).card = 1217022 := by
  rw [← count_eq _ _ padding]
  decide +kernel

end FiniteG3.Row41.Sift
