import FiniteG3.Row181.P00
import FiniteG3.Row181.P01
import FiniteG3.Row181.P02
import FiniteG3.Row181.P03
import FiniteG3.Row181.P04
import FiniteG3.Row181.P05
import FiniteG3.Row181.P06
import FiniteG3.Row181.P07
import FiniteG3.Row181.P08
import FiniteG3.Row181.P09
import FiniteG3.Row181.P10
import FiniteG3.Row181.P11
import FiniteG3.Row181.P12
import FiniteG3.Row181.P13
import FiniteG3.Row181.P14
import FiniteG3.Row181.P15
import FiniteG3.Row181.P16
import FiniteG3.Row181.P17
import FiniteG3.Row181.P18
import FiniteG3.Row181.P19
import FiniteG3.Row181.P20
import FiniteG3.Row181.P21
import FiniteG3.Row181.P22
import FiniteG3.Row181.P23
import FiniteG3.Row181.P24
import FiniteG3.Row181.P25
import FiniteG3.Row181.P26
import FiniteG3.Row181.P27
import FiniteG3.Row181.P28
import FiniteG3.Row181.P29
import FiniteG3.Row181.P30
import FiniteG3.Row181.P31
import FiniteG3.Row181.P32
import FiniteG3.Row181.P33
import FiniteG3.Row181.P34
import FiniteG3.Row181.P35
import FiniteG3.Row181.P36
import FiniteG3.Row181.P37
import FiniteG3.Row181.P38
import FiniteG3.Row181.P39
import FiniteG3.Row181.P40
import FiniteG3.Row181.P41
import FiniteG3.Row181.P42
import FiniteG3.Row181.P43
import FiniteG3.Row181.P44
import FiniteG3.Budget

/-!
# Exact prime table for wheel base 181

The verified wheel slices cover the packed table.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row181.Sift

private theorem padding (i : ℕ) (hi : tableWidth ≤ i) : Table.bits.testBit i = false :=
  padding_of_shift (by decide +kernel : Table.bits >>> tableWidth = 0) hi

private theorem valid : SliceValid 181 Table.bits 0 tableWidth :=
  (SliceValid.join (SliceValid.join (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row181.P00.valid FiniteG3.Row181.P01.valid) (SliceValid.join FiniteG3.Row181.P02.valid (SliceValid.join FiniteG3.Row181.P03.valid FiniteG3.Row181.P04.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row181.P05.valid (SliceValid.join FiniteG3.Row181.P06.valid FiniteG3.Row181.P07.valid)) (SliceValid.join FiniteG3.Row181.P08.valid (SliceValid.join FiniteG3.Row181.P09.valid FiniteG3.Row181.P10.valid)))) (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row181.P11.valid FiniteG3.Row181.P12.valid) (SliceValid.join FiniteG3.Row181.P13.valid (SliceValid.join FiniteG3.Row181.P14.valid FiniteG3.Row181.P15.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row181.P16.valid (SliceValid.join FiniteG3.Row181.P17.valid FiniteG3.Row181.P18.valid)) (SliceValid.join FiniteG3.Row181.P19.valid (SliceValid.join FiniteG3.Row181.P20.valid FiniteG3.Row181.P21.valid))))) (SliceValid.join (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row181.P22.valid FiniteG3.Row181.P23.valid) (SliceValid.join FiniteG3.Row181.P24.valid (SliceValid.join FiniteG3.Row181.P25.valid FiniteG3.Row181.P26.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row181.P27.valid (SliceValid.join FiniteG3.Row181.P28.valid FiniteG3.Row181.P29.valid)) (SliceValid.join FiniteG3.Row181.P30.valid (SliceValid.join FiniteG3.Row181.P31.valid FiniteG3.Row181.P32.valid)))) (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row181.P33.valid (SliceValid.join FiniteG3.Row181.P34.valid FiniteG3.Row181.P35.valid)) (SliceValid.join FiniteG3.Row181.P36.valid (SliceValid.join FiniteG3.Row181.P37.valid FiniteG3.Row181.P38.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row181.P39.valid (SliceValid.join FiniteG3.Row181.P40.valid FiniteG3.Row181.P41.valid)) (SliceValid.join FiniteG3.Row181.P42.valid (SliceValid.join FiniteG3.Row181.P43.valid FiniteG3.Row181.P44.valid))))))

theorem bitsExact (i : ℕ) :
    Table.bits.testBit i = true ↔ i < tableWidth ∧ (candidate 181 i).Prime := by
  by_cases hi : i < tableWidth
  · simpa only [hi, true_and] using valid i (Nat.zero_le _) hi
  · simp [padding i (Nat.le_of_not_gt hi), hi]

theorem countExact : (indices Table.bits tableWidth).card = 1216826 := by
  rw [← count_eq _ _ padding]
  decide +kernel

end FiniteG3.Row181.Sift
