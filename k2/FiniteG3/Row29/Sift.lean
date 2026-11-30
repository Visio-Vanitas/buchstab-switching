import FiniteG3.Row29.P00
import FiniteG3.Row29.P01
import FiniteG3.Row29.P02
import FiniteG3.Row29.P03
import FiniteG3.Row29.P04
import FiniteG3.Row29.P05
import FiniteG3.Row29.P06
import FiniteG3.Row29.P07
import FiniteG3.Row29.P08
import FiniteG3.Row29.P09
import FiniteG3.Row29.P10
import FiniteG3.Row29.P11
import FiniteG3.Budget

/-!
# Exact prime table for wheel base 29

The verified wheel slices cover the packed table.
The finite prime table framework comes from RFC1 and the finite-range tasks of
CGandGameEngineLearner/goldbach-proofs, designed by NanachiKyubey.
The finite 1 + 3 certificate is contributed by SomeoneKong.
-/

set_option maxRecDepth 150000
set_option maxHeartbeats 0

namespace FiniteG3.Row29.Sift

private theorem padding (i : ℕ) (hi : tableWidth ≤ i) : Table.bits.testBit i = false :=
  padding_of_shift (by decide +kernel : Table.bits >>> tableWidth = 0) hi

private theorem valid : SliceValid 29 Table.bits 0 tableWidth :=
  (SliceValid.join (SliceValid.join (SliceValid.join FiniteG3.Row29.P00.valid (SliceValid.join FiniteG3.Row29.P01.valid FiniteG3.Row29.P02.valid)) (SliceValid.join FiniteG3.Row29.P03.valid (SliceValid.join FiniteG3.Row29.P04.valid FiniteG3.Row29.P05.valid))) (SliceValid.join (SliceValid.join FiniteG3.Row29.P06.valid (SliceValid.join FiniteG3.Row29.P07.valid FiniteG3.Row29.P08.valid)) (SliceValid.join FiniteG3.Row29.P09.valid (SliceValid.join FiniteG3.Row29.P10.valid FiniteG3.Row29.P11.valid))))

theorem bitsExact (i : ℕ) :
    Table.bits.testBit i = true ↔ i < tableWidth ∧ (candidate 29 i).Prime := by
  by_cases hi : i < tableWidth
  · simpa only [hi, true_and] using valid i (Nat.zero_le _) hi
  · simp [padding i (Nat.le_of_not_gt hi), hi]

theorem countExact : (indices Table.bits tableWidth).card = 1217392 := by
  rw [← count_eq _ _ padding]
  decide +kernel

end FiniteG3.Row29.Sift
