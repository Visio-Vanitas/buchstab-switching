import BuchstabSwitchingK2.FiniteSlabs.PackedCount.Sound
import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT16

/-- Tilted packed support-count bin data of bins `1 .. 76` (`stepInv = 16`, `cap = 461`, `tilt = 1/1`). -/
def bins : List (List Nat) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [1],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [1],
  [],
  [],
  [],
  [],
  [],
  [1],
  [],
  [],
  [],
  [],
  [],
  [],
  [1],
  [],
  [],
  [1],
  [],
  [],
  [],
  [1],
  [],
  [1],
  [],
  [],
  [1],
  [],
  [],
  [1],
  [1],
  [],
  [],
  [1],
  [],
  [1],
  [1],
  [1],
  [],
  [1],
  [],
  [2, 1],
  [],
  [1],
  [2, 1],
  [1],
  [1],
  [1],
  [],
  [2, 1],
  [2, 1],
  [2, 1]]

theorem bins_ok : PackedCount.binsOK (bins18For 16) 0 461 1 1 1 bins = true := by decide +kernel

end PCT16
end BuchstabSwitchingK2.FiniteSlabs
