import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT16_Bins
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT16_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT16

theorem init_ok : PackedCount.initOK 32 462 0 24 1 1 P_0 = true := by
  decide +kernel
theorem run_65 : PackedCount.runC 32 462 0 24 (0 + 1) ((bins.drop 0).take (65 - 0)) P_0 = some P_65 := by
  decide +kernel
theorem run_66 : PackedCount.runC 32 462 0 24 (65 + 1) ((bins.drop 65).take (66 - 65)) P_65 = some P_66 := by
  decide +kernel
theorem run_67 : PackedCount.runC 32 462 0 24 (66 + 1) ((bins.drop 66).take (67 - 66)) P_66 = some P_67 := by
  decide +kernel
theorem run_68 : PackedCount.runC 32 462 0 24 (67 + 1) ((bins.drop 67).take (68 - 67)) P_67 = some P_68 := by
  decide +kernel
theorem run_69 : PackedCount.runC 32 462 0 24 (68 + 1) ((bins.drop 68).take (69 - 68)) P_68 = some P_69 := by
  decide +kernel
theorem run_70 : PackedCount.runC 32 462 0 24 (69 + 1) ((bins.drop 69).take (70 - 69)) P_69 = some P_70 := by
  decide +kernel
theorem run_71 : PackedCount.runC 32 462 0 24 (70 + 1) ((bins.drop 70).take (71 - 70)) P_70 = some P_71 := by
  decide +kernel
theorem run_72 : PackedCount.runC 32 462 0 24 (71 + 1) ((bins.drop 71).take (72 - 71)) P_71 = some P_72 := by
  decide +kernel
theorem run_73 : PackedCount.runC 32 462 0 24 (72 + 1) ((bins.drop 72).take (73 - 72)) P_72 = some P_73 := by
  decide +kernel
theorem run_74 : PackedCount.runC 32 462 0 24 (73 + 1) ((bins.drop 73).take (74 - 73)) P_73 = some P_74 := by
  decide +kernel
theorem run_75 : PackedCount.runC 32 462 0 24 (74 + 1) ((bins.drop 74).take (75 - 74)) P_74 = some P_75 := by
  decide +kernel
theorem run_76 : PackedCount.runC 32 462 0 24 (75 + 1) ((bins.drop 75).take (76 - 75)) P_75 = some P_76 := by
  decide +kernel

end PCT16
end BuchstabSwitchingK2.FiniteSlabs
