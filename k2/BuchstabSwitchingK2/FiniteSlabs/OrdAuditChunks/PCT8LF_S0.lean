import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8LF_Bins
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8LF_D0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT8LF

theorem init_ok : PackedCount.initOK 144 562 0 84 1 1 P_0 = true := by
  decide +kernel
theorem run_79 : PackedCount.runC 144 562 0 84 (0 + 1) ((bins.drop 0).take (79 - 0)) P_0 = some P_79 := by
  decide +kernel
theorem run_80 : PackedCount.runC 144 562 0 84 (79 + 1) ((bins.drop 79).take (80 - 79)) P_79 = some P_80 := by
  decide +kernel
theorem run_81 : PackedCount.runC 144 562 0 84 (80 + 1) ((bins.drop 80).take (81 - 80)) P_80 = some P_81 := by
  decide +kernel
theorem run_82 : PackedCount.runC 144 562 0 84 (81 + 1) ((bins.drop 81).take (82 - 81)) P_81 = some P_82 := by
  decide +kernel
theorem run_83 : PackedCount.runC 144 562 0 84 (82 + 1) ((bins.drop 82).take (83 - 82)) P_82 = some P_83 := by
  decide +kernel
theorem run_84 : PackedCount.runC 144 562 0 84 (83 + 1) ((bins.drop 83).take (84 - 83)) P_83 = some P_84 := by
  decide +kernel
theorem run_85 : PackedCount.runC 144 562 0 84 (84 + 1) ((bins.drop 84).take (85 - 84)) P_84 = some P_85 := by
  decide +kernel
theorem run_86 : PackedCount.runC 144 562 0 84 (85 + 1) ((bins.drop 85).take (86 - 85)) P_85 = some P_86 := by
  decide +kernel
theorem run_87 : PackedCount.runC 144 562 0 84 (86 + 1) ((bins.drop 86).take (87 - 86)) P_86 = some P_87 := by
  decide +kernel
theorem run_88 : PackedCount.runC 144 562 0 84 (87 + 1) ((bins.drop 87).take (88 - 87)) P_87 = some P_88 := by
  decide +kernel
theorem run_89 : PackedCount.runC 144 562 0 84 (88 + 1) ((bins.drop 88).take (89 - 88)) P_88 = some P_89 := by
  decide +kernel
theorem run_90 : PackedCount.runC 144 562 0 84 (89 + 1) ((bins.drop 89).take (90 - 89)) P_89 = some P_90 := by
  decide +kernel
theorem run_91 : PackedCount.runC 144 562 0 84 (90 + 1) ((bins.drop 90).take (91 - 90)) P_90 = some P_91 := by
  decide +kernel
theorem run_92 : PackedCount.runC 144 562 0 84 (91 + 1) ((bins.drop 91).take (92 - 91)) P_91 = some P_92 := by
  decide +kernel
theorem run_93 : PackedCount.runC 144 562 0 84 (92 + 1) ((bins.drop 92).take (93 - 92)) P_92 = some P_93 := by
  decide +kernel
theorem run_94 : PackedCount.runC 144 562 0 84 (93 + 1) ((bins.drop 93).take (94 - 93)) P_93 = some P_94 := by
  decide +kernel
theorem run_95 : PackedCount.runC 144 562 0 84 (94 + 1) ((bins.drop 94).take (95 - 94)) P_94 = some P_95 := by
  decide +kernel
theorem run_96 : PackedCount.runC 144 562 0 84 (95 + 1) ((bins.drop 95).take (96 - 95)) P_95 = some P_96 := by
  decide +kernel
theorem run_97 : PackedCount.runC 144 562 0 84 (96 + 1) ((bins.drop 96).take (97 - 96)) P_96 = some P_97 := by
  decide +kernel

end PCT8LF
end BuchstabSwitchingK2.FiniteSlabs
