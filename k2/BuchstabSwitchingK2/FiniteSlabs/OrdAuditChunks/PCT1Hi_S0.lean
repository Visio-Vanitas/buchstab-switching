import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT1Hi_Bins
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT1Hi_D0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT1Hi_D1
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT1Hi_D2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT1Hi

theorem init_ok : PackedCount.initOK 272 1963 128 136 32 87 P_0 = true := by
  decide +kernel
theorem run_25 : PackedCount.runC 272 1963 128 136 (0 + 1) ((bins.drop 0).take (25 - 0)) P_0 = some P_25 := by
  decide +kernel
theorem run_89 : PackedCount.runC 272 1963 128 136 (25 + 1) ((bins.drop 25).take (89 - 25)) P_25 = some P_89 := by
  decide +kernel
theorem run_166 : PackedCount.runC 272 1963 128 136 (89 + 1) ((bins.drop 89).take (166 - 89)) P_89 = some P_166 := by
  decide +kernel
theorem run_170 : PackedCount.runC 272 1963 128 136 (166 + 1) ((bins.drop 166).take (170 - 166)) P_166 = some P_170 := by
  decide +kernel
theorem run_173 : PackedCount.runC 272 1963 128 136 (170 + 1) ((bins.drop 170).take (173 - 170)) P_170 = some P_173 := by
  decide +kernel
theorem run_177 : PackedCount.runC 272 1963 128 136 (173 + 1) ((bins.drop 173).take (177 - 173)) P_173 = some P_177 := by
  decide +kernel
theorem run_180 : PackedCount.runC 272 1963 128 136 (177 + 1) ((bins.drop 177).take (180 - 177)) P_177 = some P_180 := by
  decide +kernel
theorem run_184 : PackedCount.runC 272 1963 128 136 (180 + 1) ((bins.drop 180).take (184 - 180)) P_180 = some P_184 := by
  decide +kernel
theorem run_187 : PackedCount.runC 272 1963 128 136 (184 + 1) ((bins.drop 184).take (187 - 184)) P_184 = some P_187 := by
  decide +kernel
theorem run_191 : PackedCount.runC 272 1963 128 136 (187 + 1) ((bins.drop 187).take (191 - 187)) P_187 = some P_191 := by
  decide +kernel
theorem run_194 : PackedCount.runC 272 1963 128 136 (191 + 1) ((bins.drop 191).take (194 - 191)) P_191 = some P_194 := by
  decide +kernel
theorem run_197 : PackedCount.runC 272 1963 128 136 (194 + 1) ((bins.drop 194).take (197 - 194)) P_194 = some P_197 := by
  decide +kernel
theorem run_201 : PackedCount.runC 272 1963 128 136 (197 + 1) ((bins.drop 197).take (201 - 197)) P_197 = some P_201 := by
  decide +kernel
theorem run_204 : PackedCount.runC 272 1963 128 136 (201 + 1) ((bins.drop 201).take (204 - 201)) P_201 = some P_204 := by
  decide +kernel
theorem run_210 : PackedCount.runC 272 1963 128 136 (204 + 1) ((bins.drop 204).take (210 - 204)) P_204 = some P_210 := by
  decide +kernel
theorem run_215 : PackedCount.runC 272 1963 128 136 (210 + 1) ((bins.drop 210).take (215 - 210)) P_210 = some P_215 := by
  decide +kernel
theorem run_220 : PackedCount.runC 272 1963 128 136 (215 + 1) ((bins.drop 215).take (220 - 215)) P_215 = some P_220 := by
  decide +kernel
theorem run_225 : PackedCount.runC 272 1963 128 136 (220 + 1) ((bins.drop 220).take (225 - 220)) P_220 = some P_225 := by
  decide +kernel
theorem run_230 : PackedCount.runC 272 1963 128 136 (225 + 1) ((bins.drop 225).take (230 - 225)) P_225 = some P_230 := by
  decide +kernel
theorem run_235 : PackedCount.runC 272 1963 128 136 (230 + 1) ((bins.drop 230).take (235 - 230)) P_230 = some P_235 := by
  decide +kernel
theorem run_241 : PackedCount.runC 272 1963 128 136 (235 + 1) ((bins.drop 235).take (241 - 235)) P_235 = some P_241 := by
  decide +kernel
theorem run_246 : PackedCount.runC 272 1963 128 136 (241 + 1) ((bins.drop 241).take (246 - 241)) P_241 = some P_246 := by
  decide +kernel
theorem run_251 : PackedCount.runC 272 1963 128 136 (246 + 1) ((bins.drop 246).take (251 - 246)) P_246 = some P_251 := by
  decide +kernel
theorem run_256 : PackedCount.runC 272 1963 128 136 (251 + 1) ((bins.drop 251).take (256 - 251)) P_251 = some P_256 := by
  decide +kernel
theorem run_261 : PackedCount.runC 272 1963 128 136 (256 + 1) ((bins.drop 256).take (261 - 256)) P_256 = some P_261 := by
  decide +kernel
theorem run_267 : PackedCount.runC 272 1963 128 136 (261 + 1) ((bins.drop 261).take (267 - 261)) P_261 = some P_267 := by
  decide +kernel

end PCT1Hi
end BuchstabSwitchingK2.FiniteSlabs
