import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseChunk03Tab

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

namespace BuchstabSwitchingK2.FiniteSlabs

theorem cc3_eb_0_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 0 cc3_eb_0 = true := by decide +kernel
theorem cc3_eb_1_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 48 cc3_eb_1 = true := by decide +kernel
theorem cc3_eb_2_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 96 cc3_eb_2 = true := by decide +kernel
theorem cc3_eb_3_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 144 cc3_eb_3 = true := by decide +kernel
theorem cc3_eb_4_ok : checkCoarseEnvList coarseSharedGrids cc3_envTab 192 cc3_eb_4 = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs
