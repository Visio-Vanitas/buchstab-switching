import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT16_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT16

/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/
theorem ok_0 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 0 P_0 :=
  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok
theorem ok_65 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 65 P_65 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_65 ok_0
theorem ok_66 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 66 P_66 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_66 ok_65
theorem ok_67 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 67 P_67 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_67 ok_66
theorem ok_68 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 68 P_68 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_68 ok_67
theorem ok_69 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 69 P_69 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_69 ok_68
theorem ok_70 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 70 P_70 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_70 ok_69
theorem ok_71 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 71 P_71 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_71 ok_70
theorem ok_72 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 72 P_72 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_72 ok_71
theorem ok_73 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 73 P_73 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_73 ok_72
theorem ok_74 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 74 P_74 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_74 ok_73
theorem ok_75 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 75 P_75 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_75 ok_74
theorem ok_76 : PackedCount.PackedCountOK (bins18For 16) 32 462 0 24 1 1 16 76 P_76 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_76 ok_75

end PCT16
end BuchstabSwitchingK2.FiniteSlabs
