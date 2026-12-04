import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT8LF_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT8LF

/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/
theorem ok_0 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 0 P_0 :=
  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok
theorem ok_79 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 79 P_79 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_79 ok_0
theorem ok_80 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 80 P_80 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_80 ok_79
theorem ok_81 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 81 P_81 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_81 ok_80
theorem ok_82 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 82 P_82 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_82 ok_81
theorem ok_83 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 83 P_83 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_83 ok_82
theorem ok_84 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 84 P_84 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_84 ok_83
theorem ok_85 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 85 P_85 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_85 ok_84
theorem ok_86 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 86 P_86 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_86 ok_85
theorem ok_87 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 87 P_87 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_87 ok_86
theorem ok_88 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 88 P_88 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_88 ok_87
theorem ok_89 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 89 P_89 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_89 ok_88
theorem ok_90 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 90 P_90 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_90 ok_89
theorem ok_91 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 91 P_91 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_91 ok_90
theorem ok_92 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 92 P_92 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_92 ok_91
theorem ok_93 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 93 P_93 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_93 ok_92
theorem ok_94 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 94 P_94 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_94 ok_93
theorem ok_95 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 95 P_95 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_95 ok_94
theorem ok_96 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 96 P_96 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_96 ok_95
theorem ok_97 : PackedCount.PackedCountOK (bins18For 8) 144 562 0 84 1 1 8 97 P_97 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_97 ok_96

end PCT8LF
end BuchstabSwitchingK2.FiniteSlabs
