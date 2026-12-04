import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT4_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT4

/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/
theorem ok_0 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 0 P_0 :=
  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok
theorem ok_87 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 87 P_87 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_87 ok_0
theorem ok_88 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 88 P_88 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_88 ok_87
theorem ok_89 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 89 P_89 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_89 ok_88
theorem ok_90 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 90 P_90 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_90 ok_89
theorem ok_91 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 91 P_91 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_91 ok_90
theorem ok_92 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 92 P_92 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_92 ok_91
theorem ok_93 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 93 P_93 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_93 ok_92
theorem ok_94 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 94 P_94 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_94 ok_93
theorem ok_95 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 95 P_95 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_95 ok_94
theorem ok_96 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 96 P_96 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_96 ok_95
theorem ok_97 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 97 P_97 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_97 ok_96
theorem ok_98 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 98 P_98 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_98 ok_97
theorem ok_99 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 99 P_99 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_99 ok_98
theorem ok_100 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 100 P_100 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_100 ok_99
theorem ok_101 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 101 P_101 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_101 ok_100
theorem ok_102 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 102 P_102 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_102 ok_101
theorem ok_103 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 103 P_103 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_103 ok_102
theorem ok_104 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 104 P_104 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_104 ok_103
theorem ok_105 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 105 P_105 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_105 ok_104
theorem ok_106 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 106 P_106 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_106 ok_105
theorem ok_107 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 107 P_107 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_107 ok_106
theorem ok_108 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 108 P_108 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_108 ok_107
theorem ok_109 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 109 P_109 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_109 ok_108
theorem ok_110 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 110 P_110 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_110 ok_109
theorem ok_111 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 111 P_111 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_111 ok_110
theorem ok_112 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 112 P_112 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_112 ok_111
theorem ok_113 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 113 P_113 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_113 ok_112
theorem ok_114 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 114 P_114 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_114 ok_113
theorem ok_115 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 115 P_115 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_115 ok_114
theorem ok_116 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 116 P_116 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_116 ok_115
theorem ok_117 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 117 P_117 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_117 ok_116
theorem ok_118 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 118 P_118 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_118 ok_117
theorem ok_119 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 119 P_119 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_119 ok_118
theorem ok_120 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 120 P_120 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_120 ok_119
theorem ok_122 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 122 P_122 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_122 ok_120
theorem ok_124 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 124 P_124 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_124 ok_122
theorem ok_126 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 126 P_126 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_126 ok_124
theorem ok_128 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 128 P_128 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_128 ok_126
theorem ok_130 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 130 P_130 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_130 ok_128
theorem ok_132 : PackedCount.PackedCountOK (bins18For 4) 480 746 0 256 1 1 4 132 P_132 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_132 ok_130

end PCT4
end BuchstabSwitchingK2.FiniteSlabs
