import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT1Lo_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT1Lo

/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/
theorem ok_0 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 0 P_0 :=
  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok
theorem ok_86 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 86 P_86 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_86 ok_0
theorem ok_87 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 87 P_87 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_87 ok_86
theorem ok_88 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 88 P_88 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_88 ok_87
theorem ok_90 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 90 P_90 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_90 ok_88
theorem ok_91 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 91 P_91 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_91 ok_90
theorem ok_93 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 93 P_93 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_93 ok_91
theorem ok_94 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 94 P_94 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_94 ok_93
theorem ok_96 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 96 P_96 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_96 ok_94
theorem ok_97 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 97 P_97 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_97 ok_96
theorem ok_99 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 99 P_99 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_99 ok_97
theorem ok_100 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 100 P_100 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_100 ok_99
theorem ok_102 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 102 P_102 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_102 ok_100
theorem ok_103 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 103 P_103 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_103 ok_102
theorem ok_105 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 105 P_105 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_105 ok_103
theorem ok_106 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 106 P_106 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_106 ok_105
theorem ok_109 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 109 P_109 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_109 ok_106
theorem ok_111 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 111 P_111 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_111 ok_109
theorem ok_113 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 113 P_113 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_113 ok_111
theorem ok_116 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 116 P_116 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_116 ok_113
theorem ok_118 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 118 P_118 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_118 ok_116
theorem ok_120 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 120 P_120 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_120 ok_118
theorem ok_123 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 123 P_123 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_123 ok_120
theorem ok_125 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 125 P_125 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_125 ok_123
theorem ok_127 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 127 P_127 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_127 ok_125
theorem ok_129 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 129 P_129 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_129 ok_127
theorem ok_132 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 132 P_132 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_132 ok_129
theorem ok_134 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 134 P_134 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_134 ok_132
theorem ok_136 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 136 P_136 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_136 ok_134
theorem ok_139 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 139 P_139 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_139 ok_136
theorem ok_141 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 141 P_141 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_141 ok_139
theorem ok_143 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 143 P_143 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_143 ok_141
theorem ok_146 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 146 P_146 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_146 ok_143
theorem ok_149 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 149 P_149 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_149 ok_146
theorem ok_153 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 153 P_153 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_153 ok_149
theorem ok_156 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 156 P_156 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_156 ok_153
theorem ok_159 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 159 P_159 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_159 ok_156
theorem ok_163 : PackedCount.PackedCountOK (bins18For 1) 272 920 128 136 32 87 1 163 P_163 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_163 ok_159

end PCT1Lo
end BuchstabSwitchingK2.FiniteSlabs
