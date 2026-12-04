import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PCT2_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PCT2

/-- The tilted packed support-count states at the checkpoints dominate `rosserSupportCount`. -/
theorem ok_0 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 0 P_0 :=
  PackedCount.packedCountOK_init (by decide) (by decide) (by decide) init_ok
theorem ok_67 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 67 P_67 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_67 ok_0
theorem ok_68 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 68 P_68 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_68 ok_67
theorem ok_69 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 69 P_69 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_69 ok_68
theorem ok_70 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 70 P_70 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_70 ok_69
theorem ok_71 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 71 P_71 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_71 ok_70
theorem ok_72 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 72 P_72 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_72 ok_71
theorem ok_73 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 73 P_73 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_73 ok_72
theorem ok_74 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 74 P_74 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_74 ok_73
theorem ok_75 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 75 P_75 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_75 ok_74
theorem ok_76 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 76 P_76 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_76 ok_75
theorem ok_77 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 77 P_77 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_77 ok_76
theorem ok_78 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 78 P_78 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_78 ok_77
theorem ok_79 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 79 P_79 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_79 ok_78
theorem ok_80 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 80 P_80 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_80 ok_79
theorem ok_81 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 81 P_81 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_81 ok_80
theorem ok_82 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 82 P_82 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_82 ok_81
theorem ok_84 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 84 P_84 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_84 ok_82
theorem ok_85 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 85 P_85 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_85 ok_84
theorem ok_87 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 87 P_87 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_87 ok_85
theorem ok_88 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 88 P_88 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_88 ok_87
theorem ok_90 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 90 P_90 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_90 ok_88
theorem ok_91 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 91 P_91 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_91 ok_90
theorem ok_93 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 93 P_93 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_93 ok_91
theorem ok_94 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 94 P_94 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_94 ok_93
theorem ok_96 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 96 P_96 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_96 ok_94
theorem ok_97 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 97 P_97 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_97 ok_96
theorem ok_99 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 99 P_99 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_99 ok_97
theorem ok_100 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 100 P_100 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_100 ok_99
theorem ok_102 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 102 P_102 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_102 ok_100
theorem ok_104 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 104 P_104 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_104 ok_102
theorem ok_105 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 105 P_105 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_105 ok_104
theorem ok_107 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 107 P_107 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_107 ok_105
theorem ok_109 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 109 P_109 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_109 ok_107
theorem ok_111 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 111 P_111 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_111 ok_109
theorem ok_113 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 113 P_113 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_113 ok_111
theorem ok_115 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 115 P_115 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_115 ok_113
theorem ok_117 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 117 P_117 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_117 ok_115
theorem ok_119 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 119 P_119 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_119 ok_117
theorem ok_120 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 120 P_120 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_120 ok_119
theorem ok_122 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 122 P_122 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_122 ok_120
theorem ok_124 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 124 P_124 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_124 ok_122
theorem ok_126 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 126 P_126 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_126 ok_124
theorem ok_128 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 128 P_128 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_128 ok_126
theorem ok_130 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 130 P_130 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_130 ok_128
theorem ok_132 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 132 P_132 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_132 ok_130
theorem ok_134 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 134 P_134 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_134 ok_132
theorem ok_136 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 136 P_136 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_136 ok_134
theorem ok_138 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 138 P_138 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_138 ok_136
theorem ok_140 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 140 P_140 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_140 ok_138
theorem ok_142 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 142 P_142 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_142 ok_140
theorem ok_144 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 144 P_144 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_144 ok_142
theorem ok_145 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 145 P_145 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_145 ok_144
theorem ok_147 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 147 P_147 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_147 ok_145
theorem ok_149 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 149 P_149 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_149 ok_147
theorem ok_151 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 151 P_151 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_151 ok_149
theorem ok_153 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 153 P_153 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_153 ok_151
theorem ok_155 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 155 P_155 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_155 ok_153
theorem ok_157 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 157 P_157 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_157 ok_155
theorem ok_159 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 159 P_159 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_159 ok_157
theorem ok_161 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 161 P_161 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_161 ok_159
theorem ok_163 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 163 P_163 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_163 ok_161
theorem ok_165 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 165 P_165 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_165 ok_163
theorem ok_167 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 167 P_167 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_167 ok_165
theorem ok_168 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 168 P_168 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_168 ok_167
theorem ok_170 : PackedCount.PackedCountOK (bins18For 2) 272 962 128 136 37 61 2 170 P_170 :=
  PackedCount.packedCountOK_slice (by decide) (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_170 ok_168

end PCT2
end BuchstabSwitchingK2.FiniteSlabs
